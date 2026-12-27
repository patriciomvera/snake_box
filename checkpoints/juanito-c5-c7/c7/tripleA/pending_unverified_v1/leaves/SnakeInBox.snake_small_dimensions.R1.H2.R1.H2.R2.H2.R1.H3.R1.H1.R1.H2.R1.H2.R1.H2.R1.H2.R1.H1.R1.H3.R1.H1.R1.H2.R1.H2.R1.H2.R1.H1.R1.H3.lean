import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1c436865) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xc216410819)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x15623c4688b) (leaf 0x124e42482))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xcf597242)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1f21e43b875) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xb65652c8)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1b22644a889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12789e)) (leaf 0x19a32c4584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1c237c6785f)) (.fork (leaf 0x1e21c436831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1d62ec568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1a62cc49883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb215424819) (leaf 0xd8daa352)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1f23c4748a9)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13783e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11e80c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x73)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xee5d5254)) (leaf 0x1c234464891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 1 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 11 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1f636c6989b)) (.fork (leaf 0x1de1fc3886f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xd45a1340)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d239c718c7)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xbbd70238)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023fc708c1)) (.fork (leaf 0x17626c4981b) (leaf 0x143856))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc8250)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ea1f43a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18210418821) (leaf 0x119882)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xdd5b324a)) (leaf 0x1a232444849)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18e23c43883) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc8589310)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11e21c07807)) (.fork (leaf 0x1c22844e891) (leaf 0x148860))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xf3de0258)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 10 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f236464859)) (.fork (leaf 0xe21bc3582f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2a453887) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23b468871)) (.fork (leaf 0x19a2b44688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd259d244)) (leaf 0x20230458841)))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1da3a4728e3)) (.fork (leaf 0xfe1f43d85b) (leaf 0x110619268))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0xb8d6a2d2)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x1288a0)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c2374688cd)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23d4748d9)) (.fork (leaf 0x13a2644a885) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xdb5af24a)) (leaf 0x1a232463849)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3105209411021441004) (leaf 0x138840))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc458123c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf0dda3b2)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 9 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(prev h 2 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 104, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 5 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 18 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1c23744e85d)) (.fork (leaf 0xe21bc36831) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x13a25446885)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1a626c4a893) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xd65a5348)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3785f) (leaf 0x115623444))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x5a034)) (.fork (leaf 0x1ba2744d81d) (leaf 0x148689288))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xeadce252)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x20238468861)) (.fork (leaf 0xfe1dc33837) (leaf 0x133836))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x11a804)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdf5b736c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1161ed)) (.fork (leaf 0x15222442809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcbd90240)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x19e23c2780f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf5de4258)) (leaf 0x1f23846c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 110 [112, 78, 46] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 7 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 7 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23846c899)) (.fork (leaf 0x1da1c43684d) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1c628c31823)) (.fork (leaf 0x15e2a453827) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1e23bc748b1)) (.fork (leaf 0x19626c4788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xd0d9a244)) (leaf 0x1822fc588a1)))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ca38c51863)) (.fork (leaf 0x1f21e43a859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xb7567236)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x14226444819) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xe35bf24e)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x104e02262))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023fc608bf)) (.fork (leaf 0x1d62b45582b) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1f23dc74879)) (.fork (leaf 0x16a2644a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xd9dac356)) (leaf 0x1b2324638c5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1f23a454869)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2702e03c04005006)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xefdd8256)) (leaf 0x1151d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 2 1 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 11 7 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 18 2 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1de1fc37867) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ce38c33863)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1a22444788d) (leaf 0x12b64f278))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xd55a3344)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1d43685d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0xbcd722e2)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0x2023c4708c1)) (.fork (leaf 0x1422744d895) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217428821) (leaf 0xe8dca252)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c236468861)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xde5b524c)) (leaf 0x3a0680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da394668ad)) (.fork (leaf 0x15224444885) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc9d8c240)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844c891) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xf4de2258)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 10 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 16 2 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 2 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xe21bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe21a428849)) (.fork (leaf 0x1d22c4548a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15a27446885) (leaf 0x12964b276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x123816)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1da394718c5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13583a))) (.fork (.fork (leaf 0xd212423845) (leaf 0x11c808)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1b62744d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1c237c68861)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e4788e9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdc5b124a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x14e23c44887) (leaf 0x11de34466))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc6585308)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x9211404805)) (.fork (leaf 0x1c22844f899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf21c434865) (leaf 0xf1ddc3b6)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(prev h 18 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1c237c6d85f)) (.fork (leaf 0xe21bc28831) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3345688d)) (.fork (leaf 0x1762b4558a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1a625c49883) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd7da834e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10c14b) (leaf 0xbfd7823a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x43)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14585a))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xecdd2254)) (leaf 0x1e2384688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x400708de1b034050060)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x10c611420))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xb45612c0)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x13225c44819) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xe05b9370)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a218428849) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1322540c815)) (.fork (leaf 0x1c62ac51883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf6de625a)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 11 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(inc h 4 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 1 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 20 2 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1c236464899)) (.fork (leaf 0xfa1c43684d) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e23bc768e9)) (.fork (leaf 0x19623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x122894)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1ce39471863)) (.fork (leaf 0xf21d434859) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11b806)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1b22644a819) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xe25bd24e)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1e21c428831) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023e47b879)) (.fork (leaf 0x13a2644a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xd95ab354)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc1d7c23c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x7c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12b826)) (leaf 0x1e238468851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 11 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1de1c43782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b634c2d853)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x13e2444780f) (leaf 0x13c848))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xd4da2342)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xbc571238)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x2023e4788c1)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x129822)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x2023846e861)) (.fork (leaf 0xfe1e43b857) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x16e2644b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x12681c)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15226444887) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x120890)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e821) (leaf 0x156ea654a))) (.fork (.fork (leaf 0xe21a424829) (leaf 0xf45e1258)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 10 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 3 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1c437867) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xa213424845)) (.fork (leaf 0x1ce2a453827) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1e23a468871)) (.fork (leaf 0x19a2744888d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba15429815) (leaf 0xd2d9e244)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1d2394718c5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x107147) (leaf 0xb9d6c2d6)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x13a26c4981b) (leaf 0x142854))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe5dc4250)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1c237c6c8d1)) (.fork (leaf 0xfa1e43a855) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1c237c6e8db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x2023e474879)) (.fork (leaf 0x1aa2744c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xdbdb024a)) (leaf 0x1d232463849)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1de3ac718cb)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x11d633270))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc4d82302)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x10a20c02803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf15db3b4)) (leaf 0x1b634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 9 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 2 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 18 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21bc34851) (leaf 0x130830))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d232454889)) (.fork (leaf 0x1762bc568ab) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd75a7248)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23c4748e5)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xbed7623a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x5d03a)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12a8a4)) (leaf 0x1e2384688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x20238450861)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x10be10266))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xb3d60234)) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023fc778bf)) (.fork (leaf 0x13225c4a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xdfdb836e)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1922a448889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x121892)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1a624c29813)) (.fork (leaf 0x1c629c51883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12d82a)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 4 2 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 1 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1c23644c859)) (.fork (leaf 0xfe1c43786b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe21a418829)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1e23b474871)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd1d9c244)) (leaf 0x2023045f841)))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1ce38c51863)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x10f617268))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0xb8569236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xe45c124e)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x116a2b)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x105603404))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1c2364688c9)) (.fork (leaf 0x1161ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16a2744a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf216424819) (leaf 0x12589a)) (leaf 0x19231c62849)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3105209411822042804) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc3d8023c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xf05d93b0)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [99, 98, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 5 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 18 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c23746a89d)) (.fork (leaf 0x108a0f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf21d434865)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x340580a012223044010) (leaf 0x12be5049e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd5da4346)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23a4738a9)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xbdd742e6)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x4e01c)) (.fork (leaf 0x13a26c4a88d) (leaf 0x144858))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xe9dcc252)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1c236450861)) (.fork (leaf 0xf21dc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x16e27c4b817) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdedb636a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x19226444885) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xa213424811) (leaf 0xcad8e240)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1c230450891) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf55e3258)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 13 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 19 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1c43784f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc21742884d)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19a2b446885) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd3da0246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1f61f43d83b) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xbad6e238)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023fc788e1)) (.fork (leaf 0x1762744d81b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x10815f) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1d432835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744a885) (leaf 0x132e5e4ba))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xdcdb224a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1d638c658ab)) (.fork (leaf 0x12e23c43883) (leaf 0x11e635468))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xc758730c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x9a11406805)) (.fork (leaf 0x1822844e899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12c828)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 10 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 3 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1e21c437831) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1c23745089d)) (.fork (leaf 0x15a2ac5182b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x112a23)) (.fork (leaf 0x1a626c49883) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xd85a9350)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1d2394648a9)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x64048)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xea19431845) (leaf 0xed5d3254)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x400708de1b836050060)) (.fork (leaf 0xf21dc3a869) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xca13422805) (leaf 0xb55632c4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1b22844c895) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe0dba372)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3103204c09011221842008) (leaf 0x124641274))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xce595242)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x13225c0c817)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf75e73cc)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 11 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 1 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 20 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1f23846c8c9)) (.fork (leaf 0xe21b43284d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x14226410819)) (.fork (leaf 0x15229c51827) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x114a27)) (.fork (leaf 0x15623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x122814)) (leaf 0x37c3005f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1f21e43b859) (leaf 0x10de14266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb6d662ca)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x13225444819) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xe1dbc24e)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1fe3846f89f)) (.fork (leaf 0x1e21c434831) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1762b45582b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x12ee5627a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd95ab248)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1378be))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11e88c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xf3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xeedd63aa)) (leaf 0x1c234464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 1 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 14 2 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 36 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1de1c43784f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1d22c454829) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x15a2744680d) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd4da2246)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1d239c718a7)) (.fork (leaf 0x10817b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xbbd702de)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e4788e1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1c237468861)) (.fork (leaf 0xfe1e43b867) (leaf 0x10960b414))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xb0559232)) (.fork (leaf 0x15e2ac5388f) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1aa2d44a885) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdd5b3364)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18e29c47887) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x120810)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb21240c809)) (.fork (leaf 0x1c23045089d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xf3de03be)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 12 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 19 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1de1c43786b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xfe1dc1f837)) (.fork (leaf 0x15229c43827) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23b458871)) (.fork (leaf 0x15a2744888d) (leaf 0x128649490))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd259d338)) (leaf 0x20230450841)))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xfe1f43d83b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x28c3183305609c12023842) (leaf 0xb956b2d4)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xe55c3250)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1e43a865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e4708d9)) (.fork (leaf 0x1da2b45588d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23d46c879)) (.fork (leaf 0x16a2744c895) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xdb5af35c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3105208c11021441004) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc4581300)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf15db256)) (leaf 0x1ae34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 99] (by decide)),(prev h 2 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 15 2 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 12 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e21c43786d) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x19a31446885)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1a625449883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x124898)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c648a9)) (.fork (leaf 0xfe1ec3783f) (leaf 0x13683c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xbe57523a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x5b036)) (.fork (leaf 0x1422744a88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xeb5cf252)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x1c234450861)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x11a884)) (.fork (leaf 0x1622b454831) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1422644b895) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdfdb824c)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15226448889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214426811) (leaf 0x121812)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x3205c0a813)) (.fork (leaf 0x1c62cc538a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf5de43c6)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 4 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 1 1 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 19 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f23846c859)) (.fork (leaf 0xfa1b43284d) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x15229c14827)) (.fork (leaf 0x16e2a453887) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1e23bc68871)) (.fork (leaf 0x15a23445885) (leaf 0x13b846))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xd159b244)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d639c71863)) (.fork (leaf 0x1f21e434859) (leaf 0x134838))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb7d68236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22844c819) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xe3dc024e)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1a2334648c5)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23dc6c879)) (.fork (leaf 0x13a25449885) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x12581a)) (leaf 0x1d2324638c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1de3b4758e3)) (.fork (leaf 0x14622c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc357f2fc)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x670ae13c24045086)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee19c31847) (leaf 0xf05d9256)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1c23746a8cd)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d638c35863)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1a224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xd5da4246)) (leaf 0x1ca32462845)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbd5732e4)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x42004)) (.fork (leaf 0x1422744d88d) (leaf 0x146685286))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xe95cb252)) (leaf 0x1be33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc33837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xb255d2b8)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e25c49817) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xdedb624c)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1da3345686d)) (.fork (leaf 0x15226444885) (leaf 0x139842))) (.fork (.fork (leaf 0xe214426849) (leaf 0xca58d240)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12223c0880f)) (.fork (leaf 0x1c230450899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xf4de23c2)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 13 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 19 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1be36c6989b)) (.fork (leaf 0x1de1c437867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x19a32c2684b)) (.fork (leaf 0x1622a453829) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x19a27446885) (leaf 0x12964b494))) (.fork (.fork (leaf 0xea15429815) (leaf 0x123896)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb214424847) (leaf 0x11c888)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xe6dc6250)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1c237c50861)) (.fork (leaf 0xfa1d432855) (leaf 0x108609264))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x2023fc788ef)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x16a2744a885) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdc5b1360)) (leaf 0x1d2364648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1f63ac718ab)) (.fork (leaf 0x18e23c44887) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc6d8630a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11221404805)) (.fork (leaf 0x1c23045089f) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xf25dd3b8)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 44] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 18 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1e21c437851) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1422744c895)) (.fork (leaf 0x15a2ac5188b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1111f7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd85a9248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1dc3785f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xba13425845) (leaf 0xc057923a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xc3)) (.fork (leaf 0x13a2544681d) (leaf 0x1458da))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xecdd23a2)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x400708de1b834050060)) (.fork (leaf 0x10a177) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xb4d622c2)) (leaf 0x1e2304588a9))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1422644a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xe0dba24c)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1922a444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe214424811) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x13a2540e815)) (.fork (leaf 0x1c62cc51883) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0xf75e725a)) (leaf 0x1f23846c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 17 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 1 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 20 3 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1c236464859)) (.fork (leaf 0x1da1f43886d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23bc76871)) (.fork (leaf 0x15626c4788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd0599244)) (leaf 0x1121bf)))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1d639471863)) (.fork (leaf 0x1f21e43a869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x11b886)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xe2dbe24e)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1c237c4f85f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x15a2ac4582b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23dc748d9)) (.fork (leaf 0x13225449885) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0xc216424819) (leaf 0xd9dac248)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23a464869)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc257d23c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7f07e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12b8a6)) (leaf 0x3a03c0688ce19832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 9 2 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(filled h 62 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x1c23746d89d)) (.fork (leaf 0x1de1fc3786b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ca38c32863)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xd55a3246)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1de39c718a7)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbc5712e0)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e4708c1)) (.fork (leaf 0x11519b) (leaf 0x145683286))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x1298a2)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1e43b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2bc5388f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16e27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12689c)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b45686d)) (.fork (leaf 0x1922a444887) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xc958b240)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11e22c0780b)) (.fork (leaf 0x1c22844e821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0xf45e13c0)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(inc h 7 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(prev h 19 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1ba36c6989b)) (.fork (leaf 0xe21bc3384f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x19231c24847)) (.fork (leaf 0x1622a453889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x19a2b44888d) (leaf 0x128e4a492))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd2d9e33a)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x109147) (leaf 0xba56d2d8)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xe5dc4386)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfa1e43a835) (leaf 0x132834))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023fc708df)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023e46c879)) (.fork (leaf 0x16a2644a885) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xdbdb035e)) (leaf 0x19231c44849)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac718ab)) (.fork (leaf 0x12e23c44887) (leaf 0x11de34270))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xc5d84306)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x3205404805)) (.fork (leaf 0x1c22844f89d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf1ddc256)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 2 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 15 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 6 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1fe3846f8db)) (.fork (leaf 0xe21bc34831) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1a626c4b893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xd7da8248)) (leaf 0x1ca35462885)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x60040)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xec5d1254)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x400708dc1b034050060)) (.fork (leaf 0xee19c2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xca12422805) (leaf 0xb4561234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1422644b889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe05b924c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1922a44c889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe218428849) (leaf 0xccd92242)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x420740c815)) (.fork (leaf 0x1c62cc558a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12d8aa)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 17 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 8 2 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1f236464899)) (.fork (leaf 0xe21bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1762ac1d82b)) (.fork (leaf 0x16e2a453827) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023c476871)) (.fork (leaf 0x19a2744688b) (leaf 0x127e48276))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd1d9c336)) (leaf 0x1822c450841)))) (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1d638c51863)) (.fork (leaf 0xfe1f43d86b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x18e19c23807) (leaf 0xb85692d0)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x17627c4e89b) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x128820)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1622b45588d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023e47a879)) (.fork (leaf 0x16a25449885) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xdadae24a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3105209411821441004) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc3d802fe)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x790da1ac35061092)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xf0dda256)) (leaf 0x1aa34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [51, 3, 99] (by decide)),(prev h 2 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 12 2 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1c23746689d)) (.fork (leaf 0x10a16f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x19231444885)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1a625c4a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xd65a5246)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11d80a)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x5602c)) (.fork (leaf 0x1ba2744d895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x202384688a1)) (.fork (leaf 0x1ee1e43b837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb355f2bc)) (.fork (leaf 0x1622b454891) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x10ea1b)) (.fork (leaf 0x16e25c43817) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231862088)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x10e1ed)) (.fork (leaf 0x1922a444885) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xcb58f240)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x15e23c1780f)) (.fork (leaf 0x1c230450821) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xf55e33c4)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 10 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 19 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1c43782f) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe21b42884d)) (.fork (leaf 0x1d22a453829) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23d45a875)) (.fork (leaf 0x15a2344280d) (leaf 0x129e4c496))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xd45a1246)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xbb56f238)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x2023fc788c1)) (.fork (leaf 0x1b62744d81b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x10915f) (leaf 0xe75c738c)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c23746c861)) (.fork (leaf 0xfa1d42a835) (leaf 0x108e0a412))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x119802)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x13a25442815) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdcdb2362)) (leaf 0x1b232462849)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14e23c43883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x6a0940a805)) (.fork (leaf 0x1c22844e899) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xf35df258)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 10 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 3 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 19 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xe21b428831) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x202384608a1)) (.fork (leaf 0x1762b45588b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1141f7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd8daa248)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x6604c)) (.fork (leaf 0x1ba2744681d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea19431825) (leaf 0xeddd4254)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc3a859) (leaf 0x10d613266))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xb5d642c6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1422644a819) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12781e)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x113189) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe218428811) (leaf 0xced96242)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x16e25c1b817)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xf7de825a)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 1 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41848328aa6a0c341ac8308a8ca0d72a148188a86a0cf419c599506fa0de417c743906d20d240cc8328b4716922ccc8318b2b1cfa2c4457f8aef15be2b3c55c8aa520cf2a644f28a9a9cfb2ccc58189f91609418e5998b1913fa2c6a837d06f20d241b482f8e87206641845978b3116322c6c8318ab9159e2b7c5778aff16222c4c5818afd15da2b745658ab71cfa2a3455080e7153139f65428e7d150d418e8329061154a2a9c54d8a8d1ed22a1a837d06f20be3a1c836906920664194830905d162a2c5c5818aff15de2b7c5668acf15822ae45528aa715322a3c0118a7114ed41a68199069157540ce5579033156141be82f906f1601417e579903d15e941be743906f15e13a1e571903515c941be836906f15c141b6836906915a22b4c5608abb155e3a1c558506fa0de41b456a506fa0de417c55f506fa0de418c556506fa0de419c54b506fa0de41ac541506f9ce239bc537506da0be41a455e505fa0c6417c5555063a0ce418c54a5067a0d6419c540506b9cde39b45365069a0be4194554505fa0c6417c5495063a0ce418c53f50679cda39ac5355065a0be4184548505fa0c6417c53e50639cd639a45345061a0be417453d505f9cd2399c533505d9cce39945325059a0b238c282dce2f20b32704716504da09a33da82bd04d19e941568268cf2a0a741346785051a09a33ba827cced209b26e4675504b801228ac0055049801228a400550478012289c0055045800a28940035043800a288c0035041800a2884003503f80122824005503d800a27d4003503b800227c40015039800227bc0015037800227b40015035800227ac00150338002279c001503180022784001502f938626ec4e9502d938226e44e8502b9376270c4e75029937227044e6502791ba002a812c8db0015408e46c800aa043235c005501f91aa002a80ec8d30015406e468800aa033233c0055017919a002a80ac8cb0015404e455800aa02322a4005500f914e002a806c8a50015402e451800aa01322840055007913e002a802c89d0015400e44c800aa003225c0054fff912a002a7fec89300153fee448800a9ff3002c44780089fef002c44680089feb002c44580089fe7002c44480089fe3002c44380089fdf002c44280089fdb20840034feb903e001a7f4c81d000d3f9e40d80069fcb20640034fe3902e001a7f0c815000d3f7e40980069fbb1fac0034fdb8fd2001a7ecc7e7000d3f5e3f280069fab1f8c0034fd38fc2001a7e8c7dd000d3f3e3ed80069f9b1f640034fcb8fae001a7e4c0070faa00127e3c0070fa600127e2c0070fa200127e1c0070f9e00127e0c0070f9a00127dfc0070f9600127dec7ad00053eee3d580029f731ea40014fb78f4e000a7dac7a500053ece33380029f6319940014faf8cc6000a7d6c5fb00153eae2fc800a9f5317dc0054fa78bea002a7d2c5f300153e8e2f8800a9f43174c0014f9f8ba2000a7cec5cf00053e6e2a080069f3314fc0034f978a7a001a7cac53b000d3e4e29c80069f2314dc0034f8f8a6a001a7c6c533000d3e2e29880069f1314bc0034f878a56000a7c2c52900053e0e001852700013e06001852500013dfe28480029efb141c0014f7b8a0a000a7bcc50300053dde28080029eeb138c0014f7389c2000a7b8c4df00053dbe26e80029edb136c0014f6b89b2000a7b4c4d700053d9e1fb80089ecb0fd40044f6387e600227b0c3f100113d7e1f780089ebb0fb40044f5b87d600227acc3cd00113d5e1e580089eab0f240044f53878e00227a8c3c500113d3e1e180089e9b0f040044f4b877e00227a4c3bd00113d1e1dd80089e8b00241dc800a9e8700241db800a9e8300241da800a9e7f00241d9800a9e7b00241d8800a9e7700241d7800a9e730d940024f3786c6001279ac36100093cce1af80049e630d740024f2f86b60012796c35900093cae1ab80049e530d540024f2786a60012792c32f00093c8e19680049e430cac0024f1f8652001278ec32700093c6e19280049e330c8c0024f178642001278ac31f00093c4e18e80049e230c6c0024f0f86320012786c31700093c2e18a80049e130c4c0024f0786220012782c30f00093c0e18680049e03001418580069dff001418480069dfb001418380069df7001418280069df3001418180069def001418080069deb0b740004ef385b60002778c2d900013bbe16b80009ddb0b540004eeb85a60002774c2d100013b9e16780009dcb07240004ee3838e0002770c1c500013b7e0e180009dbb07040004edb837e000276cc17700113b5e0ba80089dab05cc0044ed382e20022768c16f00113b3e0b680089d9b05ac0044ecb82d20022764c16700113b1e0b280089d8b053c0004ec3829a0002760c14b00013afe0a480009d7b051c0004ebb828a000275cc14300013ade0a080009d6b02a40024eb3814e0012758c0a500093abe05180049d5b02840024eab813e0012754c09d00093a9e04d80049d4b02640024ea3812e0002750c09500013a7e04980009d3b02440004e9b811e000274cc08d00013a5e04580009d2b000404480029d27000404380029d23000404280029d1f01bc0004e8d80da0002745c06b00013a2603480009d0f019c0004e8580ca0002741c06300013a0603080009cff01040004e7d807e000273dc03d000139e601d80009cef00e40004e75806e) (ReplayFast.packedGroup 6 0x477e6d090431b4547766fd90491bf9476e4d98247042547668d9902b0d021a728aec64122b9475e12389b3048e08fc12789b50cfa1aea8bad1751b7d47568ba8dbca3a745d46e051d1a2ea370a8e7cdd10722374a8e6ce1b084238728e5c6df0dca1b9c4d989c708ce084a8e4c44708963d1c8dd51c7935a17042e28fd11f1640aa8e2c4910955470e4d691b32056164c2e151c18bce177c08551bf8b2a468c8b09043205146f64d6859f105217128ddc415081a40b28dcc6e50e3546de4e2846112b146d636c89b4a36715342b0902aa363086c4d951af906a0e0c4df51ad935e195432f901b22b946ae22b89b0a3531f143df91a7854a26f28b5c9c7097e45ac20a902ca34b101425551a38b3a04944da5193918a23248c989bca34326dc2ee8714a33f113c506844aa33b23ac8cc519b9336271c8ccc4930955465e4db85e3134e1c528cac9bd07ca464e1759191854626f28c7c5a3205546364d786550cbe406c474902ea31726f41508a190549462646288c9230f0a844de518586820cdc81451838dbe1c6a8c0d0fd12b2401c45a902ea2ff0cfc1999028a2fb26dc4cd86ed0e3545ee4e38f131e2e130a8bcc65b135d45de307819b136545d66dc90451b7545ce275862ea2e317ac38a516f848e09aa8b6c9b702c2098a8b5c4bf1ebe130a8b4c95f1389459e417883122cb10141615163907a40aa8b0c829106640aa8afc991138d457631c902ea2b719f434d515992ba29744ac51578cfa1a6a8aac07700e227228a9c9991012257a8a8c9c7131a3f944c9514f9eaa40b28a6c7ff0fea40aa8a5c05309e226aa8a4c2fd088d451e7ae8f63089945162268a1f08913f6e7ed91439f1240aa8a0c9b30d7a1adc3408fdb205544fe0ea862ca27b20dc815513b936620043fb9139a0561a042b286baa26f441489ac60d205d44ce05c89aca26315ac35d512f916222ec817512d8472094c856512b8c7619148175129936e07440b08262a24f20dc413887ca24b24c449489b308ea271a891c385070221dc890c7b7137d447e1f083e3223b13dc312511b86f60de44d691198a4226fa88bc5e3135a01f405b8132a22b12544b689c6a227202c40488030202444602d89bca21f420405c8696a21b13144e3510ba09240b2884c33d066240a2883c4c3138d44164d986010cfe1af2881c9b10aae1a4a880c9b702b21c5287fc715136d43f64e2895f14b2257287dc2a7137943e648f8461136143de7318e72a10f421c6bd50f5a10e35e2879d0871aed43c68438d74a1df421c6b94e7d9cfa30ca876ce7d186143ae73e8c2ea1d339f461650e79cfa30aa872ce7d185141be8378bc2a0eb41d45d850e3a0ea2eba870d0751759437e83a8baaa1bb41d45d45071a0e22e2a86dd071171143668388b86a1af41c45c250d5a0e22e0a836d06d16f1434e8368b76a0d341a45ad50d1a0d22d62832d0651649433e8328b22a107420c58450cda1062c1a82fd05f15f1432e82f8af69d0f3a1c57450c99d0e2b9a830d06115b141f683e8ac6a18f41f45625033a0662ad2862d033156541ae8358a8aa18741ac544505da0ba29e2860d05d14ed42fe7328a62a17b270c49c50bb9382128285cc9c108f142de4dc82b6a16b26e414950b393720a427e6cfcd104a40aa858c87710f23f3452a902aa15f07fc4d850ad8e3626da855c6ad043142a601a89aaa14f19f485190a588ce26ca851c67d0d12428610c89b2a13f1a4c4d8509d8472086284dc8bb12c142662ff8607205d425e493895aa12b099c4db50938c0618548175091937a09c4174829ca11f26f43dc87c5137e4236138829ca117034c025810ca113104c20d902ca10f35bc81d8d709cfb309481c8c26a0db41a45af906d1cf9421606c80db136640a42b8907fa08240aa834d06520d241fa836d06920da2cb2832d08320ca2c2a834d06520d22c3a841cb03160a420605e89ad0abe030c4d5507f96522cfc5a0906316454196832905f15f541968328e8715d54196830906515b5418683e9061159141f65608ac320ef41dc4d68523135d41de03f89ab0a3e26ba837d07520de2eca83acba5207e2e9a837d06f20da41a45d08b8f20f641d45a18b2b165a2c6458680e5160541d6838906f20c24194743906920be2e8483d8ba3171641e45bb8b5d20ea2b2456d907715d62bec587507b97222e3c5018b32a0f32e445c78b65140e2d9a83bd06120ca3a1c82f8b91171e2d745af8b4b169a2cfc594907515922b6c5758afb16162c0c58281270b5226b283acb4d16962e445c78ac1158604a42d589aca0df41c48378b8ca0e32dfc81b8b80a0df41bc834906d16f62df45b28b6720e22c345968e7d16ba41ce5a58a05169939f673e8b42a0e32d9c5b28b0313f62c12836d06920da2c4a834d06920be2bf2834d0691d0e2bb2834d06520d22b72837d06120dd41968309065159541868309033156d4186830906b20ba2a845518a9915362a2c53b8a7113b629ca837d06f20ca41a4836905f1d0e2d8c73e8b4316c22d345a58acb15ba2bb457e8b13165a2c345878b03160a2bec5758adb15922b04561812f0b5a26b273ed06d20c240cc83290691d0e417c8318e7d20ce2c445508b2b156e2d145658b2715ba2c345768afca0db41b482f8afea0db41b47438aeea0db41a48368adea0d341948348acea0cb41948198ab8a0cb)) (q (ReplayFast.packedGroup 6 0x130a82ec69d136141ee32a89aea0e326bc31c865ca067178c2f38262a55b26b4956813920ff0474814530f935a035c066930f027204742d0907f205141f60ed81e71366249c83cd1350d79419e8338b3aa0df41bc83ad07520f24194841905f1d0e418483e903320d62a7c54c9071173a2e3c86780e9163141e683c906920e22e7483d8b3aa0f341c45cf90db173a41e45b95067a0ce418c8678b3ca0cf419c8358a9f206641f48308e8720be420c8318b1ea0d741ac82e90bf14c2297c8608a7113aa29ca838d07120da43445a68b4b21a62d945028b66a6df26bc61b867318694db69b689b526de26dc661824119814db69b689c719861bf4660536f99864ac4660536d99864abc660536b9b2a41046cb5369a6d226b46e283851b8d4da66e391af1b894d9e6f990471be94d9670293131c054d8e705904b1c194d869b089b51c9a445472553619c9a4a14725532d9c7238ec9969337a4f2271a996d32d266e27129afc8c525b54d7681691bb07a611229add1bb22193dc67bc8f7113954d6698289b4a6af44944939106a6ab33e43938cfaa6a7342c68687450e7a272a9a8c03300264d3e00689c8a697034406989c8a43b48749a5534d924e45a29a5c66d136d4d2605780c125954d1e35d89b2a68b26d42d0868723694cfe99f89aea68726b483b851d248e4d0605b89aaa67f19b432a532f936a1b7c997533da376131a99dd04520554ce634181ef13654cde71c84691c754cd634e89b0a667396c72e5331a42226ca997c67d23694cb671c91251c754cae87c8e32a65327141a5848ca64f08cc4da53259d6640a2990c6870d024c844d9530981724c22991c18b030e2722990c9b504a207bc119531f831a065c816531d936242bc22f81df20514c6e81889caa6074c0c4e3531988963d342235317978a183c5e353158c16272a989c3e307ce271446389bca62326fc3ce8a4b0f354c3e1b6837720514c364e5860b09ca18ba985c3472613016c0805307899a26aa982c23f047209044e389b32607249c97e5301938e49e497e50fb853e276487d52ffa06641f297ec993138d4bee27584cca5f333e439a8cfaa5ef342c68682810512272297ac8c522b14bce0ed90aea5e3076c11a52ef936a07940898234a5db26d495f902903ca08b2975c5650ad240aa974c995138d4b9e4929168a5cb271c4c78a4513294b8e3ce89bea5c308fc12092df931e271a96ed247018e26aa956c9ad0166045409c52b1a5624ab296dc4ef0c494b663df8876a5af26fc16389dd05994b5646488c108994b4e37286ed136a4b460ed89b2a59f101420391190ca94b3633c867504d14b2e1c3838b20514b2687c848722b14b1e0b092c5a55245fc961d28701ae040a960c4f7118a189288fc3df223e26f295fc113023240a295ec9c5101244944af52bb936a08bc7598232a57306440c4902ca56f239c2555287a4e204044f99286a56b119c24652b38ee61df44e552b184a61b9c4da52af849e095c4db92ad8dde26ca955c9c70d9219043608993124640ba954c0cd015e042a953c121234640a2952c87b1fa621da742c9bf05863a1416652a38dca1c62950c6870d294a7e4d6813513ee04da94ec9ab09aa28bc267529b809e02bc0825279a4f224dc4d95299936607bc10c529791be40ba94ac2c3137d4a4e1a589c4a5231a4c4d8528f834240b2946c5cb13594a2e4e280d7019a1154814520fa41e26ca944c0af250f03048145285a506127c4e3528392da12744da5281938a23048928960a4ff0b144df527da4f2119c93dc961138949e6892846f138949de09e89ac9d4f3c0c92f4f0b9e163cb47539028a4eb26cc937868903de26d2939c959138949c608189d7020d49be10b89b2a4db1bb437289b3136a07bc10b526b945a1232934c48d1389499e4d98ea91d4a085a932c655135d498e33e868324c308c44da525f937e09ec161525da0ee01f490489bea4b71ee44df525989d6189292bc9c71336249c3768992a1f3116487c89c4a4ab26fc174925384e20b0a928c9bf058a2874164524f938e091c2339106a49b1fe43f7902aa49726b42e38a310b8949264e288bf12b1491e09989aca48b02ec0569028a4873fdc7f784212462271a920c9b30cfa1bdc35e523f936e0734134523d853a26f291dc9ad0b8e28dc2e5523991ea23cc817523790ee21e4416883b205548d622b84590d2548ce10a89b2a46323ec47e902ea45f0dbc24d91a4a45b163c2cb89caa45708fc1345229935a46cc81585930b8d44d63009134a44f143428989caa44b1efc3e18446a44726dc4d486750e2948862f385e304cd487e43b8a5710fd48760ea866d04c5486e4d5851b24331c942665217847e099a90ac2eb088d484e4d9825723f144fe0e8913ea423093c11f91b5241f19f44da520d8ab61a4a905d1bb089948264d788e50cea1952903c17b030646ea89bc9b3226e1af2902c9af11c2190432b520386de4712900c55b0d3947fe40891fd86a226f28fdc6890cfa46c28fcc2131365425e4e28999212d47de302866b0c5947d64d788bb1162188481786552036197a8f9c9991346271c8dd844ea3e326ac4ee91ef805e26aa8f6c9bd0e4a13bc46287b70ec547ae4d6882f0bc617028efd1df1b4d47a68ef8da4a3bb47746ff51e7a3be36a28f2d1df1b55478e8ee8e00a3c326b4413859b0b89) (q (ReplayFast.packedGroup 6 0x2d4a832d06520cd433e8679066a193432459a532d967243268648b1ca5ff4324590506ba0d64bfa87bce6121ed430e52f90c2a7b329848615059a0b24f6282dd05b2659416682c93daa0b7416c99553e7a7ce4f8a9b3d36726c54f9e9f393e4a6cf4d9c9b253e7a7ce478a9b3d36723b94f9e6f893e6a6cf37bc9b353eda7da4fa29f7d3ef27d54dae9b59368a80f501ca0253eda7da47429f7d3ef23a54dae9b59174a80f501c8ea53eda7da36da9f7d3ef1b694dae9b58db2a80f501c6d853eda7da47929f7d3ef23cd4dae9b591dea80f501c8f453ed9b264fb29f7cd9127dd4dae6c7936aa80f3634a03504f99aa413a9fad3f527bd4fde9fb93f0a7f34fe49f9540fa81e502aa08d41126d95026a048c9d2819504e63a94129cfb39f49f050eda1da5002875d0eb280543a68749418a1cf439ca0d536fa6de304487250dd9726437286acb6921a941868309082a19343248665061a0c2417a864d0c9219541868308e86a193432456b90c7153a4312861d0c3217e29d2a6fc34929bb201c4de54db89ee13eca6cd081020149e672f8e6121ed4e8e9d189aca55718e495551d9a3b226c29e4c05b279148de8939236a30346044e2512386f6448aa15c4f728554d0e2909342a5bb148496e53bb8aa64eea9ccc23f27314ee627b93b8a5474a8c4db52c9a6264b22906d20d136149960ea9264a4db4ac49365201a40226c28c1d183136d45c68b889b6a2af455c4d85153a2a62712847c7bf211d3dc683b8080a22f17bc88b4faf9f5e3dc2836d06d13594a0e9419278a4d749ac4e254d7a42e26da8f8d1f1215153568228366a9a740f405554d1a062010aa67d04b07f1533611a89b4a99708bc4da54c9845626d2a63c4bf138d531636e89b4a9871c644db5039a07219a2a60c65d135d52fe32d89aea97b195c4d754bb8cb226baa5cc71d136d52de38b89b6a96b40dc2ea54b38daa26d2a58c6d7136952be16489bea95b0a7c4de54ab931a271aa54c98b138d529e2e389aca94b00c44d554a3805a26aaa50c6b71365527e4ad89c4a93b258c4e2549b8db626d2a4cc6971361525e35f89b2a92b1af44d954938d7226caa48c69b1361523e34c89b0a91b170c4d650b9a24a42e2a45d03b0f5d52263cf89bea90f411441154858f3626faa41d03f0bf9520681e8542a10b033c842547fa0861fb2a3ec767137951ee26089c6a8f308b44da5477898e271aa3ac7a1137d51ce3b689bca8e3411c44d546f899e26aa85ed125217951b613289b6a8d709a44db5159a2b22712a34c95d1389519e13189b6a8cb099c4db54638cbe26baa30c5c51359517e2e089aca8bb17244d6545b89aa26aaa2cc4d31355515e34a89b0a8ab1a4c4d85453827226b2a28c2c7137d513e16689bea89b0b2c4df544b826a26b2a24c0331355511e01589aaa06b40d429654458ed626f2a21c765137951063b489bca87f1d8c4de500fa042403aa1ec1e10d1a26caa1dc9ad07024a7aa1cc9b70bc61c62a1bc2ef088d50d606780b1020d50ce3cc89bea86302fca17c051020144563df8916a50b4a1488a89b4a85b22f4459902ea857452c27792a9135550a606680d72051410682087dea84f50943b1876f069a0bac0288271142e0aa2a12c9bd069a508e175805121194e967938f2f25ad403e8079394a66f44d43165125a24a4cda7e5c5c1251a3f2c7f193a4a84326c42a9909ea83f19044708660a83b19f493a506ba0d62a7a9b7d36f1871506e9b78c3aa8334dbc61e54179916323aa0acc8b1921504e6458c8ca82332cc65b540f996632e2a06ccb319694db69b68cc6a8174db46645409a6da33129b5d36b1b35501e9b58d98a6d34da46e55405a6d237229b3d3671bed4d969b28e06a6c74d8c707532ba65638d2996d32d1c794d869b08e4ea8074dbc61f5401a6de31029ffcc8b19254ff66458c94a7f7322c64b53f9996632ea9fbccb319794fd66598cbea7e74db466553f1a6da33329f7d36b1b394fb69b58d9ea7d74da46e653e9a6d2373a9f3d3671bf14f969b28e08a7c74d8c70853e1a6de310a9efd36d199d4f769b08e50a0eb41d45e053dba65638da9ecd32d1c7d41be8378bdaa7af19d433b8446a7ab192431e902ea7a726c49d8869327a3158c81553cf82f2060481653cd85de0eb29e5c447089a0b8c77289c89e2f3c9478b8106a24b11a489289c4a793017c31753c7938a20244af53c5884e10a481653c3a57e08c29e0d0f908ae25629dfc9ad06e6046409c53bda35643e44ac53bba102156c080804f13553f4e4e38fd31fae26429dcc4ef09f626ac9dbc0b702014ed646093b38cf618929d8c9b10d363e3c34952dd935a41dc28e92dca75f13cc27289caa75b249c4e353aba41a26c29d4c247138d4e9e0629028a13b42744d953a59f3240aa9d1c87b274317042e28fe723654e7e7cc928ca73b08e4134539b918223242235399847209044e389b3124e26429cbc6250c5e22c49cacfa3205d4e4e89a862ea7231a744d8538fa04240ba9c6c9c72717124c4da5279a4f212bc4ca53899f1e46d29c3cf911f2a46d29c2c9af0a3241ea9c1c157270302e4080537f9e6a40a29bed07720f54dee33e869ca6f33ab4814537784e226fa9bac5930b3640aa9b9c4d11355495683b85190a4249544d5537184921bfc4d950d385560abc4e4506d9e563ce409d50c18922) (ReplayFast.packedGroup 6 0x5646252844cab1f19dcac6c26121fd562e4d69375247556263dc90b0ab0f311499c8c46ab0b38748448e1aaad7350469f956b0eea272a9c6c6e30de64e32ac1cbc703262f12787c9bd295a48f41418f0ea27b20ec89e558181c6037c814557fa2ee4a3a918d03f246155f607b90aeaaf73d448165579918a54fc9cd557781da49baa95d4c120e254aaabac9c5123622ec9395573938a22c4a4f90110c5955c628b87bb206955be288912b297d55b65a6811b169555ae6a087811a7d55a668682871a15559e9378f592361559643e8a5110f1494e92989beaac7271c4e289a5124e495c484927aaac34ae48fc537393564dcc519945aaabf249c9a3555da5d624bc9a34fb99f72272aaadc9af11c21904a5d55599da2453aaabc1dd215d5556458862d202251a2aa9d51b2159554648d88b92a9f1c8ca38554da5ba26faaa5c3cf07b240b2a94cdd12a52374aaa4ce1d2462386aaa3d42d2239486690c89aaaa8b40bc34286392935550e939900722d155069838725137d54fe17b89bca43313b490c553d8a3a4822a94c84b2a5154ee79291b0aa731cbc81555379c3a23dc70d550b9002542aa9ac4ad096649baa99c3fb1ebe113aa98c077264640b40ca818f22a954be457952d925a51a2a95c641205d54564da92852a365452a94c8492055549e7af844caa4b35043bd8d3eaa43347c68d94e52a41548e491927aaa4334dc6998d511a9a500ca8fd4011b0e3614a7490cb1bce4392a8ec46d24d1546e36f86ed2719546624784992a2f271c37289b49e1f3c3c81455158cfa526aa89cecf205a0f4c7aa844caa233d4c816550f8926271c91c92fcaa1b01544d5550b8fee40aa858c8791fb242c2a84c34f10162712a83d2252a0b0bf44de50618a2a272a877d0ef1b014f8e6958d4aa6c734ac6a2504f99fe3442829ccff1a2d5026a049052a3ab475482753eba812413aa0acc5d2829504e62e9412a3c7478c625536fa6de312a9f2d3e517f54da65f08bfaa1934f94600536d97c23002a06cbb9179543765dc8bd0a7b74f6c86e50d5a1aa4372877d0ef281a4db4a05d40b219247a68f491d5a3aa5016a02936927d6478e8f19365a6ca4f969f290dfa1be4d8a9d1d2a52745437e86f93e327b7419c9ed539da73a26da835d06b20c153b683594eca0cb41ac83254efa0d653ba877d06b21dd5036835940ca6db41ac9b6540ba0d6502a864d06b219147a683591e8a3ab41ac8ea5405a0d650129b4d06b26d14fae83593eaa3c741ac8f15365a0d64d929f2d06b27c94d8e8359362a1bf41ac86f53e3a0d64f8a9edd06b27b54bfe83592fea65b41ac9965067a0d6419aa78d06b29e1433e83590ceaa0721342d35501909a1f22a7fc90309fd53f649e893aa9f7096415c54f987420e7aa7bc3a1052d53d62168294a9e710b4041506992de1c12832d06520d153be8328b54a9e34194a7850cfa19e53baa76d0cf29d94bfe97f8b50a65b4cb45a85061a0c22d42a78d2ff16ad53be9968b56a9db41845ab5067a0c2419a9eed3dd1cad43368668e56a0b3388c82c54eb9c424162841ce2321053a1e7109082a7cf4f9c70c50e5a1ca38629f6d3ed1d0d506ea0d8e86a9d34fb46ee54e7a8363772843cd57210d50666ab9418a9cb3554a0c54e39a4634eaa70cd211a754fd66918d3ca09b413468453f3a7e634229fdd3fb27e945d68ba93f4a3bf4fec8ef50bfa2ea477a862cc5518d94cae62a8c6e9cfb302c73e506fa0de2fca86dd06f17e1434686890daa0d341a499552ffa5fe2cda830d061166d4cb6830932ca18f396472e50c394e2430a82fca7321854f6653993d8a6cf4d9c70b53efa7de417a743d3ef1bbd432e9f78dd8a6d74dac6eb505fa6d6376aa03d4071ba941868308b1ea0cb418483252ffa0c24bfa9eece4927b9433672393dca6c339149b050599c564162841ce2920b1416e713905aa7cf37b49f350e59bd64f9a9f6cd8b27d9506e6c493eca10f35b484354199ad6421a87acd6921e9500e6b390f4a1e7359487954019ac643ca878cd6121e14f866af90f0a1df43bc9f08d5ca81b50346a353e1a81a350a9b6d36d1a5950369b68d28a817502c689536da816343a864d0c91a01502e8648cfca09b33a482653f399ce413282bcce520ad4fc66719056a0ab338482a53df99be4152829ccdd20a5414666d9052a3d347a4828504f99ae4142864d0c9209d47a68648cd8a7eb32c49fa51df995e4fd29fbccad27ed479e65593f6a7f332a49fc51e5994e4fe2a07cca5281d5046651940ea3ab4754a085409993e5042864d0c9281147568648ca0a7f732249fd5175990e4fea9fecc8527f9474e64193fca7ff32049ff51d198fe4ffaa0acc7d2829505e63d9414a80b5014a0b541398ee505a864d0c92825501663c90c9a192316a9b4cc5f2193432462453eba192313273ecc231cf943b661090eca7d3307c87650eb983a43aa8eecc1b21d543a660c90e8a1cf305c87451e3a3c6439a9b7cc1321cd4326864936ea3c73054864d0c917f14d965fe90c9a1922f7a9f2cbe3219343245e45363979a43268648bb6a1bf43245dd50e39736438a870cb9921c14f8e9f190dea1bb2e5486f50c9a19243729f1d0c9172d436e5ba90daa6572dcc86d50d996e2436286bcb6f21b14f6e9ed90d6a1ab2dac86b50c9a19243529edcb6d219343245a75067a192)))) (q (q (ReplayFast.packedGroup 6 0x1740855705938a02e48895703a07e46eab80d43d0cfa42bab7fd077027d5bf6b7c89b4adf7271478b833b24d15be68ae949aadef47fc08056f5a4f6293c8b4555782f2555ab79d6f308ae2712b2bc62d0c4a44d48a5965713655bce4d796efa43a02e4203826b2dde3fec46288b125aa4e6c4de82eb137e238451c912f207e5bcc4d99135279204048ff834d2dea249c4e3845d23755bd687c9168ade708e48d689b4ade30e044df56efa43a02e4b7791ff27815bbe080914b0c495bb6175939aa6e34abc9b855a99ff656a2b75d1350d165252b74c8f523595b9e277943eadcb09cc4de56e386e60dfca1456e1abb6041c40591ecadbf0894a2956ddabe2444c4de921f22930f948a456dba6264e6cabc96d9aa0e21da955c9c7136a52c48da915d11fa4aaab6bc7b3107e2202b6ac51920f55b4e7ec91d6ada31a04a2b51419fca25ec4bf9140ad9f21ec526887cad9b078cb65c17d215d59e6b3c862ca637443421b92689eff3504b458f7f26355b26a2f8f8b28c15b1e4d685192496517c7f39600ad8b26b428c855b28bd5b0e3989470ad831b34a2b56bf9cee2722b5ec3d52d77118c93456b987be4852b5bc4bd1ba15ad670e92311c3553a668f8d371aa2500ca0c8d8729d254848728d031bce414486594111b0a505ca008c611a9a313c69990e71a322ffc6868d0b0e865662b59d6052d165ac60659028ad373784b4d55df9afe1f0c6be5425937a0f7ca125231a4624222920d2412bbd5abe6868a171a155ab667c827f19f55aae9ba948cab7b452c27795bd02015aa64db96a7848e5192b52c23928c9468ea778b4d1696167c8d156a3969a16745a555c5a8222ffcae29416ad432f1cb208bc4ab8b5714630569f9ba2374cb4ec397072640a2b4dd6292a415a6658c80d91635468e59994ed23462c62b4bcd41143634fab4ac9b3124e58dea508f952c6d5a4e89e887aa3472ccca7694ef16362d2c8d19084ad2325ec44055f5937e1474afa568f99f21cb467d5187a95a28548c3568da27a4934440568b9a8234fc15a82ad1391597e02d965ea01b403496f5545aa8a26d2806d00d22bd5a26236926ead0f22b445b902ead0b2f1c8498bc4ad07091c4d956819a1a0a14685567f936e0754a33567da86226f2b3dd337226a59e651a862eacef50446c290512802340c6a796759a2a34ba842c56b210959ce2df9246ace326d485794791d9206f4b37d10b27a93d367a6966d9ec640b2b35d247140a04fab34cf2524d1599eaee844eaccb49dc4f49452a6fb4df492356638c5e189445b9134a96b210ca5a566189de452c4de965f869a0402b2ecf232051596e0679028ab8f0164ae35659a2961892b22c8032c89595ea14810aacab35041598d3eaca750a40835651a08a40a2b27cb190ad62c6ab26cf09257d476ea1491daac7f3184b1f564b936650a493784732051574eae99168ac73167cb1c56499d563cb48145647a47a3d3c81655f5937e1edcafa5645918a425ab21c92724f55906849904b2afd58fea0b941120a1547e8298d351aa6500c8278d311a9e547ab1ed1ff0ff6041c8159045285158ee4db81d128d558e69538595208640aab1bc571205558d6496927aac670f9490a56318e524102b17c05b2c5b4614080562b80ea01ec4e456299ba221146e9544da7aa26d40ed93269eb73d6ca265627a0ee41eab12c6ab2921588e06d9028ac3b5874a305621935a420405f945f2c3f14644d5561d8ca652cab0dc8b1293d58668ae868b2935585e89e915eac2b424c94c5613a7aa518ab08d2a724c1583e4db8157212958368ae94b0ac1744d44969494ac1323144de5371a6e2271a99dc571267640a2b03d1ff24e558166a082b11a7d580e396943eac03152c2ae902aabdb26fc86995ed142a49faaffcf1d24dd57ce4e385932be64dd2afed5f3205557ee5e3931f178957e668d8d331aa6500c6c394e921ca379c8658d85280235346a78d411a7e34bc1588d15205234341458d0aabef37446e98389071a40a2afac725286557ce89e892522bd57c63db880310ed57bead287f1205557b64df9451252a09b486955eb8c2618aaaf4c7f10ff64dd2af3c1e103b652caaf2c1e103b646d2869c0d301a2434ca1453c59c3a4f1470d55d5abaa45a27e9c9c7138a24947e99168abc726b481593750a964a32af0c9c72bbf08fc4da55dd882e103c81655db820e278c08555d981ae0cdc08355d7938a1fc4a4f95d59fb221f2ae8c9b1135a1fec3f895d0aba725ec43e55d1a05646cca4795cf9f32529aae6c2391369572e9ba89b52056076c2ca9260ab93167c2ca902aab8f012c4e455c5a1ce313a7cad4a11f2a5252ae1c5910b32272aae0ccf904e633eaa9fc8c52a7d56fe4d8867f29213e267c78f88ab7b02fc4d555bb9fce40aa98ac60526293e267c49346ab734c4ca83939aab6f19dc4d75299a1464a644da55b5935a4afca2955b38dca4b4c4da8253214156c68dd908924ad56be0e8826a9cf342749378e791d7a2722ad6c2ef05ea48daad5c9c520f646b445d95a9a00249ca87dd0fb1379569e48e882b0e5e4102ad2d13d2ac9568e4d685190aa2517aad0d13d10f93c568c88f152479567e7f59310a1230154848559d938e4abca63526da4ea49b4acdd2af138d56665fb93d517e9565ea8390b0ab2b3d4494192312059564e4de82eb2479) (q (ReplayFast.packedGroup 6 0xe14b39921d047256ac4da4fd3a6e2271449796831fa55a56b988ffb2626101c4d7962b01720e1487c84ab08ae117422f9285138a5a540e895af2e0a11349b891692a863d7c2599125138e249cb359231136607d498292b9255648cc2d880d725595a56b1580b9070a59cc20397311ff612ac22e8457138a117c4d7921d118a22c44de95db2d2a5c5ab39d0772ce55c5e90e97172036518ab8bd21d0172518cb8b91ad272e4f548a592ef2c595a564e288c5137a22c494283851ff64c4c20393712d2a26fc175961f089e5c8425989b3138e48c49815695a6e222c43ca88e12e6644bc8ce8239044a4e64a3189c728a63f7c7d188332d295bbe1a69268ae635cc422b971f938a43e44049272ae63115c4e2973103a20754b8f5731a1f227144d797312ddd5cce4da879511d246b2b98d70524e5541e22b89c52a0e4f02b97c6e50e3d5bce49393c6ac5758acb7989b3135e290446f88e3121a5cb422b89c50172444c9e0572da26a18b2b91c1df2e4557b6942838109555bceb79962b08ae43e44e28809118249cab79d62b080e5bcc05c89af1482239447189bf0702115c87c845f256e2714b8d81cf0396444caa192492bda26f2b8dc457138a2304b8d56ffae2e3ce4b7f55819632560458d572b937e0e04b6ec2eb2db95ca67b09510adbb5b744df537399f209e467d562bac56115c4e24e799ec240b2b93c17d2a213e9e4de84f909d6564c13889aaa7874f0c4da562bac565bcc0e890f903aa3e9c80b840708ae117440493c1250a550cad491692626231489784ab137a40fc1c0837b2cce26fcb9390951cf226cc89a89270c5e57844e3857723764dcc43b4e79ade626bc51c91252c5607540e681d31cf15c9eb8385eb0f7a5594227897b2376271aa26c9af235a5134a3157258d6a590485050b1a8c639e480d95dd207e44baa2cc8c5137a4c4c4d788e1147244bc81f96671cf326bc8d69463136a4f5411c81db264e5334a3285eb022e1c7ca8d8e78a6e71ef422755b181ba03848144fa7ac565bcc87c81d51f4e26fc20488092b6226cc1c08457278246948b49313118a249c4de89c705d6113c259960f0bd6546c38f55b1ac563e9c4df8809081202e4b7990f9135e07541c0845708be4f048d295432b5223144de82eb2c3e5c84ad856dd80fa494aad8d0f91012115c8b491252a8656c4b0785eb235a1c7c4da951b2db956c687c880908ae550c11c91ad13693e9eb1596f303a243e44d781d511d623a4470845708ba117c40492732a8645a498988c5225e26f481f96671f4e26cc89a95b10c5e113c2c4908b85ee0bf443b4fa7ade626bc0e888e12c56202451c88e9017207540e681d31f4e46b4a3189b527aa4e5c0ed92ef264e53342c485830936046c08885cd230a422a7d3d6f3135e28e447481d5047246b44da508ba1162724740837306f650a408684f9279201447d389ab26e651642a3857f0f1642c2740d2471d02514ab33c2e52ccd58aeb15845713895c8e066926eae2b06dc4da562bac565c5420480b92de626bc0e881d50702117c8d292852e3e4c4c7fd88b1118a44bc4de901511c2576c175961f089e5c844d997232c1e495c24991ad13695c8e9b884b326055c86b8b9428ae3f02e49e091ff0202452c312562bae2a102405c96f303a207540e6903f0702115c22e845f138a4694942971b262623144de95db05d6113caee95b1136650a406980d11e7258ac09f55b1a11246ecad8930326e24252b8ec6df0e3d587e83b924724a6587ab8dd0f90c4a452c08091ff2e3312249395715ade626bc0e881d5137e23ac47488e114725c527fbceaf20515c5622b89c52e2a44bc817845721f249ec808862cae2b115c4e2845f08ba43e405c97152296040408591ff1e3245a47fb9125207e0dcc2539429205226cc0679135124e57849add35b138d3fde7fb8457138a117c05c84ab27821874b8b9429205226cc75580cf28a65784b0792212a361c7ab8bc49b235a26d2b8ac457138a4e5ca3154f1a6d24dba867d0cf20c653c2b89c9ab2e2309c4a235093a12618b2af6d5db137e0e04af6942920ee126c8d689b4ae1f49fc50a9450abdb57b4aed570d86fe40a2b85c7870f0a5162b84d4591f1a4c1ab83c5eb10ed5bce22b96f3138a202420397072db617aca3355e193664dc4a4b94a10d16249caf05707ade6271440493c0a61f4c64b36844aadf3112c50c844cadb35b642235691a9623e64a4d51819f2e3e6c8da5617938e3e54b0b56dd83b649bab79c457135e09ac9b896f328ce02e44e296dd0cea239446f871f137e0e0495b90f908be4a14a839249278246044de890526120cdc98289b5206618e495694b0aa0f271405c9112adbb5bcc20397052b52271487c845d278245a4aa19313088e1134b6e9285202e12ac817837b207e46eca839691138d5b76b798407017226bcb8290f92a8645a44e293c108ba56a413593712dba59ac4e3916f047e26cc4da97012df159ae989844d26e2249c91889b3260a26d48ae949b03c242bcaa288e1137e58ccb0456dd880e5bcc05c89af2e0a27149e09313089a111c87c954308ba56a4135937128ce05e40bf91bb2b6242244e38fd313664c1496f89b5255645747f3949b2dba26fc1c094372cd65b6483b870f23595b767cc902b1356238451c872f205e46b48208fad0e1e5804a2c96dd261e) (ReplayFast.packedGroup 6 0x5586ab089b29e0b04040858f051e32606a8a1cfdd2286525ac1ad08128a960ce233910cb06344942419168aefb1c94b844f3f9e7e0f74bbe582f881a0ff48cf582d9a4a5abc827582b9a9e43d4c1295dea8fb51f45259442b05341dc83d55dfaf4e577c6c297cea7133e2c9c4507f822a41fac13d0f52f9e3614c12d40121e65cc46a45823aae654aac10c17f0c59601e0db9806b03f24943fb9168a5d74baca50581d9f4a40baaafd55f136557fe78f95fea12342444de581b9d5640a2b77d6ef138960660ea870f28cd605e5f28be717ba560ca064fdda92a3f74a4b5815a87e3db4a394f5582c6055c0b097669eb33d647aa910cb02750a48c28102b02326b4923927706fe4afac07d14b02055e76bce9678b01b0754bcc862f1f4a44ba798d16b1e624d6ac05c2eb07be113a9f6d4e51aa2500c6c38d4d280236149f68d4927c2360c9f793e71bce473e6f48de1239e4daac04cb4d16965a8c95389b4b00f5664bde910aa9e35044a078c9b28265f9ca785805a0b6600e6f19801a6ce387abffc9ab20be006c9ec57fd9632033c58d57fba1c25dc2b5dc3cf2d755fe60ab816328c15866b0c89b4afef50a493757f5a2960402bf9d42d1f4a59e2bf8c71302c65192bf7c9b12fdb4a64a4857eb84fe26aab77c3df2ddd5fa6328862cafcf2fdc3218bf4af9f361c9f690cb2f9d5f76bee8d0cafcb49c44d557e3935a177cad157e18aaa40aabefc1e5215d5866b0c902eafbb1d0c68557db925a26cabecc7f10ff640aabebc37925ad5f569ba89b4ad5726b4b0096aaafa7055cb4a55c19362156ca2a56adad5a57044d557d1816a40a2be7cde721c95f362f1946ca76f013c9db57cb9362156ca2b57c9900e200c93457c793625ee481757c5a4865512be1d13d138d5f06123963aab0f311462395870d1226d2bdfc67f29215ef65fb8bf52f77190c0de89b4af731a14a4857b7936a24bc496937522ba5cd2837c1d120dd5ed64d99497148a524abd9d2d728a2513c83b93070e5a26aabd8d57f0c554e3e806938f25bd5ebe3db9788af5b12cc22557ab9bce420c6f19366af53181430592b322695e9e71291cd1d0d5e96686873f1a155e8eaa2900f202252a2bd0d12529515e7eabf8bc4af3b1894a6088bd116640949ca579b8d5226cabccc1d503a21892bcbc23904d55e562cd89b4af272714198846524d15e46ba994bcaf1f446c96e559fab3e5182bc6c4b109555e2e89a8628af1310144df5787938a23144079272af0b26d4bc1c6df0dca26cc23389c6af0314844d7577f936607748578ec721415df62248447080646eabbdc407088d5de68b09460ae7b3b3cb9e5777a3c226b4b0095e3105a517abbac9ad105e1484bb3d4612d925d9abb9c405286d438e02881089cfb0144a14810caa3f4c4c2439272ae37014496151a3a55e091ca61568fad1e468aa83d5072e36547ab4dd71b2a0e5a6aa90d5072e365482a74d71b2a0e53a2afcd71b2a0e57e29f7d71b27dd501eb8d9406a8172ed4b47940aa3d32ed4b4791e8a80b2ed4b479404a6cb5a3c5da9364a1bf2ed4b4790dea1b7436c73e506bad1e41aaa76d68f29d94bfeb4792fea65b5a3c9965067ad1e419a867d68f219d4326b478bb5219143be5da968f21dd43765da90dca7b75a3c9ed5065a0ca438aa77d68f29dd506eb8d941aa7db5c6c9f653e7aa0e4f9aa06cbb528194396a8390e4a6cf541c9b354e7ae36539a865d71b21954daeb8d936aa7cb5a3c5da93e4a3ab5a3c5da91d4a3c75a3c5da91e2aee32ed45de576f976a2efa83ad07517b15db67669448a3db200c8f6576b936219f490057698cda26babb3c877254a21ec3fd95baaecb4abc4e386ed0dca26cc89689b4aaf73d7cabd5763a2ba26d29a8c9ab05c60afc1609350aec3004c4e4575f880e5d760ea94c0aeb744f4815896b22bd44c689889b2aeb326cc4939104adcf26f439296e6aeaf26b49ba94a6aeab1edc43f57538c7e18d44e5575180fa0e04923574fa0ee1474ba6d6f1248d5d2e98989152db15d26892892722195d1e3bc877113955d1676195c6ae87249ca505741a8520412b9fc9c7124e52aab01c9bd09de580ab9ecf63229d5b6e462939b2db626f441782eb137d5cee2ad869eae7323a4a3857378c3a5282b9ac9b52962290ca595721abea26aab16c41507a61132977d2eb205624bc8eb571784f21c9c4de5459a8b24432956cd410efe34fa955ceb1289159ae247902cae0b26dc0ab9466a163455c4d95701ae0219f44d85459a1f25cce8929468a1a31c848205073a7c243c49b1d73126c541be1f08446a2430e04890543d83ce50f44da50dba0ea436c5ee906f178a282c5e35065ad1e41945b38b6520e64342b98cd592d2e356ab8dcdad2e3626f4a848daeae3736b44038daeaa0f38542038e12a0eb2ed483a568f95365a3c4de84fb15315a3e54d805f153141be5eb906ea1a353bc86855c1ab825a3c4de571f935e5a54520890d2e3e02e4a83971aad2b115cb4a567f8cda59fab4ad6952e623fec98984072c5627141c290f9101212ac8b4954308ba4494b99826b28ca074c0ea81cd0bd6231405c89bd2ce61c7ca8d89b328b226fc17590b1089d5cceb4a89c52c560e1420390f9101245a425595432e624c4c4d7921d118a26f4b9989c7124e26cc05c9704ae67101c11f84b3089e0bacb9989beae0b))) (q (ReplayFast.packedGroup 6 0x4a04a14926eb18726cc24881f908be50a4a9a58b9b172630cacd58d3894e129422b81f908be07f487c98d331825454c6c89bd2df212ccc6e98db0966271cc6089c5231e5d14aed91ff285249cc79c939b2a7e514aba2c9c5101a60c4c6880f12465463e10395db135e17ac336918eb1bb634ca8a8457138a630425298d9137a5be42598ee5094e117c0fe90f931ba49cca8f844705ca54fca298e81044a5d144da85eb0dce1c7c33689aeb1bb271440495db286226acc6d94292c7a126c2a789b50d0e1a7ac6dc9c7250a27144d9951b124e495cbac927b11f644bac6cc457138a43e44019842aa2b115c4e290f92a2a26f44019248aa2b115c4e298d303fa5454c6a85eb0cf6463ebb2871eaa2b115c87c98d7938a47fc4609272b1ab040402d914b2769634ec6984a708ae07e422f81fd21f22714c6a951b30fa635caa198d12aea271c24989b52a2a45744d758d7aa364a144e298d7092626d499785e30ff61fc4a299345231d635e4e289c7124e215c8af58d593666354a1495171e7261f42f19452b1ab041c93791ff3061634e22b89c503f2117c87c85eb30fa546ca8b8809319d61f638f94c32b6e09aac67d169224a633ac36d42930da61f2ba2d5db2e8a0402c68c9c5124e266c8b456db84a64abc4d986ff138d633e4d9942924dd55de0fc845d138a43e48b491250e3e55dc37686df0d4a24bca8d983d136a4c9c34f935b036e26bca3194c1080e28e425589bf235e446c1c0887d135a20e48d95577aaea43e48b4845d03f21c7cc6689c524e6230487f91252a3e26cc85089af2aee18bc0e881892572451ca8c93270dca4d6aabbd0f924e607e48b49125214249bc4d989c50e3e07ec22f81fd08ba550ca8f95752aee633aac7d73d264d55de93789b32aee03c4a148fa72a2e51344df852125ba0dcc4d658cfa1fe1c7c46289bd229650a4a8b98cf02ae563c4d692cf2db5633e8928101289a0d1c83b974f288e42a44d582711da626fc9ad89832ac96336b9286b11365632e0278100b193055c88058c78c5a51a4c62d011311d5c0e989912f2e06113ac61c25f2b2a266c95198b9136a1bfc12989b2b1830974adb9765215962fe12e95b721fe52e4524959ab17b156c02789aab177565412f94b8b173565412f94c2a8fb51f44de58b79c824332c5ad1ff020d62ce33690acae43013c02d9720b1631484a2f5721ae4226f2a82c7c32a0962be4e283e924d162b602d81049e3b46ec9ad8f1d28f55c3e4df8f5d1ece5c3a830c50f20c162ae91189aeb153056c1d658a7938e457c52d94a8a35f46bc1c289aca8e7511451a9472b14b003c00a89c8b1474584a2f58a1935e1484904589f90ee5ebcb6c4f65a99a3d94930589da64e3ce4a66589b9a4e5abc69258999e0660a2c4bd2b92361625681d9752b1275654385937128c93c0e33a89aeb1133cb4c3098891e06040291cd23922a1624639a89aab11f518c7d1918cafa30324be8588d935e5e3c83d588b8c4a56dc33d9466b1136184c345887880e4cfa89bc92d226d62168139310b1074a1424d951723696206c3f80c5016250a48bf8102aa2f124424d9516b0ff040408580cd22fd407680e915eb0fb40a4a1480db2abd52ce4da915d26ea531452394b2b0f758e411c94ccae9f1464ba75879900647fc4de805b020561de8ae94bcb0eb0744a335873a04a616498158718b6e491ac37d3d530b14d668129358afab24bcbea586d819e557a836c9ad248e49dc836837f303561ae4d796d52e9d61a6085949730355826028960930c1619e1c2962ab0cb4aa48c2586382026186027914b0c494166a63947b08e259aaa74d35529d15bfe79596feae975d2c43b5367a6ce4162841d367210541d683a8beeaedf41d45f65065a0ca5dba842cb1916365a6484289b2b0bf07bc0ed9456ab2b05644d685e502c626da9a8c2f326a158f63f8963caeb75d6c4e35725a24a5c92a98c0712a615dfebbf89b0ae9f5d3c4d655b38dda56ca7afcf5f2b2954aea9589aeaadf55bc4d74fcb9f9626b29bdd37b136160cec1989c6b097612c4d65835817260d290bd217136d607ec0f89c4aaaf555c4d85751aea226b27d3c4f71f4d5b36b6689b0ab7b13dcade562181725882b2cc05b2cb159862759660adab5b544d756bdad7a2712ad3c7fb2b4d617628c89aeaa7b54f44d7551fa1f2547abe0d7c1136d589eadb9626accb59944d6585ba6724c9ac2cc9b5047e124c99358578f6e5a32c16cd2f1a6260b469358559ca64332c29c34b29be4562b3bc36b06ea50a2c0bd28b24e15dc6372983ca1c353bc86b90e12ee226cc639969923a241ac8f290d527be4374c0b8d0517fe34648738d33189e354c6309403282e59dcbe74fd79fae49ea7eec9b30dbe3f72c19c2513065486e4d5855b09de486ac28d47b142651dac27ce8913913f7633e8fdcb09b346468a8d331a5e354cc1551639072458ac25c55b0a36517a9aad6ad26aa26faac5d3752b16518441491b2aa7f23144de953f05d60bf44df98498bc620bc43b53d7888e4f5cc2455b7ab6e61260ea89b6b08f26b42ef945eb08b4dac6f45843938a23149395841a4664494a4e583fa62622fcbbd583d938e4abc88356f3ade627128b3d167105e26fac1dc457138945964df837d22c960e6adb81d121fd60de622943d188d525e0808f1902155fde4d981db2fed) (q (ReplayFast.packedGroup 6 0x4cdaacdc457138a269cacd4fdd935a3f74ac54f9b935a52348689374ab1b24bc9ba552faa5e27128d1c48f07f612aa8cfc9c7083a0e3ca3d84a5233d5bc622b89c5134e566a84eceab24c15dd6248836b09553a3e4d989c71d6e4abcc6ac24729713adec5c9763938e3d14247935aaecb0d1ca18544d90664dd2951c8e92aa162e64d990a1257255fc31658d3880e101499f9781af0226faa51d0a913b2528ac25c1052bb60144aca984b1355630e83d901ba036518aacdc457138a07e40fd81fd08ba43e4acd98c31366634c939954322d24494c5c9843117626f4951953f135e19b4967939b31824284b92944d034a4ddc8a5862ea54726b487c8457138a634c93988bb118262e4aa198c3136626bc33692a32eca44b4bb18eb6a54707f40fc89af0cda26b487c8457138a634c93988bb317245a48929543318626ccacd845f24de513483b924706e650a29bbd0772e9e14844d59377288d62e6c5c89aeaaef0b944e458b988ae2714c5c959531a619b4abb58d3b18626ccacd8457138a07e422f81fd21f2634c95188030fe21fec4de98d52b2a62e433d9281319249bc4d69429208a46ccae5923b294e26fc8d7840509553af6aca816121fd4a8e22b88091389634ec6998c31366115c4e281f903fa117487c92a3236249bc892927b2dea26f48ff88bb2c82202408298ad22963af431752a3a3fe62e44048106b1a7634c4e398c31366115c4e281f908be07f487c92a33172081c10595b31d1e50a48ff89b32eea26d484e9439277d3a3e22b880913894a8ec6989c73186566c22b81f908be07f487c89c5101226cc4e292a3285247fcbba89b51d1e178c9df52a3936650a482289c523fe565407492a31d1f41144da9261024a046479689ad0fe246cc91d91a5137d4a8e95193831d1d634ec6189b32b36115c4e281f908be07f422e90f931a65bc48d182072b1a20248ff94291f365dd6401963d137a1a1ca1889ab0a9e1a7a7cdd0452b2a3e6c747c9ad0fe21fecaf49229236648ec8d791a5137d3e6e75e98c8ab1b4c9c930973d303613228d1c9b324de62e48d198b58b1662d2b78d8d3318626cc22b89c503fa117487c9125041e49f4b7a89bd101247fcc568105229622ecb208ebd0c5d634ec6189b32b36115c4e281f903f6117c0fe845d21f2634c4de96f1142646c440491ff28525634a1881012c7a26ac8a5854f0d3e3e6ca2d974f135d56364d98a132362034406989c524fa4c4caca958d01d23a3cb7c8449080a26bc17b9505137e19b4c6497749d1f56348229313083e46ec20e84bb207e44bc3f887fb20563a3c75e9321319226b48d9869e9d1f3b5c74789c91d323a840aa90a92ef626b4c2e933e9d1f3a2c74781b9261253541b789beade326cc85092af048e3af485658d390062712b7ad6f51389630ec6189bd08ae271487c88033085635e7f694c4b1ab47fcc6a58c3b186635c2f189acb1af635cc61959b03f2117c22e98d30e121bb436f9765138e26d493092bf1e3a06dc4d794c128c6101c51c96f10955634e87c8457138a58d4c6998c303fa558c2f588c12c0e6352b1ac9c5116258d2ab1d8c331a6115c0fe98d70bd6558ca8481011d6e27144d7866d27aa22ecb2c5563b1a6115cc6b9575135e4f5475bc9af0cda62ccb4a94c0a61326bc33688e12981635ec6198d32b36115c0fc81fd21f2635c2f189ad0bd6271498491ff2a8663444e389c5261247fc75e95751d6e42b4b4a952b30b14c26a188101261226ac8a58ebd1d6e42b4b2c862f2d2a26bc45888bb226a5d3c330915d201e4094c2c92569d7b19b44d753c7935a0bdc1bd83ad3036514ac6bd8c331a6115c87c85eb31ad3b8e460927a9d6f1b7cbb29326b1af27140fe98d6b187634cacd81f931863adc7719371278e1c7ac6bd8d731a94f1e33689ae9dc74c9c36f987c9d6f3adc33689ae9d6f3adc77198c331a6566c22b89c503f207f438f93710dda1b7c93089c71d164f1c40495091d7a576a9e3c4570e3e4dc4abb4ebd9d7a040420e95c69d6f630cc69959b08ae07e422f81fd21f23adc38f89c526e21bb436f92612e9251ec9e3981b2bb53ade33689aeb1a7634c4de8457138a5634c5c95952b3607e40fd845f03fa117487c8eb724e6634446095630dbe1c7c33689ae9d6f565475b86df0e3e19b44d74eb7ab2a3adc376871f0cda26ba75bc9c531724c9c9308e8b136a5654ac695630cf64a04460871f221a60f493d973d1dc63bd435286b10c5a606c7998eb706722024c564eb79d6e4afc81489ad1d625cec4d58055035e47bc85482991d3253444e4581b9e663c7cc0d5563a64e49844da89c5135e19b438f9563036e518ca608407147226fc17596332736545693d86b10c59558e4e391bb1e3a5be495f92cf1359630e87f866d135d634e22b89c521f2200cc215225af5e4892acdd59b137a115c87c89c51006610aacdd59b08ae2714c69959521f211740fc84a531725634c6195632a2a1c7c4d995192a2e117c4d798d9257255fc316957927360baca8289bf31925dd2c6cc9b3285246c2a8ac66d135d558e94289c52a36249c92b871f24f6558cb7c88bb2461630eacd98d32b1a565425298c3096a546cb7c871f0cea26baacdd8d32b1a56544e398c32a361c7c33689aeab1b5654adb958cb18726cc2488457138a634cc5c84a503f2117c87c98c32df2) (ReplayFast.packedGroup 6 0x5a9cc2589b5136624bc300869f268a0e044df98c7147241dcba7952b13565544b9c89bd0e660144a235345936a56dc4d69453248e41dcb13918d080e26fc25597512bda3a3c4d593450b464f42aead59b30ea26daaebd59b28cd5636acd845703fa43e4ac695d728ce27144db880923fe04048a595b72baa26bcb0489ab2e764e14ba7901b30195756c3a89b6abaf26bcac695d7137e566c22b81fb08be07f487c921d2baa26dc4e285530ab626acb049497021647c47569029208a46cc9bb89c72d4e51944d9892f0ae2475a9bbc9c5124a26648b455d5a43a26dc4e2869f3096271c8ac88b1117623144de94652baa26cc11c89b5235a5d3c9bb8051135557564e28927133245a2c25c9b7242e5a9c907541fa3ea1884a0f558d935e566c4db816102ae5634c2595952bae26fc22b89c503f207ec0fe845d21f257544de88c522b251a44e39125235224b449798a526e208fc4da867d0d3e4c848d9958b23c24844a628fe50ca6193c8ae887f2f3a1d64a3858a5938a2314a34959522b244944db8161235224bc4e3815d02a251acadb81cd2f3244fc9af914b0d561ac44d591f10d3e4c84ac58e8f28b24d6c20e98a49d1f4a1424991b4a35326dc4e389b323523a3aaead59b136e055cac695952bae26fc87c95d50ab61464b62973b251a46bc413882d1f3240acacd89b708ae2714c378999138e469424989b50d8e19f4a3189b3235356dc8d4586f83f2566c4db8457138a43e4c3755d583fa566c4db81572b1a5654aeb89bf03f643e44d5805123e25c4c83b95d5104e20b4b3591b320564e7c34f566b83f2566c4db8457138a117c22e90f9208659acc37d54324e6547c8b49575118224944e3840505d64f5cc3755d583fa07ecaeb89bf13560144b89907723e2566c4db816102ae5634aca8457138a07e422f845d21f2517ca30958b20865754b35c9c51332268c4e3840505d6480c8148019239246ec8f9825b26260f44b359458ab1715848d993750b3e3f9c4da887d1332562c4e3558dab2a575c4df959b136e115c4e281fb08be07f487c815710061fc44de958d135e5b144d58271259247fc02891f12e26041483b8ead28be46cc82290291e46462a964c45710122712ac6c9b7138a1fc499081572b2a5634964869eab1b200c4de89bf20ee26bc28c89ab00a25c4ac25d5d7137e566c22b81fb03fa43e4c25958d135e26dc4e287f12642200c4de81572b2a5434964869ea643209c8d952c98d223f2aa86d0770a325434b89558dab3626dc0e895d7137e1014acd90f908ae26dca35984b235e271441684ab2b1a4a1498992c92a3e271c990824726615636c25959b136e20b441391af2bae26fc22b89c521f251ac25592852b1a271c4cc91691fa6249c81589b3273a26d434395ccab1b4a14acd89b708ae271487c8247047e12cc4d989b52b224844ac690fca353091ca35584babae26fcacd89b708ae27140fd845f03fa43e4c258803137a26bc8d481d1080a58cac25c9c5309623044d19272b09756544db89c503a21014a35963326e226f4462915928d2271c123823f02ae26bc4d989b52d8a54bc497867d13561a7c027856123664dd48f094c520ee194c8ae94470e5651c2b2ed16310fd46a6aca815710065b144de89ab00aa09c4b8991f120ee517c2a9816123fe62b44d187f11d5a5d9c8d991a9208a5972b7bc36f09555736be089c7133246bc41689b703a25f048d2946b273a4a149b889b52be646d2aebd5d7136a5734acd89b708ae271487c96f7309661d4a3395b724ca26bcaad946311ca23a4b4a93970c7247d452998c6b097566c4db81572b99575eae6959b136e07e4aeb89c7242e08fc249812d28d6498411b95b7141e5bdca3155d7ab9a566c22b97052b6e26dcb7b89af20f623944e289992fa55f5624c84aaab1708fc2499260a83f3ea4a3155cd88ae2714ae6941f2b3626dc0fc845f03fa43e4ac586910aa615842a6855b135620bcbea95d723fe294c3f88803236626f48229431309650a44d996351eaa271c493986d24f64dc437a88bb2dee26bca3591bd2b6e584ca664f55938a15842a695d714a658d43f891b3136e3d5445d96f72f2a51827aad6f728c246f48f08f5527164982aebc9b7138a450c4e395d724e626bc2909461318e4c84adb946aabaf22ec45896f72f2a51828a1c9992b495e564db986f2b6e1864a359371048e08fcbca9142b0df26bca3191ad30dd5f564d589c5136e0584a3397652b6e26f4b0488c5020247fcbea96f728c1562e417958aafab26dc4e2915928d2271cb5394d72fa9562ea0f96f728bd5736ae6941f2b36115c87c958b2bae5bdc417945e9d4326d49d6c239047e4eb44d94e99901249caaebd6f7136e20bca308f5503a251aa7aac1610ac227149908f5524e6575c42a95e9236626d47f69398a64327144cc8a53138e51a4123823f2fab5f544d9558bab9a507cacd89b708ae27140e8946b26e25bdcac58691135e187c31192cf2b7220bc7aa89991286271c1239494ab1720bca2f56f78a4226baae6d59b30ea26daa0fd59b136e5654c3a959b08ae07f487c941f138e2714aca89b728ce5194adb9893135e148483d9463318623a49cb95cd318e161c8a596f6ab9b22c48fa91ad2b9a5d62a0fc9c52b2a26dcb5394d7136626d4a3395b7135e1484a0f907b28c623a49cb863923ea))))) (q (q (q (ReplayFast.packedGroup 6 0x3d56b4092f7021e40a2b1ad04326e960ae6998d151aa634bc843982aa1fb1c8cb9c55cdaf4e43327e9cfd920554cc6811901f25f95e3e70e954912e625d48824ea5936a19f49ba91b4a61719fcbda52c98c0a19ac3174f779eee49e2b57d05f003a4f62aefd88d2fc63544a0194191a3647347128e872bbe5484a008d251a9a5abc68a8d34a12337448b18dd29e1b168c4da578ba85a5e2abf1cd1f1a6e34e469296af1a31600e865936b1bce600a9d7c465220d3dde9b08e54b0d7230c338911cafd71cb4bf5534987f610048164f859e8a3cf486390cd2b0a3a1ac46cd7f2a0a35f2933d519037a4c9a881c1b722154e36c619336b0a7519c135866d26e21c7ac52d8a502c2614c9b895aeb0a762944d7887110e6058490e871f30e961be48d9470a73f44944939268b14b05844d7921d314a26c49cf89c730de43e4a4894552102614c9c681010aa6440c2c189ad135618bc1bd97513096402c7d289bf20ee4632c29d0810c4a614c933586f82c226bc90e98a5136221cc431914b0c4a18bc9c6986f13565b1487c900b292260d47d2974f20f6630c7fd902eb0df4c4c0b089af243a4e7c4e3885910e20144b0489bd138a49a43e187b70f7e5ebc45e8453137e113c1bc8f5f23494e7e4d7939f137e1edc4de986f2a0a6234c52886910e2058487c921d1f0946de0b090770a42147488d984b13553e160b083471f0a26b41bd98a92686524483d9463080e3ea4bc6918d07be55cabc6d78d089d3e169069421213e26ac840942ea73f61bcc4698a502c24e7a9c6c34b068e271446289bca73f26c4a828379135e1014434887110e6469490e90f909264e7c4da9157292251544d99081048e5a9cc3e938d0dc21b04bae94630f1e41dc7c2961f248e26f428687b3308659e44e58613214d61bec4698a510d221c4439886302c21efc3e287b50f7226f44df834706f261bc1d691b7135e0e2c1bc83471362058433890f922ae26d411f94d709261c7c13584ab256e4d24a4886eb0dd25d7c350862f20f661ac7bb89ab275e014494352678b0604028dbc1611366091c8db88c124ce43e4939526782c226cc12391b71366119c4608247068e058422a94292596499c086914b2cb24ed4bf151b793660d1c4d889c508ce43e422a928b259649d49338e7d020e26ac2ab9498b11b62944d88161311a46dc4de834705f2016c91e90f91e1a42444df87b9135e0744964844906f662a425e95aea12326f41bc9091075a26ac965910326163a9408151b78f6e1efc8db52c990e6218c4d696c5277626acc58804f211e46de4df81d12ee56236c46886910e2547a9a4c38b26924914b6289aab11b07444e2834b02c22714a8283e124d262343dc89bf080a0de48db8450b11b562c22484a9236f12ec1d658a588ae62941a389bd138a21a443891b6a73f5eb413551b7918a4f02c52c457314a21a443891b72a0a4e7aaadc7b713794e7e0b089c5273e26fcaad84a9135e623447092c9278162364d7921d3119556e0b089c5273e26fc1d6955b0956101c87c93c108be26bcaa192cb2f1e26bc45d94bd22ba4f544da823f2575556e0b083ad273e26fc24984b7136a09acadb89af2f1e556c9e084a525931174b81539f880a0de425583ad2a3e12c422751b788ae27144348871118246dabf1d5b728d95756ac690aeacd75d944d5586f86d20e1c1d6558baa0a41ba9bbc3ff2059629622b98a4ac1b26cc6a08d3f2caa0ab415a902d2696559aaf9c9b5201a57ccb0658a5b14a27149bb886910e2218cac5986f2a0a59ac4de88c5278159ae0b089b32f2e56dc0e89573135e08e41a3966b137e117caea837b06d650a473e95db2fc626aaaeac9af2f1e26cc1d681db2baa04348a5988f0c5d59ae1a389af1366076c4e28379080a117c9e695ff2baa56d493795db021a495489292bd2296518cc61949f1ffa4e5aaead42930365752ac5c9b52b1627144348871278161beac589c510d221c49e0558b938e562c372887110e6058438f921d135d562e434887121f245a480389c522da22ecadb816126ee21a4438950530ea2314ac589bcaf3b0144086558b82c226bcc1195ab080e28e488d961eb14b21a443889c5138e249c87c9168a6ef21cc4319621135d4bae4d9892f1f8a3efc975580da00e4044315501b936650a4ab04f5b9eb64a52a26c9ad28be513491d53d1ab6e19d4a335133a0ee14648999246a68b3454a008d351a99612e4d680b7248d46fe91d945f024246fab52d6a5136d47f640391fca483091c92058d78cea1c7aa93c3fb2a4e12aaaebc47f0416041aae2c9b519325f9cae258b1935a20bcc58559b937e4a5493f82df309d483e122823d241d5636ac689ad2b3626dc0ab95d6a26f26d44d9867d226e635a977c24725de26ca89bc9b31fea44dac6bc9b522ba635cb7e573d936a271cc2c84932e7a44329acc2eb24a547fe24d84aaabab126c93055d7ab1a26b4acd89b708ae27140fe95d72b6e57544d7946530ea20248ff810114a658248a5971f13561894317974f116222ec8bc915d201e4d649cb55d5abae5634acd845703f607f487c95d5135e56dc4e2955528ca26dcadb89c5309645a4aba974d1d41612ea3289b72b6e2714c25946911765d344da823f1332271aba6c9ad235a54ac83b8a392e99612e4db946526e256dc4d689c51286297431689c7242e) (ReplayFast.packedGroup 6 0x54c49a298c3080e23a4c7384ab1dca4a1411291552a8a011c82498f9035d5626ac489a1138d64ee4db85eb327664cc87f593bb27626bac9fd051321a346cc95593b936e17acc9d89a1326652e44d389c5256264fcb78992331e164fe4e389b523320dfc4d794a388a6271c4da849331e24ce499393c31e3a06dcc9ed921298160ee95889a7138a26844e3983b136a4664249837f31e24ce49e1846522f649a2c1dd2b1134e27144d086df2f0626ccc1d90f908a65fbcbb192b8b27726dc2f585572102101c20083fb268a26bc33690ff297253044d089a725622714c9d993d137a528c36098f0a947271c4da8493218a63a40db94a31db24c9ac9ec9c7135e530488e88bd116654ac9ea89b509264c9c99c98f0b2772714c9d89c50d8263c2c9dc9c7256226ac84089b5092643140bd81b7264e3b6402790a8b2732014baa5937b21e30348735925936a4afcc925935af9e3a1ab7ec9692df964ce33689aeaf7f5efc817593188e24d6ac97c41d05ce113ac96c9ab27b2417c0088017139164ae8298d3526aa64a66a99928ad5f5abc4d5555d936655748155929a10e609ac93ca49297164969e18ed5299560166f39804b2471a3c3609347324328e4a31591f87be2712c8ececf1da24c9ac8dd3e132155736ae69332a9d34794c6c94e8b2334794c6cd3df320560ae4de8d252f4a60aaa83d50720a6626c69a98d8aff706ecbfd5917a1ce643a7e6d1e528224f7c82899031f99645683590d4b00f2fdcc038bf4b2273ccc79c983cb223119c93450c5a6b6118c81650e1a0a26432bfdc1b3139156ee336911eab1310741738448a92715d480394929f9b6434be74f0d9e1a2d2a908d36926dd528ea5189aaa68f53043609490a54b414c69a93551a9a60946a498ff27c2432cc858de726d6378cc554f03a26a18c2c55d367239a6002c77c553210263bcc55815b06f6491c4d7907711ca5712c55d8ab136e26a44db92b11e0642b2c16c723287d63bec7789a9136e62ac4ce89c7048e26cc11f89b5134649744e24fe5848e26cc7f38fe4b1df63bc83b89af11ca5716ae289aeb1df1ee4c5585530ab2152484098ef138e4abcc16823f048e26d44d9867d254a56542be8573248e49dc9a391af11023f6481585a31fcb3f9490852a5847e26d412389b30cfa4abc3dc85590a924a947e687f30ad25622952c247136663d443d92a52b764842c16c9b70bd6530aac4d589268d57163388654ab0f561cae25355a6aa60b29b9d3732ff56236ac3937326aa623487053edb11a4fb2a78d58729e1541e9aa988d2a0d5a6ec46969aa9d3561cc4694e8abf36234afc540bab0e4dcc9aa940aa3d3561c9b991e8a80b561c9b99404a6cb4dcc9b250dfa6e6437a864d373219143bec4693732b0e4d5487753dba6e64f6a86ad37321a941369aa904ca09f4d54827541bb11a506a829d35520a5539ec4694e6a7cb4dcc9f251d5ab0e4dcc8ea53f3a6aa4fca8f1d3732b0e478a9b7d58726dd436e86d958721894caeac390db2655643eac38c4eb21b4d54681590bb11a360a83ad075180d41968328bd4b21341d46045907ab0e3142c82d58718a5640e9aa8d04b2034d5468358ffb11a3612c7ed88d1b0d63ee8328bd2b1e343e422b9490b1df1ee484098ef31e246bcaca9246b1db34343a38d0ab15762acc7652cd9a663454c6ccd5331b162aec5589af11ca41dc966907ab15762ac4db58f982f6060c816525da1f2115c8ab58eda102154cc76924702ae565491189aeb1ef5e94b3a58ed894e63b2786cb4d2ada3c327e9cfe51fa563c63dc98f12d254d1683b933eb1e33f343f995a4b1db63b4c7891af268a63dc0ad84ab088209aac7bc5eb244626ba9a2c54931e23f343f991af31da26a42f58559268a55948b184ab086651eac78d8ed0aae26ac2a9908131e263dc0ad837b24ba491ac7bd8ed31e226a42f587b90ab2152443d92a52e0e5a4cc7a9163205620244e3910728f641147f389c508c6119423389b3265e26bc966971d08a6115495f902924c2532c0f9966cb1eb21ec9528fe5205563ce79090fab1e363b42f59223135d62ae2f598aab1df44f4b49857d110163b64db815728c963aeac69156b1d33b247659326a68b2674ad25693933a5a4aaa9d553136d548613594652b6e2684a8d871ea74f02c49d357cfb11a347c68d8d391aa2500c84397cf2a423614c4d9344b1cf0f840e8844cb1cb119c85058b5ab2a62d2ae3c9bd230a571c8c358e3b086200c4e258e1a56252dac6fd18502094a5e4719296aa7754ec850524990064922ba2d14b0209463e6f09629304d636e58c89ff16355e7ebcf8bc6b1bb3454c6ccd2f304f6234c1351efa2b626c2b03c5e313521c7a839d3e320e5558e83293732b0e4d54c468bd317d2300c8ee8c5118ca4744a7690d72ff62f3c5f28bff21ce313c630941727f24f7c68289b5193655b4a08906b20a24354681940d1a364da4699936f1aa6504c84393eb20a634bcc13cd4f304d53564da81e5261326d40899260a5f344f44c48f88aedf26bc8d68a39298141e683c89b2a30f461c4de5837a2ba1d04ba950dba0ea303486d5075a0ca41d45e9983713665dbcb56d58317b960de8329075262e2f4aac3d587306e26c29aad355137a5ab497c89beb0bb246ca2a579585c20bc44e45065a0ca4dce5c89595171d4be697c93731355)) (q (ReplayFast.packedGroup 6 0x614c404946b134e55948b184a7138a51ac4d3910721f24af275fc57f136a56bcba389c50ab21524c9d9853138e08fc4d78ebf233a055c2a99081248e4d14a324ebfae8e64ec2a485592b5e3afc0e891af06e60dfc0ab89af2b6e26d44e29853138e124c11f880928ca269cc90871f2aca55ccaba970727aa3ec47d0916322561ec43dd92bb261a441c814847313653afe4da89c530a6271c249823f101251ac4d3956522c6441c87c92bcae8f64ecba381d12b6e3afc2a9908131de56542bd92472f3218bc83b900b311d63bec7792850a92156473e913d32765d1c0e895b7135e3afc2a990812b4a6484320972f2dbe5484c9c937104b6091c923962711d25e8c2c1862eb273055ca325521ab4a49744d956df8d9663c2b97c9a12e5d5696c7797471d7e64ec2a99081136a569412d96deab4b64ecc778e7d2b4a26cc0ab9520ab4b63bc4da849b093215242ac95af1cfa614cba395b73276447c4d78ebf0aa64204c9095a5137a1154c9c92bf2052512c0f690772c4e5334c6188e9036e18f4817845322155696c9d85492b5e156473e88052b4a055cb5258ef8afe63bac91c407095563be2a485592b5e39f4c298e4331de64ecba381d117ba30344d781cd03a656dc75f90911bc243dc712855316ce420487c958d08a6115462b90db32465f9c92e992131e25ee483a89b318e6190436586c71ca612ac8d293e92a8e32645a6840707f610c46ac9905137a349c85f94ef2c4e5e7c70d8c6921ae491ca2598fb23a64dcc12d826117d2479c5e78cd3180641345f293f123ba561cc80990720a2538c632990d23a247949ef99031d8a431c8668e871eaa5a6c79b8d3e9d8b119c76284c8b24715242ac993b2b5e3afc73e97470aae26ac2a99081324612ac12d84072c4e491ac91c9b508aa614cadb911f135e0744c9098f126723ea42559327278610fc324954731e539f64e3993b1cfa648c123916eb247271c73e8493136a49744d9516f88aa271c24989b50922119c92e98f1285249d273ec9c732765d1c0e88ebf0aa6420422a8e7d22de096c1239493248d45be75f84ab32765d1c75f84551cfa271c218910d08ce49744d94e7d938e26d411f8e7d136a46644e354a388aa528aba3d93b02ae5d1a87ed42d21f9614e4049142ac7f643cb1f990cae8f64ec4d7974728ce17acc295747b2765d1c8b7925d13655d1e2bf993b136a26bcba39853938e519c4d09852ae8f08fc135593988da0cd4934592583da40a273ec9b5138e124c2188e7d221a1194c924ebfb276055c75f58a9b206414468c990d1a6634546a998a8b24326bcadb99212eb939f64e3840107f64312b54ce5524f1524e4d9867d135e56dc2a9908120ee589cc6188e9266e44d49c994932e993d5668f8d371a3634cc6a994192f9e609c69f8d2f1d1a3d5468a4ebf895263bcc9d8ebf03a256dc88f89af070246bcad785530ab215242ab90812d52271c89e8e7d136643e4ac68453094e63c492e95bf0d0626d4c9c857b0bb217a4bcc862f25921834c47860b20ee28e42889811262a410c3d8902b2e8e51d4c918fff12ce4e4ac9cd13d06fe46bc4d59081327244247b195050b0a487a7b1c9b5089e63ccc0892bf20ee51e4a31918d1ec6440ac79c9bd066a63cc93451099012450a73ec57f0a921564ad796a906e60dfc8d78557210216144e3913d3272450c4de89ab2dde11fc73e56a9b2765aa44d991092de208fc92e89b4ade351942f589a10dda61f2884d6a913664424a6b925d13694426b5489b332763afcadb89af06fe0974ac456a99d7e56dc88f95af0ab21524b5484670bd64424ad296f0a21320344049268ade364ec12384671d7e56dc4d7837f2de2129cc7894a3249e3b16c0d941cade364ec12384672d523afcadb89af039a0dfc2ab89ab0aa6420493b934511d2528cba6904921f25bc422984a71d8263c4bf79763205a4434927941d033210747629154b24749dcc08811b2086521c8154ebfb276055c75f54f9b2165eae865936b2f553b06253926331e1631ea658ed524c156964d095a49d7f3afca3358a99a5e463a75fc9af0bd664ec3368ebf26e21c7c4d089c722de08fc4d9925d13693afe135993aab134974a5155afb2760decc77815b210215242ac85530aae26acad795891d7e2714404924720ee26bcc5495b724ca630ca3188e9123e4e5cac698c7283e5242c54d93b2b5e056ca334ebf86f6056c923907728a60dec75f95b7039a4994c619463223e101c25598f11e723ea4aa3918d137a412417b8345089e54ccc5490fb2486458c7608ef52f1a3c6c215839b29f210ba75fc15b28cd5626ad7993b02b661d2ad7d0810aa60decc9d815b248e41dc4d795af2b1227144048ebf0cda518cab9918d123e3ea4c914ebfb276074475f5923ade25242ac4d5af2102154c1bd993b02b6491c83b89af28a65624336934528c6630c2038457095611542f598f11e721c7cc918fa926e2546c4da95471366044c11392bf137a442423693c724dd5626c9d81d11d7f56bcc9d815b135e17acc2955af935e56bcadd89a7138956bead789a7138956bec9d87112102154c1bd815b248e41dcc7795af268a518cc61840721f2115ca488fa92a8e26f417b8345134262a4bc689c6ab5f63bcc9d84530e1a1c44840855306f6056c9238557135641dc4d7945303a256bca938ebf2b12) (q (ReplayFast.packedGroup 6 0x5cc46a85279937e356c93c5529aa52609aca1d077252950ee83b851d287626faa7cd825281653e2b17cef91df602ecb17564fac9e40ac58c8571163565069ea9326b2672ffcc8b56f1819a5bc29f0d05326aa34d46a78d49304a4f84c01d8ff3216600aa98c0db0211558eab197cf2a4a42129e3d01911c235046ad97ceade34ac481495172785440e45897e8acfb47f4401967cae4b076cb924f63a35e59ca884d1e727e13ffe95697ceaad741d49f4990518d2436c8e993fb27e64c5cc7d8beb18064774c838c6523a247949ef99031a3e4fd45ee862f17ca182c3028bff2ad6439cb1f97ceae6741acb9955219c4a3a1a77bcef72a4145be817912f2a453cde462880312c93d56aec95b4a5cf271481597d925cd556e8fe834d2ab62202a49d0d520a25034c8693691a36524aa7cd8ff20e653e2762c0511355442e46184ef0c49512e7849028af47080c0d7571180a25c42c9ccf271e66514ab91d7231365548619d9652adbf117cbfb4f8f937e356cb4597ce9cfb356ca0c93c51d0e26fcb4f8e7cb00b435c9b95279ac0a5f3abd3d3ed1a925e9c9f090cd321649e499993ef1caa58a4c024f8b9f163e3ca625675acea4fb2a49d4933255569619b8104ae174484b855841820e042c8fe81a3308139f67a295f9205960169b5980526c16456c8a940ca927524c9f55827b04e63dec7b902aa6772c6458d80db267563be49398a69fef3fdc9e14fa1924a527a89bd59502ae530a924d24913894bbeaed80cd2c5d62a69b690e7321e3184a0b93f929e24f7cc54537d9aa6463a760c157136d3dce0db902ca88b47e45089232aac316d4ab04fbba5621b9493781ed13695d8e89097629ef7444c939570b935646bc1c0837306fe448cbb195f5137e50a42f68725021652248a5970b1ef63eeca228f7313955d8e8d7837b1101484e4e28455257d55862a685610b7a5d1689e96ceaa6b0124069810aa3df4b4c99c9490a9470cec1a192bea6772c6458d964f2ffa4cea94fd69f207a4242ac4c9b7147e26844d389c7138a562494f94a32332115c4da90f923dd528e4db8405137e26bc33694b925621b7ca51529f936e269c4e289a1138e26cc23397472b12468c51f9081253e466425589b50922114cc788689251649d4a9a9233317e4ae4abf844d26261214ba28628a53f27144d989c708ce5bbc4de89b7080e100499f89af20ee16ec336929f2972644c958928b2ac2484cabf9678ab1326dc51f89a1134e56240959763138a26dc76092b1297219b44d75763938a26cc4e3846706e64a2c4db98f124da52e433689aeae674354b994f3d9e7a5d8aac4c9b7134e26844e38a3f210226bc33694b92b124df425584912a364bbaac4d2b10cda27144e3838106e60dfc4df958925df4ac44e289b308ce4a2c93a98f0a6fb26bc20392cf26f95fbec428660a68b50b47815493a6de504ab99d3eb281a4844a095787a6e6435c86c8b672d4641aabb7d76f135d56eea0098feb2230f84c88583ba1aa5032ba3d0810aa65d1c4df8557135601f4c1d838102ae491ac1dd83b138a155c4d59747137e56ec1c084052dba247cbc389bcab7726dcc1d89a71389423e02a908eb07760ec2ab89ab2e8e154c84089bf02ae5d42ac8d5950bd6519ac1dd83b2b2256ec4db92b1215a19d44d755bbab2226a44db5591b07656444db92b10bd6530aac8c9b730765d1c4df8381080a17ac25598bf1342271c25995912b7626bac2dd85b13693ec62029198a33b16042bd95a0ae9b5d34a48583bb076155c4d59747137e01f42a990810702055c923574d8c4a18bc7d29686a75f271c24993aeb26b17ac336972eab5f3c1c934583b935e60ecba389bf070226dc202866d136e17aca5c951b095560eeba38557135626fcc1d95af2b6e0e044db85eb080a5b744de9679136643fc4d089c708ce114cbb19934adbb5b744df55af935e26fcc1d89b70bd626cc336922321fe268420295bb138e5ae42268467137a1034b3c9935936664d4229957eb07726bc4db85eb0cda43fca5c83e1080a60eac9ad29931e13d166ad89bf1e8a59549e299349d7f4fe4c6c593ba1b653bc86b937320ca2fa4c8493e9320a31a48ef93f31a3e4fd483590d521ba2f94a06936d21ce643c630941728224144c868d1b2f9e34e46a08d3f32560ab49f5992d28264d949b75925936a64949e14f499e92511aba3d747138a64ec2a990811d7e56bcaca857b0bd6519cadb9799135e22ec458974cab5f3afcba389c52b5e64ec2a985590a924204c2989c7233a3ec40e8973304b6091ca499246ae673ec4c9d9747138a3afc4d799210c720744320912f227e56bc40495b7233a15242ac9853138e5ccc9a289b30cfa4cdc306891b2e724634a34878d0f2624bc358887f20563f9c7475345b27615242ac95af2e8e2714c2989c7233a202475f8fb1135e648431c81d10c8244bc8d1913f2b6e4d1448f94692b1a449480897ef22ba411cabf5345a68a2712b99c4ab086243e4b99910c9f6326bc75f993b0a921564ad79747138a614c4e38fb1048e26cc977823f26e244dc48d958d22ad3ec6c9d815704d55dbe8ae976ea33b64ec8ce8ebf135e5d1c4e299210c8218e489785832f314d1635a9337123651a28cec5490ab256bcba389c532764674c2989c725de20247f29565134e055ca33519d8a921564ad79747138a) (ReplayFast.packedGroup 6 0x1892899c9af226641eaa22c5bb20f5438e87189bcb083441c7a8947aa597271c4d892b1307a5354b4e92cb2ac95cc68d7838125c565866938d1f1a6e506468d969f32c1558e4628e98b18326bcba793d120f560e64d789b713625654ac8974f2b6e5c7c83d5557aaae26dc0ab90e6b2df12a4cb75557aaae17ac4d798390cda46ae87f871f26e2654a7bdc9af20f66324ba75557aaae055c4db959532d226baaabd875136202e48899557136a3dec8d5817f318226ac4d797d32e9e487483d52f3a1f2115cc6851ab936a26c405c91ab25e643e44d998d1138e0744ab14f7b936202e47bd817f135626bcba79731080e487483d5731ae6219b44d757319362115c4d88f7b0172555c4da911331820604b989841136645f485691972aa64ac49df8f1d29aa117c8145841936226bc05c817f13565d3c83d9463030226d4b9881db21f2117c8ff810b034e06ac0d1844d2376271cc689841288a3fec78b957b257e59c28ffd4292dc647fac60c9b1135e02e40bf89ab2e9e54f433a89bf20f60e0495b845721f2117c0fa84930936271cc6889b328522304c204f7b936202e48899557136a5cc48d590af25e643e422e89b331a2547c8b489c7224a124c7bd91bb26b64ac4c60821f298611342f184a928a54ef6a1498deaaaf555c4db815730e9555e4d880b92aae055c88993bd02fe26ac4d7974f2c565f4c90e907aac5726c44d78157017205fc4d5974f0cea41ecb15845721f2550a9ded55702ae4ef420384a9080a26bc4df9343243a41ea9ded557136202e4857845d21f246ac0ab9113277a547cbd189b331a2271c460997503a23b44c719111035d65d60e89974af470744bd1805b31c626f2aabc9b10172555c889959521fe19b44d75557aaae26cc36f9973215965d68dd951f089965ce31193bcb2df46bc891996eb1673ce425551c586e64712aabc9af32d226bcaca921d135e555c37298b2aaaf26bc8c185e32b2a26c422f845d21f202e48d59557138e46ecc5992b120b245a4c9c91251e7a406acb8c48f0922406acb7c9bd07ca5b62cb6d50505de487acb5c44508824a52bd1d7a3021565a633690feb2cf414c9aa5965ad164fb2cb1c5eb298540e63709038b06f60dc39d915ca07318d481c5961a59a43b2ae6d5cd138d5b7627584f713565b744de595f936246ec05c977eb2bb422422755f99a3e346c69c8d331aa65614a0c995b1d0e57e481e9528b2b7561481698031d0d6566c44942d1379655eb4e887cacd30cecb34810cb2ab413c9f1595382ae09aa74cce991389638611c98e0aac7055cc805373a26a18b2878d0f321ca379c9f79363b2364d8c878581389d6604c98a862eb20f15e4a5054dda6265beaa84d50929b96416b4e903d22c554e68229538b207602c4df5901847e09aac7fd313118a113c84589bcac9b49dcb269246ae7f26f4b73c7b72dcd5776aee89c908325cfa876d0292d3e49e2b88d7111355642e0d090a0a7cf3c4c0835407a196646cc22d84529cd3dee4e288c11ef543be8779406a837506c9f354e7a9ce4f9a872d41b21c943c6878990aa0eb41d48765909b21243b29f4d07527d163f6c8493e8a0cb41945f558fbb1f62faac86d06517d14376c7d8be8a7b74f6c86e50d5a1aa4372a06d3db28195026a04990ca1eb43d4c7e50f3a1e663fa82bd0573201415682a9902a1db43b4c8253e9a7d26412875d0eb320d47768ee9906a1b343649b95823b04626bac3ed87d28c9627e96c989eae4b08e4b92516fa2de27128dfd1bf1359416682c89c6ac7b2024b1e4fbb9f7626cac79d8f313893c7678e89c6b0f32024c3c5819ab2a6062839c9a120e55cc6b9889b0a5e74bcc4d8567d901259f2aadc34b2ab550ee28c943aaf735ee44d8585db0ba26c291ad235136162cec5989b6a7bf5a9c4db5875b0ea26da9f8d5050f8d4146adb81d6b21f101c4765445a88a26cac28d851138d51cea3989bca1cf61d44db56bbad762712ad3c5632b4d435e64d89b52ada53bc86b9373179e2f945ff90e7321e3184a0b941120a26434c7d8be93212300c876990518d2474c8f393f132024774c838c6523a247949ef99031a3e34dc86d90bf27e6538cab1563fa2fe594a966c9bd1a4e5a04966593398c22f94c995569a1b641d49f4990518d2477c9f9906517d2300c8ee990718ca4ff48f393f1320247448f293df3206347c9fa8d3728323d04ab4979f1a322f3c6998be51aa6463c5ff8d2f21ce58fc68a573f882240b2bf1cd372fc6349a874d0e9321d5e9eaca8157296d62de74398b6aa6354c4b2d5403a27a4072a98c3372a6150066a6940131fe3544a0198fd239a3894bd3501d938e249c80e973eb2a33ce409f561b9246586a7ffd549205e3ffc743594fa80663f2ca6c2791355652e9f89900b293346c68a8d1d1a7234ccc94cd2f3251600eb2a97cea0e717ac9965825b04a41ccc015947aa0a48f2c09d813135d637660689af2b0e53c4ab699149e8b347c69b9419278a3a1c68d8f451a6640b46a9956931b965166e88dd3108e21044e55813a256142ca5f532d8dda1c7a831d83b26d14bfe97f9063265959ce42185d910f165064d794c12a566502884d109320158ae4d798672c562904471967323595a2606b9688ac5f58bc02d92ef015a604ac13c0bb28515cc60bc81e3215d421eaca85e32bb256d2a0cd419210e)))) (q (q (ReplayFast.packedGroup 6 0x269c4cc89b5136e294c22f845d21f251a43169125202226ac4d789c721f25dbcc4788e928e241dc8db93431ec614843c6827924ee129c43f9449288e3ac4766969d267954be97689b108ae27144d389b5136e0744a978624af0f4bb44d88457138a269c4db81d131fe4b044de58ffa5da26c422f8457138a26644e391c5134e26dc4d181d102ae5a9c4d998ff19a6535c64c8c7118b230344d789b52fce4fa463491d323ce652c86d90bf27e62f74bfe8b3329da5e1cc868c0323ba31948e891e531b2347c9fa9317179e2f94ac390e12c1e09340e981cd21ee390472995cd14a643e49c0569591c223a489a53818172576c4e289af2a5e51a431291f70c5a40448a5860b270261a48c2834701963784b4a89ab2e56623c83b852124ed5a564d7974f09d2623ca318f8f0c7e6512a97c9af116222ec8d6976f2e9e5cac4d558ffa5da26c422b89c5134e26644e389b702ae5a9ca6b81d11366117c4da80b914a643e44de98ff26be2314a97914b13565a544df81d1135e18b4c47976f1472553ab4ac381240601f4c34813eb1ff26c422b89c5137a231431256f3ad3a21faaabcbf717ea5ef47b94ec1b18e4d6a976c9b125da115c4e253d1a7a219d47605325a48e49dc1b9837f26495da628e907aa5db4bb4adb97692e094bb6976815722024bb64d7921d25da20244d8845721f2550c9e088bb2aae5bcc4d998ff136e5a9446096952a5626d2aabd8ff138e555ca6b89b4aaaf555c4d889af3072101c20289bf25ba41eac1cc9c72aae60e497689b1101202e4c7f89b708ae43e4ab189bd27822304a8f97d32c1e4b248458f6320f5555e97689b12aae202422b98ff278222ec4db986730454b2622784b309555a9eb5389b6b0734bb42ef89c731fe334c4db9557101226c49e088bb1182115c87c954301725f4cb82960f0b12485c9ef81cd03a6093464c89b318e260e483d89ab20ee612c317860b135e4b2462c9599181a4fa463491d323ce652c98b85df16ce17642f489b108ae390487b838106f626fc6ac8de11ca65734ab7930d328a40ecab5992d179e433cc0258ffb1fe19b44d758ff93624bb440498ff25e626cca6195570bd602e422b90f92ac626f49e088bb11824af48b4845f08ba26bcc9a89b531c2076ca5b97252d2a42bc937862f09d626ac02b8f19259e41ec96e96dc9e33491cada80291e323c8c8c454b7a2e24bb2c7fd8ff0cda26bac7fc9c725da26c405c90f908ae4af422e98ff136a124ca5b823f26b663a40f190aea96f271c4da849329864bb42f590f91362115c95e845f101252dc9659789233163fe4d892ed138e20242f580b92782230487c8457257a11748b8971d1366091cbbf969523764d6c83d84a51ec663faa61d2ed0bd626c422b90f910124f048b491af06f612a443e974b2b6e530c4c1871ea98746bc976880913624f042f5837b09525d2cadb887d118263fc22b90f9094e4af422f845d138e530c12e91072d3a5354b8e995ea98746bc976880913624f042f5837b09525d2cadb9170a5db4bb40ab89b7135e19b488052eda5da26dc4d89705135e555ca6180b92b6e2304be9960f117643e422b97a32bb226d4b5289b3124e45a4a84967d270626ac8a5974f0c5e52fc89a902520424c12aecc8bb116254aabd1d5b7117622c44e392172a5626d2976d2ed0cda26bab75c9b32dd640ba976d4c3118a26f44d880b908be4bb4bd192d30dca1bb44d995d92de2576abd1d2ed135e26c422f9557298623144de88bb118222c405c90ad2fa65e8c89989b52976421c4d992f32a1259f49c189ab22965d3c31794bf226a40848129302a10f421c38f54bb8172117ca5d89b325e659f47bd89aaaf4702e4aed89af08be0dccbd198dd30da26cca1e92f32a1259f49c189ab22965d3c31794bf226a19248109872a5db26bc4d8845f298623144de88bb118222c405c89c725da4ac486b97d32bb64b54a9589b5092658ac95f813f299641dc9ea94bca22f5c444df50d7a5da4ac44e389af1362117c22e9557298622ec45880b9232e435c9239077222e26d424995b51e3a078c99393d5297e101c8cc5117a48e41dc4d788bb11624574a3150d7938e26c422b8e41118a26f446090f72f46394c4d995cd0dbe435a976c9c71362117ca6188c5137a22ec46088b1017242b4be995db25aa44cc4da823f09264bb4ada85e30e3d52ee4da80b92bb6576412394290922076c9e15133935e44cc8ae89ab0e3e52ec88b954ca5ab576c4e38373094e63744da823f1fee4bb678b8f1f220d63764d7915d2981435e4628d2719a2326c62c88b1117626bcacc8c0d27d231a45ee8b67136a55b4a779805321a300c8ee8c6527fa479cca58b331362117c05c93bf2ffa41ac86a8be517fe645c63093ff23ca636468f8d3721b6477c9f994e30926115c72089bd118243dc1c0837b09525e8c4df8d591bc226cc6389317282e60ec86b98dd26d237446e9969f21c24dbc1cc839729aa346ca0992ed3022095425e8d3327d63a0c96a905326aa3a6ca0090511a7e07647b394fb216d588e78e9028affb2c6458d97fd2c455e8e05c96e32bb5530ea618157136e5e8c33689aeaf476324a61d4c3243a26baa61c9b12986555cbd195092ce24e0abd1d3c11361530e4db94c30cda26baa61c9b10172555ca6193c0ac573c7c792983ca98754240809671a296) (q (ReplayFast.packedGroup 6 0x26b4913945eafdf26fc47097ee9d0726dc4d396f0ae1f1fc43fd96aaabfb57f44e35733a62e2f74b994f67937e3d9cb878e83289e0b7c17689c8af7b5ef44d75877b0ee26ba8a0c9c5269a1fec8a04ee39dc62712c01c9bf1ab6600acbed11330f23c44a14597b96665a649b259798d0e4172cbbcc592b1a315acb9cb4d2b922d2a888c9b702c2485abefc9b101625f7acbac27b0182511ac94cd1d1a2a34dcc9456719a6a34ccc4d8d149f7726cc0668fbaab9f26c44d696cf106e44f441d91b32b9e515a85bc9ad105e1edc29093a29d3720b474d529b819a4a6aa7dc9ad294e20b4aa6505192d646d274dc7f925b152064d489a12b9961eec3d89b4a70f4494883537788164dda8c0c9b523024e1c9ba9480b2e3091ccb85355936a5a8cbf39492a0a7394cae65781880a5e02860c387218155364d6902b104e5d5a96ad03b3259435eaca816129716456a779805321a300c8ee8bcf17ca2ffcc8b8c6723a24ffc6388c6326de5a64c8a5493993253bcc02990d25ba300c8ee8c6b179e2f945ff991718ce4ff48f3994b2656477c9f98c6127fe4794c6c8d1f27ea5f8c4d98c732d32561c8359492b0e74b3c4d753cfac5a4f3ac6ed0292fa25b2a7bdd76f1fe64632b65c1e92d95421e9f695cca977503c870593fa7d6503cc9f58019bc64d9e84193671c4a54dcc005061935a570c83057e18a8a5f82996c99b265959beb8a966ea26710341fd844caef35de44d64ed1938a49cca9fd53f27355ccea769805321a300c8ee8c6523a24794c6c8bcf17ca2ffcc8b8c61282e50448708d1b27d231a48e991e73296436c8ef93f31a3e4fd4bf19419259a64acc049732aef34dd4bbc5925ac722d2aa03d00b20f6518cc618ffb272939e673c92d6b08b56ec9f1991b27de58a4c225631935a5234b189374ac2358444da55f782c209aa8c7cd4d2b7643d48c78d492bee501aa2dc9bd28de516c139914b247941868309460a39726b47e18fc70a8a5d5ac88d4ef300a425496e8c6918062f3c835983b17ce2ffc8758c6527fa479cca590db27f64fccc8b8c6127fe4794c6c8d1f27ea5f8c9f2936f282a50448708d1b32564faca09940518e264445ee59399356013c00c91f0acdf5eecb3758dbb1b641aab8ac6432e295f8e68f97e2b1cb63944d958ff936a4c9c95d98fe9cf34c6473c844aaa9f1b942f1871eb1974bb484097470ac6632c4d5533d8cfa26cc12390a6b2c7246c8979336ab135bc44d390f909121154ac49963226e4bcc4d381072ca65b8c99e5589ade2120422a92ed2562562487c98f10d4e553aac4d6e32852545c25556f1a5da5bc44d4958923115bc6b7890f9095264e49798407319243fcc38933eb27319b44d756f1a5da5bc44d49589296e4bb2b78d6f1215a19b44d753c38e6e410299ed33d095554764e2833b2a3952063439480ade326bc33692ed2de226a4ac494b6ade3271487c92b12de21b7ca8d86ed319243fcc1a85eb0bc663c44da845525da1a0c93193c3261264e49d756f1938a115422990f925624bb44d996f109560dccb7191cb324a11b4aa751cba5621b94bc191cb24de3b449ad56f19366271422a90f925624bb4a8b942922e24bccc64954f08fe594a9c1c9c72b9a4a7cc9555d9aa0a1efc22357a38682278c19b9429248a042a8c1d1830dbe28fca5c51b9934246e2a97d57f2531609e08098270205537ea6f834b068e54babe2c9c7260223ecbe25871a0ee61c2cafd2452b6953562758057135565be255837b32dd5e2687c869ea96f43e4ac69454b24f649c87f58d5a5626352a47d58d291d6456c8a9368a1cb35349b495bb26de4394a098de727d652dc9f753e7b2ce4f9a965cbff30762f9a8c4d0f92b1a4a42c9ed93d135d5b76958823f2971521689e924d10f13dcebdd8f72b0474c44c119484aaef0becabb4f198d4e31c2b92d08101725152a5bd91b32ce3522c70c563227950be1a6942ea98726cca14902924ea5c8ca48554fa4ea553c93752f3a10202e4a2a556badae272a986ced124dd608e13c89bcb0cf26f402a82712b254bee97d89aaa0c7505ca0a8c7326de4c5c8315885b10a59ea845c6a1297148664d5851d24314b269228100aac74914b295839a0ee41eaaa7c1f929215a26b4489b2a27344e44d95771936a5e0cbb85339a67226d27fbd62b1fed4e0641c8837220e09444e3533daa2e3ce4a1c9452ad3b56fc897573780b60402a75c8c12cb14f869f094eb219955ee934957b089946de46193b2ae574acca4250f7934a23049e055cdab9a43daa00d40121ed3e167c290f6a6674ccc87b50c7a18e43daa96c8b12a5941f6969907caefb5df44d5552fb08626f29f3cd4f21e14b766019908a12b2f3c83252ed93624bb422b89c5134e4254b8256eb928622c445d96eaa12b4bb44d88457138a269c84a95b7080a26fc2548407135e26dc0ab92dd20f564e6c9c981b27ce40a2bc3c9a703a226da84ac9b125da115c4e289a7212a56dcb82509593624bb422b89c5134e5c144d892ed08ae27144d389b702ae4252b11c49303c60794b1158ffa052078c78e50f1a7c643c284ac9b101724bb44d88457138a269c4cc89c729ae4254c7f9786ac1726cc7fa960ab1ff4bb44d88457138a26644e389a7136e4dc4b5381d131fe54bc275857913565cac8db89432e6d46de2758589229626c422b89c525da) (ReplayFast.packedGroup 6 0x26cca97847f08ce041cb2989c7040a41144d0924d20da26fc20290d32ea266d41b795ad28a141b6c6190771fea1484470906d3281674e72190f908ae676c91a90812df65d3c4d5942f1a4a315c9f48c6920ee115459990db292226c48ad93170d421aa435689b519362c6c638964d217e53b48e9856130e6602429085b30b76479c83589bf30fa2d9482690d9326660ecc8a93f928224da482b905526de538cbf194132812346cce9837906960bbc9e69269089e268425d89c6b3a737844d08e53245e674c9c1572d88ae48d484090f933b65d3c4d5942f137a41dc2298455292226c48a594db292e11fca97915b0d4226d4b2685e30a4261f44df89a1245e271cc3484931d8154bea9789b2ac2b5854c0ec6250c5e402cc0e50f783a2097413095b721ee238c46f90f92e5a115cc7892351362676cba690812c2b59848a589ab020250bc23f89bd2cf259ecb0a572da1f243dc46f88e303a2097413095b7138a269446097192e5a4a04849927333ba428440481f733a143de4d4962703a20984adb90f921ee5154ced908133a22714cef99e133ba6714c4589ab2982445431659e1938a43e498988c32df626f4cf095dab3bf43e4a2a908133b626a4ce889c52a125fd4cef8107236e4c4c4de96fb33c350bc4d5920d135a491cb2696e3338143de13095b708ae56344e292ed21ee26b4b3e89ab0a3241eacefd0f908ae6776ced94552102622c080508dacf218b44de931300ae4232904d42f137954f6a9e9209314226ac83b984ab3b726c4ba39454b307660c4d859d99d5e40a2cebd0812e8e597a7acd2b9205a26cca8d8f58b3ab269c4e259b9869a66e2bc2c9c728f656742499784b3a747a4bff9028b3a32304c4581012e335424b8c58cb89124562c45d14b035a622ace6c62f13565d3ca0359cf848e08fcce0513193664bb4340910f2262576a8a0c9b325da271c4938f37137a45041a699cf02ae6734c65987533a266644d759d182ae17ac979965eb39b4bb48a099cf02ae26cc4e389271e6e26f4bac99cd203a44bc4b292f32225673e4d989c722fa26ba8a0c9c713664d348a059cd93664bb441d8837227a44e4340910f2cbd45064e397591366249c93d912f0c3e40748a09616a2fb26dc336917ca137246c84d59cb9a9e5eaacd0d0f933413f7e43b8fdf10f1446683b813f24ee0e0488c59c9a85e26aa9f0d62927c1671e84080b926696716b30988ab387504c9f59966b38343e4ce05959b2b2622489789c4b38326d44d992ed2b1a456acacd99f32b166fe5e29177178d66f67f78ff52d0959c668d9670b377452c028943ea4b70e0492d59b98f7e26f2c6ed8dd136146062a69180a69b4d344e251b9a37226da786cfc11e1966de4db85eb21fd66d62f189ad016e5654ba857f58b02542484097f4b36726d4b6d8700b36326dc9b887029ecf452c27e55699e7655a273ed7e31cf965c6cb889b2af7f5efc4d84f5d9eba3d9a8c0cfc32301657ecaf89acacd359a44e2570391825c0a77bd8dd13615936b2689aca64b4c944d650c5a18a271a97cc98525f14d364cc934ca18343044e35975b2ea26aa95ad2b5138946e633691b8aa5b54b44e2560b9fde582abb4d769135d586eb0d89c4aac35584976571d8cda5c72887d10f25d962ee95898bab2d365a44db5219ae8e4862c38d59530e1649ec9389b6b073101cc1c56c391d25b0a81cc66d20713bf677e8ef6a2b7456c4d85831aa1260c2880ce8322015bc6b7889b69e1b3f1478659afa62e4252cd6d43b268166ae0b093baa44726dc2f19222b3534dc4372946ab2ab26f469297a532a9669e1a593b8a1cb3a1cbde965521c96696aca95090b16040288ac10b292e56dc939942f068626f488a8441088a403ca388723137e09fc94a9379a95e51247949378a9bf537c0804f0d9e1a65cc4d657478aa65d1c4d659a3aa1249ca965d1d127fe31cc63093172596645a748d3e9265643548328c0323ba31ac8ef93f317ca2ffcc8b8c6727fa479cca594e332663184a0893ff21c24794c6c8d1b1f1e59c474892f732516686ac69498b33f02dca17599d9006627a980c0f501e652b2981c90712264c0c980910b23fb5bbc4de4ee3938a249c7715933a1aa64cc831590b936611acc85599b936e091ca3557aba7c643cc9b197aaa13b26cc63996992826437c9084eaf9d5e4272997d2850926546c99785a92971665e85781e308ba46eacccc66d33321c7c4d39291138966669589999332e46244d898b1137e1014386929121f2117422f999b235e12aca8c95172a36406c4d99125257a4ae4a1496f522d246c44de91fd03ee62b2ccdc9b121f262c44df89ad0e1a517cb108519135605fca8698e31379666694889c50cda269c87f4f199e3231ca948d0f908ae4a42ccbc66d332a3a0c87f599583a2654a91dd28d2476650ab11c9c7047e588ac4bd429312d4d669ac89be9f17193c7c55993a24e46cacc8d1af07025b12cc7d3eb23aa5a8c64d545b9356152c9468f97253b4a74a2d51bfa37a5f848df535d935a148479fc9ad105e5d9aacfc9ad080e5e0420289bf1052567ac51c9ad0a42628ac17d82f1e7e4d72cc6d0f912ca456449289270912115481589b3208a594acc5c923115e2592cc4c22524e9661e81599859fce3fb48af5925b24a2d32cc1d3bb28a94d3648e87fb2699660606c947eb2ff))) (q (ReplayFast.packedGroup 6 0x452c9dc9661247a65344de50d1937e54241a6833b2ab6528c4de9245205220ec41b9119207a40aca198fcf21a15d364d89747296d48e691c8964a9f34734ac290c72d5e53e486659479012674a931c23f0926498ac11d2e33046651aa28d6712a923ffc74390091a1a64a2ce9c9271332246c45d8964adef1eec28b85e92e5b19bc81a530b9366180498559c9ab6e0744b3c55b3ae8e48d2b13cbc7033e2f12c1ecc0d23b966e677e965320525424cdc834b207a44f4440595186e26542c24d0d325ad62a6b2289c4b2174494233949eaa976614afe5319936e08fca35540da3ba43ac60797e717fd44eeaca91af2a0a0ea4404921ea59b4b348145239938e255c4a59759247244eace5d967339547e6c0d81049e7726d433e86f5236942965f3931730755076a0e867d21493d0634394569e232f74788981f16ca0cec1a189ad301253bcc02990d069a34944de834b166641f47a18f411e76394c62b90db2a1226bc60698fd18d2633caca80eb163241ac86a8be5180a477463293fd27f647e498b983b26da645c63093ff27ee4134a0695052f5e1efc98c95b72c2a552cb3c990b19a6113c64d994b1ea64794a718d0b31b25f8ca0c98f10d5a31c4c5498490912390aa06d751137e487c413882d23b23f1c91b8999133a26847218e252b0a503492e89b4a81b1014669882d104e4764bd291af1ca62f7462b922f233243e4a35925d31e240a486395c12b6e326cbff90cd2cf23a1c3568c71281947e6c6780eb1e823cec4d9846b23f255fcc1e57518f6e20bc90f583d935e0d344de96792b6e19b4a3558499e863d0479d95052f5e1efc71295852a963a1c22790cd082a431ac85d67924ba26c4c85933931e1547e83d90012359516eadb866d28d93c4607f98cea0e719b4839540da1b642fc86e98fd18d2474c8f3904d29c253b483390d9179e2f9460291dd18ca47448f290571a3a34dca0c98a930765034ab68b64a3b7476c4d9581f82ae633a8f5c8791d36458ac4ed5b71ef53cc64e38f431e7608fc249935aa0fb271c7a184631e76115c4d8907d26b645ac79890f908aa124c4da9157313a524499c95feb13b43e44d8925d298541f611f8247136a49744d9593fa7d253bcc02906b21aa419460191dd18d6437c5f38bff322e319c9fe91e732964cac8ef93f326d24dbc63193ff23ca636468f93f52fc664ccc9f9325a1be4da49b79413280a4c5c639598fa0ce60ec9b4936f2826663a7acd1f92ab249bac67d8cf04d53f5e7eb9272b23b4ae44d992b12a361bb4c8e8f58a0db0744b19548fa1f2523aab9c9c508ce4a2ca0e59d5b39e5192c3ec4f70c4957deafb8161319f5194b0ad0f7135d5c6687c9718ac3f115c91a53398d124ce2a87d2852a1d612e83b89ad309602dcc449118a72b518cc619394ab7b56f43125379935641dc4df827126f2587aa03c625280e18ba87bd0f7039a074c0e8825d04c256dc87c9615138a633c4de88c50c4a61f4ade89a72e3161f64e288c521f25154a6d89a72e31633eadb826104ba074487b81d3039a58544e290f9319e26fcc90987d33aa26c4a2a949121023ea4aed99cd2a120cdc4d397192ae655d4897918d20da41dc2909324b3ab61f44df89c521f2117422f958d33aa4bb44d698730a4241ecc6198c511d222c4a03966f1ef64f244da91bf20fa5334c4e9869210247aa8dfd1bf136961f64df89c521f2676c22e845f2b1a675497689ad30e614842ee907b30fa23a4b3798c511623dec4da981f237f271c249919929963cb4c7f581f936a26b42ee981f25a646fca6658c58c5a631493d58cfa1ee0bacadb826104ba07440e981cd2c2a271487c98cf2a1220243f887fb339a4204788983528aa26b422e81f72cfa178c4d596210a32209ca319777251a40ac4da963928b653341e88f72b39b04048a59609339a1892c67d5b704c209740e890f703a60734b0a89c5134e101487c92732ae645a445d98cf2a3e5dbc4da9849234a466494289c7124a60f44d697512cca491c97689ab0236589cac694b70ac6153c9e987890f2e44f4a43583d8bc61484417987d20f6260c3c78882b0930de41c089ad0a4261243c7907ab19f43e44e289a721023c44a5b945525da07dc4d685e330fa633c25591af2c41633ea8b951b319d547e4e289a721f249cc17584052a3e26b497683812b1a587ca4898c3283e6072a8fd0f9138a269c8b491250bc661f4a8f91af1e12129c1bc836f070221f44c18fd9138e60f4b638397107226ac8a791b3296d453e4d898dd08ba4d6aa8fc40505d62714a8f844f21f245a4892957324e64694b0f95332a36518cc6195ab13664e5c89789b5283e40fc8cc9491138e11748a795b2ac2b43e422b99db246a4204a4889b1181a2f7422a84532c2a3fc47f799c92cc2452c4d581010216525ca17848908fe26f4b3c97f32e5a41ecc478407137e66d4b7b89b322b61a844da871f245e268481489c709263abab7bc6ad251654bc24b96f6ae5b43e422b99db246a42048a5810108fe12142449497021659844d58455292226c4b9697bd1e7a0fecce989a113664a64a618203092e12ac1b99889135a553c93059c98c4a18bcbf99407137a5d3cce4561588a6115487c845733b648d484093b1292226c46068bdd2c2a3fd482598c32b3241dcba789ab285e26f4b3c972d0c4a4c4c46296fb33a6) (q (ReplayFast.packedGroup 6 0x26fca51907f080a4694af689b53382114c23f98b3248a40a4a1498691e7646d4a58974f1ec661c475986850c8226accb69233285a013ca9997b0ad874bb4b6199c12a9e2714aa0834b0686426c97b981f339e271c4d78157243a41eca03840730ea12ac8c489a109365584caf56c3aa9e2714aa0834d2a124bdcc0f99cf138e26bc0ab921d21a2495c4da907b3186518c2038639285a5b0cc3a958b2e5e50fca2185db0bda400cc1b56c3a5ee055c4d7921d0c49550697992f72a9e607c0ab92ed24d255044d9820b31ae4622a1dd343287626fc20298b2aa83553c4e292f325ee1154976958d21f249a484d89af02ae4874c0f820d3382484ccd699832b6a657c84080b7245e55044d55983b306501a979d54f25ee27144d78157243a4c4c1f08624a137553c4e2983925ee055c976909b137a0f7cb7d958d210248d284dd54f138a60e497b815721360f84b7d90f925e5426ec1c954f138a0cec97b8157277226bc90e8625262643e4c1a96fab0734bb4ba39188a5ef553cb785899ade2553eaa7989925ee60e2ca3c92713324bb448d88bb328e426cb6195511356667c4de52f7a5ee48744d752f7b132553c83b92f702ae26daca4c6370c6644ba97bc407267d3a4e9f4932b29de6014c868c0323ba31ac8ef93f320d643545f28bff322e319c9fe91e73296538cc9f9933259664b4a0891e51d264384c6c92f732915e46bc889aeaa9f6264aa797a725da26bc203921d288a52dabd3c157136d51168409445248d553ec4c840721f24bb44d7866d306a462483d85bb248e055c8805899895662644da8493138e553c4cd97a72b2a055ccb489aeaf4f62644da954f2f4e26cc2558493138e266c976891f276a674c4de53b5b13226d4aa797a71366495c2558493138e266c24d92ed123e4ed47838337230a60c4caf8fbb28714ed6c4c89b52a9e5e9c4d992ed24ae4ed4adb84ab0926271c4cd891f135e60d4cdb973733994ed6c4c89b52a9e5e9c4d992572b1262644da97a7136612ac24d92ed276a609cba39188a76b62644da954f2f4e12ac24989c713364bb4ac6891f00a226ac90693b52e8e4af407c80ef33426624a2953b5aa9e4bb448f958d00a226ac906914b00b64ed4b7c9899136a12ac24989c713365e9c4d98499135e19b4c1a91890c4a18bc7aa85630a9e524489688bb08b644f47af952eb3a7495cac498e2af4f553cbd3866d135d495e11c98ceaf4f553c255951b313226d424989c713365e9c38f84ab313226d424989c72a9e266c976891f124e3cdc4de951b250a457c92b849b0bd6215c4b2916933a6230422a84530912667c91889ab301626fcad3913d22621a048879652aa9f26dc0ab9899136a5a944db94672a9e633a982d8c32d39553e2559899136a124c4e3928525da247c9b897592a9e44bc4cc9305202a4084bae554faf32632c9dc89bd26e226cc49389992732259441b880922625f62c65d50931956266976958d123e62648ab89b2b1336264aa7866d135d6266c4c81572a7a271c97694b72e8e247c979946730ea26bcadb99cd2dfe542424492f51379553eb7f89bd118a62640ab98cf26e254f44e392ed296e5d1c48f92f313361c7cb8c85b528a64f44c7156ffb132055cc678245048654f44e392ed296e5d1c48f92f30956576c4cc80cd01a65bfca33954f28a63a04c5995772f464e6cb9298e124e55bfe0ab92ed03a226bcce69509069a4614aa195752dfd54f60ab99cf319d6266976891f25e612acac689b7134e5ee4c4c953d21fe45c4856955330e2545c4d9958931c626f4aed89b301ae5e8c9649659318644baa9ec9b70cda26bac4cc9b7134e5654cb489aeb1c354244048803137a59649798100af2f055cbcb59b5ae8e52da868d0d1135d4f46c599725a1f21154b929652b1670dccc5958d7a1025d1c0835119ae4a660ca29565b820e5bec9df965ab35b66b488c50d1b03e673c4e3937102ae4bb48689467133e635c9e8840711ca241c4df90f908ae4a44af699b527624b7cc7089aaa7a34f448409290a7a3607c9b899cf138e055c8689467133e635cac893d1313254f41b991af27a2581c22a845724b649dcc34914b2e424ed4cf093b2a4b741dc83d553d82ae607c9b893d121a2519cc4c953d137d62661c0989921f2581cc1a9246a1a343444d5925b250a074422192ed27a2607cce789c726e2055c87c8457133a630411c89b322164c0c4de834d2e9a4e7c882950f314e44c445b94710e6e44f2c60d81f339e271c0ab899d08ae43e486889ab24b64a140e893d126e226d4c60908128a96306ba796613182518c48388e325fa60348ae50d183a2496c22184450882607c0ab80b721a25da44df92d700fa509479a996b027e61ac3df88c304fe3c1411299bb3382575cbe45769a7a2055c472934320f54346253925b935e110497695b7303e673c4e38157095646bc1c0837306fe496c22b89bf133a239486889b3047250a44da993d2b665da4838864113565a1c05b9271333e042ccdc9509137a1c84cdd50d1888212ac87c81d108861114adb981f339e4dc40ab925d136a08e4c1a89c7135e46bc1c0837306fe496c87c899d137e239492e89b521a24e7c976966320ee148428e91192c9a26acc4489bd31e6667c460994724716226c3588c33111598e4d78381137e239492d91af22f25cc4a1990272cc6) (ReplayFast.packedGroup 6 0x47b2c42c8bd310a52fa871d6a521c555be98a96952add59fe45d99492256272a871d76f13693fd60ab8ff5243a26ba7facff521c6553c976967f13665b8cbf99747296d5fce4e2815725ee4ee408589bd22961894bf998f0acff3fd40ab90e3138a4bdcaa7967f277226f4b3c860122414ee60ab89c5333e48644d75121870226fc1bd837f06e646bcb8689c725da4484b3d942d0e4618948a593b9292e556c8148837207a5a344909739135d59fe9769747296d3fd64d78ff51fe2553c0ab8381137e59fcb7e89b324ae5dbc4da56fdaa9e0e044df90e302ae59fc90c981f26e246bcb8689c7320e182c30296fd25c6407c998902325c2449442196ef256626f428b97eeadfb3fd47f8970d138e4bb44da867d2df94b8eaa78381137e23844e281572cfe486497b837f235e4b8ca1789bd262266b4290984b29ba4afa971d54f235e0e041bd89bf11c24b8c4e2967f1fea3fc4b8689c7223e55bcb3489bd22422014b6b9673262959a64e28051069a59a490999ad30474c44c115907938a18bcb3c89bd2dde667c892820d320d438eaa78381137e46bc0ab970d138e4bb497b89af2432438c4d999c1124e5914b3f981f2db65d64ca38ff11fea238480e93312ade210c41f92e3262a18bcb3c94a10af24822971c9bf0f76145c9715947870226fcb8689c7225e18b499b9695328d59164d796452b6e19b4b82564582ae26bc90c90e313665c344e39645137a014449392f720e643e48b49509020141ce87189b32e1a271c9768927269a26bc839915332c64dc4b075963ae1a271c4d9892725da5d64cb1901d107620dc89c50e382ae26bc90c92f725da553c1c089bf2e1a271c92b96e3243a26d4871993d32a618e4320810b2a8e26f4b7b95752c3640ba8f6d1ed268158ae376962aae6f5cdc4de570dae1a129caa75093a25e424a741ce8333a95c36b8699cf1d065c34ce792af135e67564db866d21595c36b8689b702ae5c34cea89b6aaab55544e25953ac1248627a4cf4b1e915c36b86961532a55c364d7970d2de24e4c4d580b72a464712b86ce832de25c344da9393135602dc4d7866d232e440485693bf2a9e0dfcb718ff722fa26cab86d70d135e57c4336918313665b8caa7570dabe24e4cb8655f1ac2a654ab86d70d1355548e3369608ae1b553c1bd91af1d065bc405b970d137e548c02889bd224257c446297072b2a5c649385523935e4716741866d336e4404085592380a2041287bc41d072a13229c9c9af27263a0c87b9952a72726bc33692ed2e1a26fc28e93932b1a43e4a48993d1f5241ec47494550ac6630c9d884ab324646bc8e29523220e44f4b92916eaa4726bc33692ed2e1a26fc28e93932b1a43e4a48993d1f52471425591af324651542b1952320f623a4c6193b122c65c9489789c4aa4726bc976866d31925c344df958d21f25244c9e8fa9231a41ec47493b12a46441c8b19725138a631493d954332fa5f6aa91d2ed2b1a43e49d8913d2e4a548c4e25725a5da19b4c64958d21f25244ced970d137e114caad966f2e4a42c4c2d5393880e26bc3369392b24726bcb8689bf0cda147483d970d137e648c240981f2de1648e97690f92b1a4ec44709125138a648c4d3847324f65a744d9570d87024692c91d2ed135e19b44e290f92b1a524499c98350a3a64f483d840732465c341bf930922ae1b044d389b3226e58f48b453938a3a41eab86d1c52e1a12aab7bc34d0219438e05b90e2a5f7432c9b58de7300147b68f689bca1c75424401880921c55c1e4049706a807271c4cc9402a4334bb4c9a92571366553c1c089bf13561474c0f921d26e2673c4e392192e8e13ac97d90732dee1cc4c3a93931ff23fd44709179204a409cb9887b13026210c2ec8567271e219c2c65219a5ee64d492b981f339e271c90c89bd243a26cca989659020254241a69096aa634bdcc9a9257303e673c4e39219137a576c9b889ab2a9e0e044df837f06e64bb4a9889992b4d54c64d592f7326a495cc0f99cf138e48644de95db2a9e0dcc1bf93712a6248741c089bf0a3a2714b309406ab4f271c4d995a72eb261b48978681280554c64d9805b2cbe187ca9897431389486690e92ed1366553c1c089bf135614741bf91af2bea1c9490d921909de62a447088e92e124c1c78193452726158c98988c5261661d489e965b1342556ac9ad54f070226fc4d5851d25ee46bc97689b533825b8cc0f921d339e271cc9a987528ce6274cda95db137a22cc4de96e7223a54240835935935614744d099352dc2042caed8107138a452c4de955b0e4a5df489e8563260d4bde840918925d9553eaa789c525ee055c4d792ed25e626f4c0f9839069a5bbcccf89ab213643e4ac684552ac650ecc1a92ed2b1a43e44d7921d2cc2575cce09983277d558e4d7921d2ac64914ce0974f2cc2660cada52f3b0724bdcaa789c5303e673c4e389af02ae487497692f3229613bc27393b909ea669c4d59509068602dc085934332a261a4a29813f00fa26fca5b85b52ea1654605b981f02ae65444df8ec3324641ea761cec3016e673c4e38157135e126c79c89b53382514c09f824301a65d44a3191550bae6252ca8d1a500fa65429a1c15720ee4d0ccd689bf30d265448d252f3a13660e497b954f138a607cce789c726e226bc0ab921d21a24bb497995412a120d0cb619343335a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43e48a051b9a3725bc47fa90d102ae61d2868d0d123725bc438995b2a1a346e4b7889c521a23fd420398e720de10e48be94670cda633c9b8871f0bc6564497691b92de227148688ff5080e639c83798cf1dca3bac9e890f9257e63c4c1a89b32672483ca9a8e8103265b8cada9232a2fb46e40ab96f0a37346e48be89b7134e19b4c64517d82ae46e6b8689c7237226cc8be95890dda634487c915ab1a35c344e391b9136645f487c98d0ab1361d47fa51b9a372495c4db89a7080e26dc741866d232e66dcac490f9277d46e6b8689c7136a46e47fa979730e94f46203970d138e4f4481c89b71d06269c33691970dda66dc4d9958921f24efeb8689c70dca26d437689b3134e19b4c6492b11fea60d49df911325de45a44de912513065d8c25594532a32089c850926f2572116c8ff5039a7a240e44d981572f2e61d47fa5797af2e58544d3866d02ae495c8d5971f21f260d4b9b89b52b525f1c8ae88e1137e0e04c389462ab533fd488995a8ae6f3fd4b8689c72a86248ca84858b2dea5cdabcbc4071fea4344c73906f03a23bacbcb89b52e16269c3368157303e5f4c8d58ee5048a43e4b2f5243a4865512b2fcff52e1a271c97698352922676ca2a95350d0a597c2da89bd1d020e04b7189bf30f223a4470998b205d5c2e7fa815730e940e67fa970d138e074481c93710dda51aa81cd3d1207243e40ab915b9fea43440e8970d28ce269cbe9915b136a495c8a05039a7a243e4c68c1571fea5c344e381d128ce6344c1a9112a7a34bb4ac690f933b65c344e389c51fea5bc486881d1257e26ccbcb8453080e639c4da83e12b6a49a4a8493d1246243e48378eeb02ae607cad9834d306a519ca9a8ee5048a178c2ed89bd0e2640e474083812dc626fc0858a39009e5c2a740ce81248e3a744e453d191d226fc1c0954eab6b4bb47fa96f1138a563487c840708fe56d447499db137e0e040ab93d1223156d64e2846d1fea5bc486881d12f2e11fc892845325da563487c970d138e26d4cd4840731ce115491895b52f8a52ac8a89285107612ac9e98373135640a481e929b227a56443fe996eab6b3fd4b78970d138e26840ab9874a57f2714b7890d11fea07440ab94672b6617ac2f187132fa61c3c97683e108aa43e422998f1306a456c99c96fb136a4afcada9665094e26fca3c88e92cde64f2ad9d6f12adb3fd4b8689c703a2055ca3389a10cda46aa7facff52e1a271c4cc89c52ada26844db95b32b2a4bb44d79219333e43e4ac699daaadb26f4ab68ff52a9e0e044df970d138e26844db95b32b2a26bcbce89b328ce6724b4a86010c1a56dc4378a57235e551c2f485d930fa3fc4bd4956f28ea23e43a5948aaadb3fd4b8689c72a9e0dec4ce95b32b2a26844db837306fe5ff41c089bf133226bcbce89b328ce26f4ce486010c1a34946068bdd262e4374c7e932b338255b4a778c712b6e394c8638e43219a334c71296291ab23784599906b21b22f3c5f28c05307a31ac8e993fb27e64bdc7f892ad2ede5524acc8c9b1d0e2ffc8f399173296319ca7191d132ee53a297bcff52e1a271caa795b32b2a26844db92f7070226bc8d789bf2f3a26cca3399c92d2a57d44d586012b6e21bcb3d99590e4666b4a19579d9fea5c344e3954f134226dcad9959528ce56dc4d798cf10de21ac1c089bf047226d4c9086410c725e744de9547285a5b8cc9a92f70216452ccdd862b28fa1c8c80990e2af3b3fd4b8689c72a9e26844db8999138a56ccaca98cf047226bcb71993525ee0d34bce55b3935e56ccce08ff52a9e0decb8689c7134226dc4cc8a57070226fc8d7986302ae5b8cc9a93b924e226f4a849754b0c74bb4ba394b6ab673fd4b8689c72a9e0dec4cc89c514ae0e044df91af2b665424baa834d13795d8673b8ef32ec156ce4d78ff52e1a271c4d089b7133227140ab921d25ee4864ad9911fa626447cc3155b39fea5c344e38999135e49a4ad98ff52a9e0e044df970d138e26844db815724ae26cc4cc89c5303e4dc490e9219320e5a5497b837f235e3c5c080942f257e61844de99ad310956ce7fa970d138e26644e292ed2b1a56ca7facff52de23fd44db90ad0cda26ba856d97717ba3fd44db919716ce42b44da956d29de6014c868c9b23da62646f097a32e1a271cb148cd1218e394c86d912117ea4b746018c6923be4fcc95191231a4e26bc6068e8332d245f4cdb91dd2a9e4ac4aca89b318e664f45998c6507020dcc1bf96e32d32474c83591d11ab2479cc9991e532965044c6c94e321c24f240988113257e461477e81091c82452ca759659219a18bc71288bb1f4651429e4d54f06e64bb44d789b5335a5334c47933903da4f24ce397f2a54726f4891cff5136e47b44628803224617b42ed98992f464bb4b8689c7135e3a0c95186252a9e1bc4c9e84e7235e44acab55121a3da5e8c9769121137a26bc95193d5327944867fa91ed2f464482891d1232a9d5486ac29520a24342b44da92ed135e65a4cdb954f2b2a64f41b9863d27aa463448d88bb335a60d4b2c81132fe74614080556997ba26cc6399568a3db26fc1c0954eb04f06745e250ad936e5c344e386e521595e8e7fa97a332d226bac4cc37b31315e8eaa78ff5136e17acaca970d138e5bc445897a30e121bb431289b32296609abd1ce83135d609e1c083732dc626fcc13810b2f46) (ReplayFast.packedGroup 6 0x556498f8ed323e242a44df90771d3a4bbca308fdd136a5b7424994c90246047c991504d8cda115c4d897471bc2394c4d38e43290226844d492bf22b64244599917d2b6a2f74c6a968f262e60145e78be52099415e78c90f92921413622b8c5717ba4c5c86e8c05321231a433692cf138e436c22998f124ba11544da8c9b26766494b6e8493307a477c8358c6530764ff49b6993723ce318482693ff23ca415c90591e323fa31c2905c9c726b611f490551e39e865abcaab91e3282a504482a97e31a3e4fd4a0994091a3664ac60691e8a3fb1ab4233967923f963564e38457136226cc23398d52dde3cf44de967908a654bcc7857c59db247c2adec8c52b794466adb961521fd60ce4e384933065543681c89ab017e05fca86524783a251aa828c9b525224142cc5c9b70cda43fac3cd5c929993ef67de922cb1474a343619462ae1b091cc674e93a07226aacdbd9b71d25663ecdb998f2e194836906970cb27f66dcc9f5325b36e4c92ba8d7512e195cceb8699b72e654296cdb90a4a5db4bb4c5154f9b36e53e28f5d1eb2e1964cecdb9932a65f4cbcb865925b24a5c32911d2232e19664ecc9970ca4774bb491d597fa5da65fa965d9b72595567e976959e9d2366dc748565fa5da628ab87d2ed2e1d66aecd5970ca13b66dc84e597bb36e65ea9aed2ed26b93cfe9768f3eab935724b8655cfa5da573abf0d7e12e1961cec39970caf035e04b8651cba5da472a74dce9b2e196446cdb9910a0c34bb483054fba5da53ea8c0d1812e195de69769778ac235844b865915b36e6452b18d2ed2c615536976954c9da33b44b865355b36e4d54b865493b36e524ac3dd87b2e1965cecb9970cb1a7634cb8650b7a5da42da831d9b720c5465e8cb970ca1df66dc877583bb36e60ea86ad9b721a96016cdb9804b27766dcc9d521ba4365c32752cea52e195436a86970cb1634bb4c584fdda5da3f727cdd2ed1f3557ceaf9970cb17b62f4b865321a6425c32a26d2ed2899611e9769846b11b66dcc4654b3a9665c32c50d8a12e195d9e9769766af975f2cb8657b7af6e5c32ae0d5c12e196026c04970cad574bb4b555777a5da5dda819d0332e195daebb5970caeaf4bb4bab545fa5da517ab9dd73b2e195a3eb47970cad475a8cb86561da5da5872b63d2ed2d8d5b2697696c8ac7358e4b8656d5adaa5c32b62d2ed2d89570eae1970cabc74bb4af155adab5a5c32ae5d5cb2e195806b00970cab474bb4ad155e9abd25c32ae8d2ed2ba1502ecdb940aa3d366dc8f45405b36e50129b2d9b726c9437ecdb90dea19366dc86453e5b36e4f928ead9b723a9478ecdb91e29f974bb47e55421a8425c329c2d3852e194e8e97693a2a4ab4954b8653aba7565c329ddd3bb2e194dd69ba970cafa740ccb8652a7a54e5c32925d2ed2495607e906970ca59f4b3cb865237a46e5c32900d2012e194886910970ca4534bb4914522da45a5c32913d2272e19478697691e0a3b34764b8651c1a3825c32b85d1972e19471e97691c6a3874bb48e151b3a3665c328ded2ed237961c6289970cab531434b8654a7a5da529ab9bc5912e1945868b0970ca91b4bb4a46571f8bc25c328d5c8292e1947fe290970ca24f449cb865453905a5c32bb1c8272e194bbe417970ca227146cb8650398a325c32bcbc5b92e194efe2aa970ca2b71584b8658d18bae5c32ac4ca3d2e1963262ef970cab6b178cb864e818b665c32a9aca3b2e194afe2a6970ca7a31514b864eeb8aba5c32772c54b2e1956462a8970ca2fb156cb864f71a5da3dc2c73c5972e1956ce2c7970ca1a316b4b8656f18b3e5c328a0c5992e1958be2d7970ca523166cb8652198b265c32946d2ed251951869769460b0874bb4a2f545da5da51728b3d1672e195eaeca797aaaf9b5c34aca97cca76f4bb4b624e839d065c32c08d183136d60a6b8689af11ca148483d53a1a5da4e84b8656fb87c2482a88bd70d20ee148488b555fb22e43a460797e726d146860b096150dbe1bb44da9901138d46268c489b12342202422b89c4a3435c348d0955f21f226bc768866d259d557e8c484571361499e93389b4a3135d1c8c4553faa7e5c328d0d70d2b6e58548d04f919f323e44aaf556dae1a0d2ccd55721938a269c93956e3a35e4a142554ff5a96e6184a6c59c1936650a47ac599582c2633ab2cc9b3262654244048803137a0f941e8965907b618b4082957f205a42048d881dd26724172a11d42313794e4697694a713624e44a2a8f9912a62474ad059d792d652c2b05c161319d5c664e288c12e314ea649193a92c1558d6976970d21024e9cb1a948caa9f178cb8651b9ae1a44f491b887b105e209c4df924d284960d6b868fc71f924762741c99d246d440698c89c6b36f4bb45b2570d935a4bb64d792ed136e19b4b8689c7134266dc8808e830dda26cc87c98352372553a976d2ed33ae5d1ca5b59d7b3ae42040ab99953382553c8dcd1b91fea46bc1c096e32e42042accacff503a266544e283e12372055ca33866d33ae55b42f190812df660a4c085995b32a12249db59959fea07440ab9467134e43e4cca89bd276e5424c2153b79fea055c9db9218b3af52dc9765995b32a4bb4ba38ff503a2055ca3385eb333166567fa92ed02ae66544e299d7252166567fa81d102ae519cb8689c7134266549b8954f1fea055cb8683732c5e)) (q (ReplayFast.packedGroup 6 0x504c9b7936926ca66f4acc5211b0764842994c46307ae4ca2c33d8672266315c86d89af0cda4b44b6a89ab181a56d493689a7135226847218e53138e57341f09999009e0d2c99490812e8e55b48ad979308aa114cb5d92b5277604145998cd1297260244d98c713176054c0af83a707565e0ca77933b233e5e144da8c9b300a41ac903840d083e555c85f99af21aa4294afd992d27d24fcc601983d17fe4f946348c65322e4dbc8e991d118c2504c8f391e5282e4facca598d928225f8c68f90e127ea59c4cb3971920ee47fc85489bf1ab639d4cb25719935e19b483d5867a4da56d44d79999317e5e5c99f5873b0e626bc33696d5135650944df91ff20f561ce4d7866d138a269c8cb96d5135626f41f2907b30e647fc4df98672e3241b2c69c457138a200c4629720a26726bc99f91ff137e19b483b8457138a43e4b6a89ab2266634c1be89a708ba4e12c69d8d308ae271487c9359137a466e4d398e2a267634c8ff907708ae271487c89b52266466c9ac98e3137944ce8ff89bf08ae2714336836f06fa56d44d398e30e3e44648c489bd22660144a8480bf2c560412968c9b108ae27144d392d0ae3b115c4d389c4a5a326c44d7866d25a226d487c845d08be41ec9c2d189135e19b49c289ab08ae638c4de80512b6a5cbc4e389c52e3a26cc79692b1223202fc8ff9117137e05f489994c12a1257a43608105323a50a493e988326b54b464d889af0cda4e144d592d1135e19b49c289ab08ae2714a60817d030a43e40fa8f2d25621b148d0845f24ce26cc81690492ace50a424d9941117649ec89298b8a9bf462475e94dea5a326c405f866d1362468496890aea39f123c25550f1a1e2473ca0d55e3a072578a796c66d2b6a1c7a8d0c457138a43e48d095b52e161c7c99692b10dbe546c4d798cf1e5a26fc9ae92ef23fe5fe4ada911908ae271422e9195310e56e28cac9c524e63f5c93d87fb224a57247604f2d88ae271487c8f2d137a200c46292729e5b43e422b98e31e5a26ac22b95b50e3e446487c919522665424a8a991da626508a899c9c524e61014a9f51959e5a26ac0288457138a56d499689c70e3e1b7c88c90f902fe11748ca950924e64c4c0d788c1226664728cac45d2312117c79689ab04e2014422b89c52b6a4cb438f90f9232a3d4c93d931328453d4ea8d86df2562115c4e291252e923d4c9ab4f2d88ae2714ada932d0e3e546c36f92b121f24624796927324f6542440191252e921ac49ab89bd0c5a117c02d845d1ea60f948c34f53a5623d4c78d93a73226532cc63966ca74f4e9cb1598ac9e5b115c4e291a12b6a4cb44e3871f0dbe26d488c93131e5a26f4cce91af1f613cb622b89c52b6a446475bd313270a2304175977aa343115c4e295b52e16468438f526dab6a5b664d7866d259e5b62cecc455285158ae95894291366546cb1599d8b0b70d34c9156d9a31226bc22b89b1331619b438f96d926260f841ef83d90c4a26f427789ab30b626ccc78847d090a121c99c926d1fea3adc9458161136a48bc7964eb7a5625e0c3728eb69e5b42dc4df585badb24c4c4d7866d07c218b438f86a131e15b6622b89b1231226bc88c866d0e3e4ac4cc596d913665c74a8d86ed136a271c83e9199332a114c87c8455296e63c48d795c12102498c350985b13563cb47b9993d137e5094c4f96792a125f24027846533b20412b6cd0f9135e19b422b89b122325b644df993d3142111ca8299750e3e4ac4cc5945529224ec48be915b26721a9c94c86c11356665422991b92e795b664d7845722326284223950532ea662c336871f2ee65ae44de97c92db221e4a2990f928aa52449d897972b5a458ca3189c7249e1b049c558a1b2ea115c4d7866d0e3e62844df968905d626f4be491eb21f24ec28f5c2eb137a0bbc21d95052b5a47acace568988ae26c44d798a1137e65d4336871f256243e422a94b731e245f499c86a713565a24a61922f2a2e4e94bb8597588ae26bc88c866d0e3e4ac4cc5978308ce26d44e3999532ea62844df922f1d36114447b8467138e1bb4bc189b52562115c4d890f908a61154a5b91ef276250a48ad913d23624a0cac74e9baa0a0bac4de8e9b21f24ec4ae79763290965d64d784571362662c336871f2562665423389c72232111ca8290f9296e4ec48ad91b922fa26aaaacd34b0209544eada93a2a75f271c1c593aea637271c233931ab17f115c4d895b522fa26ac4d3904d0352114c60681a5317a19b4b0a94b9317e37844d093331ca6390c86689a9257e456c84890812a2626fca12955920ee61c4ad490d1222e65d45a68d2531e2115c62b8bc529de601484a98fd18d22f3c66889c713625d1c599915b22fa436c99c90a71e32639464d90bf23a64cbc37486eb26764fcc8f3935320d6652ca7090a51a3a3014c1e8d3718ca50648e891e531b261348709411282e3184c8b8bff21925ef4b5790c4aab3115c4d8866d2b6a5854a5c98bf1342271c8ad946128c61b0c4da84932df65c54bdd90c4aa27413422b89b10cda56d4b0a94b9317e26844e3915b23fe64f4a30933f0d8623a44da966f09265bee4da98f108aa4ce4b1c94c8a09b19b422b89b1259e26844e389a922fa26ac826962d07c262f4899844d088e63e420e81af08a6115c4d8917d135626a44d089c72c5a63e4c5e915b210256d4b7d92b92a26) (q (ReplayFast.packedGroup 6 0x41b4a11890d3345550e4d7961f230652e44d39615136243e4ab692d1080e19b48ff88e511d22384826902f2a865424ada98b125de200ccd59513229226f2826d4911f5264f2a5cc9af230619b48cb51efa3de26c2bdfc8e911c25efaab6c9a724d9460eb0f89c524da0f848c189b32ada0d2c95a89a1138d55b68c189b3135e587c4d889c52ada49b487c866d2b6a2684ccc94b9138e41349588467034a5fb28c1c9af2c3e26c44e2956d24da19b48c1951b147e52e2ab6d26d2c2a1c4cccc956d2099460e4e2926d134233444d790f90cda460cc08909f1936271cb0f89c507c226bc1a592b518e2315c606932908a626d4aab93e918d2474c8f3994b21b642fc9f9979308aa6024a779805335e300c8ee8c6523a24794c6c8d1f27ea5f8c7298e4325a249b448795cd21f257044d8974722b62ccc99d906b21aa42945ff991718c2505ca0890e12ce226bcb0f89b106964eec0af8153136a271c336954f2dba5d1c59989ab009e4204082915b08a6555c64d845530124b44203926d121e0f84c978c57181a0e9c432947b081a107cafd992d27ca4dbca0993eb32ce5becc9e89bf1ab65acc9f656fb936a114c3298f732df651828c1ce531c864b444e2926d121e57344e38cd1135e587c87c95c11356013c4d88c570cda30346f095b523066664a5c8c9b21025d1c95f915b209a62fc95886e90dd62ccc84881a92b7e4c5c42e92ef2ec6214cb179797292226fcb2791d9169a630ca3193390d4a1a84351845523e25094821942d28fe18c47b6873909ea272c3238f7917ea53249ec8eb1322240a423f9912a3df45f4a2a572fa0ee40e48ff89ab137e0bbc92f532da8c64836363928cac3f43e44d7866d2c3e269cada920d265a5cbc4da8f2d25624464968840723de4bbca299763137e49b4917919b25ce26f4175939b24f64494b6f93b0a3df56d44d791ef1362588487c91ef1362115c8cd89bd135e587c4d38f2d241a4b4c958866d2b6a4cb48cb960b2e5e44649688407215e424c7a589bf05d64e6c93d862d224a6334bbf98b911c654628f7d61f134e26bc79692b10cda56d4906932d232e43e4b05972f136a4464968840723de4edc84989ab137e54fc9c8919b1da226f4a8482eb323a508c93d8f47224a633485098b911c645dca8cd519261e4c9a9c8c457284a4e448ad95cea12743e4ada961f134e44649688407135e19b49369092a41b43e44d7866d2c3e465c9068457138e269c79692b12b6a4464968840723363b444de87f129be26ac81c977728c626d4c808ebd212626fc75b862d24f65454808912513664e540ed904724ce62e2a6fd20d08ae466c4de95b52c3e269c88c89af0cda4b4420380bf00a2537c8c49093137d46264d7866d2c3e483422b95b5134e446496884071da202fca84919b23123cb495891a1136626f44e3991d284649f41e883db2efe3cf48165189935e19b4b0f920d08ae269c8c495b522323cb4968840721f2466c76895090fe23f2c4d59523017e537c84989bf2a7e64747d986252a2a49ec7b59011217a24fca7e94ff0e0e3e047b34fcba07245f47e5973a9f0326bc7c09871336647848d998a2a12726bc8ff98c52b724d72906d20d21f25242906c9af1362587c4e389a71e5a4ac49689339241a26fc88f89ab2a7e1a844d99093208e40047fd98e524fa3cf4abf5093935e19b4b0f89a71e5a26c490689bf223e26aca9f86a113663e94a919339256243e484f908131ca424cb2098c320ee3d22c72c9b3134e6394855919b3062647493e511fa1f2607a906c9af134e56d433691ff316264f4a03868f24da3ea48fa98c4aa7f587c4d395b522324b4420389af0cda18b4b3c991d2a1254fab0fc9c52c3e48344e28457135e26c4ada8e4317ba4b443369747257e45f48ad89ab223e334491190ff324e52e49588e5331aa520498b968f23061ba43759057300a2f3c5f28f7d284a59e435098f09efb326c4da9317212226bc62b89c517ba101c4df91ff25de2384c9e940728c24e34b3d914b262626f4693834d1efa37849d78d0d201243e4bdf53af981a4374c7e8c6923a6479cca58c0523ba31948e891e531b2436c85f93f31a3e4fd44d78d191a6664a48709411282e3184c8b8bff08a6601a7bec9bd1efa26fc97791ff136a271c43893af05ee48f4227827704f209d420a91bb1ee65224953903f0c963fac32695030b49447e4e2845713625d1c84089af0cda585488f89bf23fe501c8a5926d0e1a413486b834b0201447e4e2961508ae26c48be89ab210226bc96884070cda49b4487870d209a435c1a5911f286d48364d789c508ae26c4ada92d10cda40047fd920d2842427ca48862d135649b44d0908b31aa0d2c35090d71fe94b4687c92d0a4ab47fc4df911b080a4952968c9af25a2619c99f91ff137e19b4b6a89ab2db226f4138913329224ce484f8e81298241dca1289c5134e446438f92b1268e499c20282eb24a63b448b2939b06de5424a8a962b2cb2508ab6cc9af30ce4cfc899909f1d02524433696792db2466c936908b9342269c336904d31aa5854845519ba3362712b6cd6d9138a269cc7156d9935e619c99f9133213e3a048ff89bf0cda101488d96d9134e2684c6a89c722ae46644da587388aa50a2c33d867138a61cc4d398e2ad77437c60689af26da645c63094172822438468d992b27d6) (ReplayFast.packedGroup 6 0x18bca1889ab09d6040406280b12102040c81c9371117622c4ab29495136a238411c93ad225e41e44d98f9529423eb42b880db28de54e48145431935e3bc49b888c5137a22c4c8e9431137e15e4ab289b504724eb4a5052f1a29618baa4ad5b711625774ab289b5275a4dc44d78ef104725254a508f951366096c8ff81d1118a26f445d92ef25e2040ca1894350ada15c406d856f135640a4822922f297e18bc8158fa9329213a4397972b205d4bc62bc862eaacb26bc8ff8f7aacff26bc87c95b72cfe2384897904d135e56dc8b9567f935e47fcadb907aabbb587c4db591d918a6472aafd1e527f2326ca0b955f18c15dbeb0f89b6aaf349d4a484ffda95218bab01d60313554a3e5e38bc5337e4a3aa5cd1ff25de5182921ce1d1c3625d447d9242a2e74b3c8b994b925de52a47fe961f117622c47b095790c5e630cbb79463231a507c4da994927aa40fc83c9465244251ac79f96c928c2074ca8287bb0f620544aee95c32cfe5f64ab255dda626230422789b520623da422e97032bba271c09192f12f6955967cf9564a97352a47fe961f1ec245ccabc862f1176630ca0f88b12ede26d483c9994aaf3230446289bd26260744abc81d1297258ceaca9466a2e73ff446088c5137a52a44df91730c5e0744b1951739ffa22ec4588f612c3e45cc75e98c3235a507ca32990fa0f226d28b9d14b22e623144de88c1137e0bac7fe88bb11623d84b0f931308be41ecc6191ad28c647d4a0f844f321e26d4ca493d5207e23c44779079245e5404834922125764a142499533138e52b4a849185207a48dc7c393f11f0620fc47f92df25ca66c2a56c9bd247a52b41379510a57726f495d9327230a40a40fb919ca0f34dc49d6823920f14676a568f23020953569b893992be545ce7b08ffd295223144de88c1137e0bac98998c3089e41b4897862f207e45cca6a89ab04e211748c88f152e065ca44e392d7235e0de41be836f2052611c81e93bf23395c9e02b80550c5d3d8681c89ab23fe26fc83b88c5137a02fcb88818504e223041759313259e113ca578f612e4d3ff6b0f89b6a9533bc430c861d0c3e52a445e8ffd138a115c4d8909f22fa26aca1289bf23fe501aa54cef1138a405477889c52952402c721861f0c321874599961f136e2f7422b8453136263c4c0e904b2d4226cc12384672a5d5a86b0f8cd32b3230349f4997718d2115c4d890f9213e63c487891d308a65a849ca90d1169a64549fb994b26564fec9f994ef300a2f3c5f28bff322e3184a0b93f931b2347c9fa97e323fe356c7d2933922b611544db925d26761aac35489b5193641ac8eb8493282260ecafb994121c24da46f09297203259c49b78e531a82670ca005015a1f2115ca1054a9938e402cacc8ef11c86271430f8bdd0c3218749898c0d2c3e4fa44db8cd3265652a481c91ff135626fc6ad90f908ae48d4cbb98f108a61154a1093b113624204868915b18d243c4c0e96a12d6a2ccc5a6909123a66454a7793fb27ee60149f9994b179e2f945ff991718c2505c9fc98d91a3e4fd480a94c12a56403c813902519363504a0890e11ca6405cbe78de10696665489e926926e25e8280bce43218e43344e28e87284a230c7125015a1e23e94a1090c7080e4a5c80a9017203238947298d41219a3a1c88d89b30d421aac97e511b966647fc6ad89bf207226acb4c906b307653c487097cf1bc20d2c0b0911b05de4f349d29652a953186430e861f280d4bf64e392fd14ae52a2b50d3172d413bc646289bd0c32187430f8ef124aa501a778c8c1118a26f445d900b0c324c4c967939520ee40e48ff89ab137e0bac138844f295e3d84778845d017e5c9e46289bd207226ac8ff89bf04e2014488b972723253bc698988c10c325c2c96788c5137a22ec805939523fe26fc175844f20ee40e44d58271295e3bc422381d3039a4d641be836f2c3e334c6068e531bc2566430f89b118ae50947209119129a2664a48942128aa4ec4ae690f11666456cb5f90912ffa26ccb9991571935446698988c10c325c2c96788c5137a22ec805939523fe26fc175844f20ee40e44d58271295e3bc422381d3039a4d648d791190c0a182c95890811d020144a119193289254247448e7710ee21f44e48fb7206e489a958d4b71361446645d861920165c2c9ca92cf136241dc81c91ff137e230446289bd13564d641be82eb04e252bc9898447039a074c2278ef113665afc87c9454ad7f23144de89ab04e24204ba3805121a6464ca24810b02a23a24b5f5999ab2a495aaaec1cd049651b29e8d3d1277e5572915d22b136d465e24991069e5b34341468d0aa7df43cc9b193eeb1a726ac060827b28914b468408100ad630354b58571d9ba637441c99629138d421e84389c6a477529c8d7923a9e9b139c3134ed59daa3d32b50d6a1136543c663986ad18e1557e9b6955ea58b013c9625211a8264bfc90853efa7de43c2c4bc9b30932126cc4b561fa1f2587a8c1d16320b1587e4d7961f23065c7422b89c525a2101c33698d3137a0f94ada8f2d232e666488c92b1332a52e4486891111ca3f5c4df99a32a1a26acbb397632c0152e68368447137e54149ae58d3b1a6460e4d7961f230652e44d389b12ada43e496891ef1356550c4df99a32dea585420395b533324afc40192492e424c4cc1f97732b2d668e20389bd07ca)))) (q (q (ReplayFast.packedGroup 6 0x26d411c91ff28d656dcbee9265327a23a47bd579191d24a447e08f7bb1e2115422993392cde61eabeec4571361506e9488fc51f924584c40959513564edc22b89b0ab6b3bc43175535936a08e4b055881936a08e4c67576ba3fe30347e28fc922c23f04848976b1bc262044d88c5728c25234aca95352b6a2ccc4db8cd32d4a519cc4993df30ea26d4c4e89c717ba66f44b58ea526a95d965ee9932a58b2f945f38bdd2b0660eac40d61f23fe3f047e28fc931026614aca96a7201b3f047e489c7227a25acb0f89b72c666274c49900d13323f62c40d61f23fe3f147e49161136a6204aca9460b26326d411c89c730b2124c76499311ee562064db823928c95daeb0f976aa9cb18942c091589fa747fc7e28fc922c23f047e99984aed75dac8ff8fc51f924584a4689b713620584b5289b51f8a3f247e099852a6a41148ff91612c6a5394c4089bd2bb6117ca1458818e4a26dc0b096a5136a3f147e48fc1330a47fc8b0887510e6216ca448fe92d4e45b4c49900d313953966ac952519a626dc4d881612d4a326462c8c0d136a5f9c9f48c691e1a53bcc029699166641ac86a90651806477463293fd23ce652c96591e531b25f8c6a8994f21b6477c9f993f529ca4114c408fc123fe3f147e491612c6a42444d592c52eca2f744de8d253266504487096711a9a56ec865941b1bd24dacc8d8d4932ce34bc9f58d15264a5f74bff905f1ef645fc010945b020e0804857576ba3fe3f147e49161208a5184a46959521025d1c8be89ab258a5f1c080914b00a226f469297b7136e334cac69257136a3564a928c0d1e1a53bcc029595208a26ac9628bdd321a63f4599969920d643545f28c0523ba31ac62b8c6527fa5f9c96593f7329664cc9fc98d92fc63544ca7932b27f64fcc9fa941923fe48147e48fc121223264bb590e12ce23534add971f31a2432ca0d8de926d6646c6a499671a5e4fac68a93251a1a342cbee93d920be1cf43a28f7b2f2219ac4749353099640babdbc66d27a93f4ea9a948c9fb3115c4e258cbaffe4d92b69c7bf1d0563ae87c98eaaddb26f420296ec9fb7587ca354fe5a2b63f947ed96d323654e1e36694a6a7ab18bca548624a73352a4317528d97ca30127f1cfe325195896b12913ea7df4f8c9f7576bad4653bcc029699166641ac86a8c992fce315ca08993317ba560c962983b13562f9cbb58c732b0d5f1ebe3958d06964e64b0f89c527aa4e1c4d9891f31964f7c4e34ea18d8e52329c3c91f22ad4f560b093d4af8f5f1c9ea950906964e644da9387138e43e48ac538dab6e07449c65387938a54242499199047e43e4c6583a3270e51a2be3d58d27aa54241a593992c3e2714203978124ca43e4c6594692922271cbe38ea128d55f1e33e89b3048e582aae2c8e52b894f56b0f89b6a7330d2c4e288c5068e26f2c4dd0812e8e0402a6cd45528425362754d5b70cda098a75aceb51d5247c2a71d9d90696058493853f5a7ea538cc4d8d1ca37b091cb055993a6ea4a3285cd861229652a4317570fabd25c3cbfc967d13554f9e84080bf23ab3a4c946572fa07226ac4df82ef074a4e94b979428a10b64548f298d92ce25c74b4f90852ffe4754a0593e6a9ef53dc23d90b8b037606c10e564fac9e5a644d956e5ab6e41eabf5d7eb2dc9624617593d6b30b47fcbbc577b918222ec9898edf26e208fc9cd8449138e52ac2009230b2d34c4ccb488c12c3e251c45d88b122e656dc9eb921d28d65decbc0937130ee5fe4b6489b52fb208fccc256c5b2d2230497888c5137a22ec458931313625b14c4889ab2a0a0144cc9950912a21fc43fd88552ba26474a4893b1137e4ce48ff94b9237a5de47f68feb136a4e64c1194cd2ef64f54c905993a5e226c4cc989c710fa6244a8296c5135665a446289bd11765f1c4a08fd9213e4ec49d0915b2366458c83b91ff2f023f4c8228fe5232e494c4df97b706fa647419b94c2b32721f44d8883b3326515499a94a7123a3e64ad057c7a5e221f4cb489b12d8a26ac45d88b1118a43e44d8909f276245a48ad9163284a465c4df89b523fe4814be35197938e08fc8cb52f191824bbc4df840532d24c4c46289bd05d64f5c83691af1de24bc488f862f1356494c83b941f21f25242978c8c125de26fc2029313118a26f417593d722e55f0ec4891731361624643b95092d8a4d744d5991d137d5c5eb8b98909f2b4dc411f82391f2a5f0aa18d7d31dbe4882b85d70b11824c4c22788c5137a0bac4df950524424d72b09c9af117622c49008f612c266162bb7c49331d246ea76fc8c5137a56dc76f976f03a6074412d94312a120d3419b834125e2643c11f93ad138e266487c9168b21f26d4900c9af117622c47b091aca5e323144de89af1de24bc446088bb11624c4c4d8862f240226acc87907723fe26fc1758271232244144da952b080e4d6422794af1de63ca4814928926f25124aed800d0026160c4e4920f266944169b88239047e4eb44d98f95220a271c9a69403205d643e45d88b1235a630ca0f990ea86356dcbb781d1135e3bc49789371116250c44d8862f240226acc8e89bf2aca47fc4da918d04724eb48825201935e480481c941ea86322ec46288b1262656dc0e8825b135e3bc43179431135640e42758103020202c40629495137e461c7919029245e46b44da549584b656dc4d78ef103a2) (q (ReplayFast.packedGroup 6 0x46f47209333219a587c4db824730fe356c4df8fc91f8242446f0960d2bbd66168dd89b108be26bcb0f89b73126091c4e2998512225a4c4de88032c163f7ab49d039135641dcc3f8fc11f924d6492a91af094e21ecb49916330a166168dd89af207226ac83b89c530fe26fc7129985130e26248b48803137a0bac138844f295e0f4481691670566521acc2d1bb135e40e4b0f89b718e6091c7208cd3181a3164c3f8f0d29de60147e48fc1212241149999059219a57fc81497ff25fe4354962958721c266144de8d271e8a49546f05985938a23144019272a01b40e4c14587f935e61fcb0f89b6b0ff3f147e48fc130fe26c48069999330a076c97691ff08be11748b0987b2dca6484474966ea2c347fc7e28fc922c24034ccc9460a01b61fc4d8961f23fe3f147e48fc1136a6614aca96a720194bb67e08fc51f925dacbe992ecb0ff3f147e48fc12c3e61fcc6289b5330a5654a3358c5b0fe587c11c946ab0ff61fc8ff95b703a26312c3fd1ff1f823f147e4987f330a52e44da976b2f2256dc83d587fa3fe61fcadb907b30fe56dcc649595251647fc7e28fc922c2411447488e103a2648492b9397136a452cc14915d3136420445883432cad61fe945987f1f8a3f248b08fc1316e5dacbe689c7136a4dc489e8999252225acbad95f3290e25244a588e930de1e0c440528ba3fe3f147e49161208a3f049459555316e5dac4e389b5227a6614c1495952ab664f2aaad28b30fe41147e28fc92aaa597ca5c90b721025d1ca0d89bd30e6616aaaad1ff251649944728fc11f92390caaa8e532b9a44f47e29161208a5654c649257136a556c889981713554a2e8ff928b11ca26744e398b72b6e41ea945ce531c8647fcaaa90451f8a3f24ae6928b2b6e074493288e911c2648492192212cbe52e48409747283652244de987330b552267f58fc11f9261fc89e95551f8a458482297510f6e5424a44903528824266cec985aa06b3fac3ae8749206a18acc4790990c22403ca4595c2a8836764082914b0c565104809988ea9135424989875b285a4ad4a44903f08a6561480b5243ab9a38941238239218e26d4866896b24863a1a945ce432aaa573471291ff1f8a3f248b090451f8262dc86390cd1d0e38744b8976b136a490c7e999853052444caca886f10d642044d5928b285e042c4de914b117a60b2bb5d61f047251aac5bd61f1f823f147e4824726325f34976d985136961feb0f89b71f8a3f248b089af23fe61fcc1489b525da565492b5829a5225232c3fd61f136e61fc4da82392c1561fe8408e532aaa587c4db89af23fe3f047e28fc925226614aca916d27be624cadb89c7218e25acc3f89b12bca42bcb728f4b305223a422b96b51c4a62dac3fc9af2c3e3f147e48fc1330a56547e9916d2b6e4114840987f229647fcc5e9406aaab5554bb582392c3e26dabb5d76b2c3e26dabb5c9b525225554bb58fc51f92458412389c712d654d43c48837290d54d6a9a89b4b0cb0144c32971aaa6b587c7e28fc91f8254d4bbc959528ce56dc83d5535a3fe26baaaad5552c3e26daaaad60b2aaa54d4b0f946b03a256349108fc51f925fc4c40908125da26babf8d2212aaa54d47e28fc922c226ac9db89aeb103315c9108fc51f92620497689aeb1036204aaa89c5208a6764c2d89bd2fe226d4b0f96a502ba0544910946b2a6a3c34a77980516665a6483590d5258a26bc3db961f19a6326c78694ef300a2ccc83590d520ca3014c84932b307a31ac8ef93f318ca4ff48f3994b27ea56dc6f08fc51f9245848ff94b927425cdc43f9509020a452cab891ff22fa2f74adb8f0d20d63f247e09091324241ecc6188e92cf65a14639983b039a4744aaf98d92fc65aec9ec992d1f5640eca168faf0c555fc67e28fc91f824884cc289aeaa6b271422b89b0aaab587cbb58fc51f9245847e095552a6a26c4cca946b2fe22664c298a532b6e26bc4e39985136a124c0ed845d24c25bc4a2e9081215e64c4bb794bf30a21e3cb2e5535aaaa587c7e28fc922c22664c2989af138e54d44da94d726325fe4b1d95b724ca6314bc8d791324154d64d78fc51f923f049109984aaab582cbb59555138e4884a9a5853a3fe26baa9ac9af2c3e3f047e28fc923fe66144da935d26321e3c9325555aed6582c7e08fc9227a587c7e2916128d6488443d87910f1e4992c40d881136226bc7e989b503b6587c7e08fc51f925a94aca95552b92498424989c72a6a614cbee89c4aa6b587c4db89af1fa654d2aaad61f135e3f4c4da96a52b2a47fc7e28fc922c251827e9d2911fa56206c4092911fa626bac40d7471f8a3f24b0f89af25da5654c4089b6aed75dac4d7593da516635a889cfc51f924584948911322fa5232bb5d76b2c3e26daa92d61f2dca4e72bb5d76b252226d411c8c9b1f823f14ae48c0d1ab2549478694ef300a4114b0f8cd3310264f44e29555136231640ed939d24c23d940e8849317ba271cc86899921f2117c22e9581251e2f3c5f28c05307a3194b3f90db1e1a53bcc02990d31fa31a48ef93f327fa479cca593f5179e2f944e289991f923f048488e99166605848358de130764db4c8b8c6127fe4794c6c97cf21c25044a0b964318e55556c9e976b2522587c4da823923fe51acadb81d1318b2714a0390f92b1a5244826941f231a63145299554b27b5dac9488fc12c3e) (ReplayFast.packedGroup 6 0x5b3c22f94292b4a5424a35887b2b6e39e40ed89af0886242c77194232fee559c4d5928320724c9ca5f845d1ee55666acc90472aad3b8e4e2899921f23b8a7fec8093192569273cd7631cf1496692c84eb1ff939e64d8961f136e579c4da8239138a43e4a3581d12b6e5194aca904508be117420389af30fe3f047e48e791fce56440b094292b4a44f44cc950910f60414a82914b32d21892ac8c9c5137e5644a7292c113564c4c46094a9137a5b34b9382710c5e0bac8c88581089e5ca4beb95a49fcf26c4b0f89b72bce26d411c89c521f2076c73c90af28ca565422e845f080e61fc4df90451f823f14a538fed2b923f9cc3d92611eca3b24249902d24aa26f417583d1138a50a4ab3899925ca3b8ccae5255ab2a200c0b095a49cf326c4b0f89b72bce26d411c94652b2a58844d758efb1de271aaf3c9b12c3e26dcaf389c712d626bc94889c5208a3f047e490f908be39e4bb1913d1332521c92a91272b2a6324c68971f243a50a4c5a888122d23ed489289272c6a4704aed914b137a231492b989329625794ba995eb246558d68228fc1017e58d2c5ad5952ec641147e098b52cfa58d67499634a24f26647e08fc9227a5d8c94890451f8a449caa6924b2d9e54244049081135626f40289740a4ab579c4e389c51cf226647e08fc9227a5d8c4d8929130fe26fc7e292552b2a55348f0924b2d9e420483b89ab137a05fcb885255ac3e61d273cc9af2bce271c4b592912c3e26dc73c959524ae624ca5886410c72271489790f9138e21b48ac4e799f923f047e2954d1cf2495498e89aa9cf326c4b0f89b72bce271c4b592912bca4dc4cca5255a10261fc4df8379136211744d790af02fa4954adb867105de101473c52559362587c4db9081215e05fcc3f89bf06f2117c87c95e7138e26bc4e2904524aa41ecc619463080e18e489794e5258e582c0b09429008a009c010802504860914b1f929524a2534c7469794a4ab26c4b0f89b7210242bc0bf89af138a411492a92c71ec2452c3125255938a4b0492a89bcb1df1bd4c7755e7ac3e26dcaf38fe102c226c4b0f95e7136e41141238fe12b2a5d8c7e28fc11f92553484081db2522492c4d590af273a56dc7a596cd237643e44e2987f137e124c22f8405230626645298f1d229e41642389163205a21fc82595052e0651628c1c9b12b2a587c4db8247138a41148c19509100626f4b098e999d3250a47f45183aec63f047e495a523053f8692b89b6abcf587c4db89af2bce190431c8c99138a3f8489791bd1362587c4d797e7136e091cb539595263a4a448ea8fdb1f923f047e2954d23c241dc84b5183a30621f284bc9b1135605fcadb90970b06189284bc9b12c3e26dcb5381512d3237846698c59181a4fa463490db23be4fcc78694ef300a26ac0bf8bdd321a300c8ee8c6527fa479cca593f5030a05f47298e9f2b6e565472089c530fe356c4df8fc91f8242448228b3320d64354bb292cb27f25044c6c90e12fc659c468d8d53329e425c1be942925b201441389449020a54248c295a52ffe0034999993f264a43349f592a5039a5a2a96cd7631bc24fa463490db23be4fcc78694ef300a643460191dd18ca4ff48f3994b27ea565472089c51f923f0484889bd1a4a200c96c8e252b4a4cccae690cd327e5ffc73e55a59332449a84bc9b108be26c40be818530fe26fcb0f89b7239e40b4238976302fe5a9c12390452852425c0ef9567043a183c31651cf87fe473a84bc17d030a40a484b80512b49425e6f08e532b2a39044e289bd1a4a200c96c8e251cfa43340fa9333212e592a96cc9a325b14c7694897632495475684089df23a93f864d8961f2d4e56544d7929127ce3f844d8961f136e091cb5395952bce4a444e2987f137e4114857931d03ba579487c845d08e658744bb8987131241248d291bb235e0de4264916924965b3c78f8f13135620244de8fe980a20412824c9c5135e123c816904922ba22ec93d561da08a26c4b0f89b7263a11cc22e90f9215e0774a1e96a7048e26bcaf389c530fe3c74253848f094a40b4824915d117646f4aca89af252226fc7e08fc92ec64784925961d20ee26aca3897eb288e4a540289505137a200c43f916322d53f864d8961f136e091cb539595208a3f047e292851fc225acbab845d21025cd2af3cc991362587c4db824725223164c3f8f0d208a3f047e28fc92bce4a147f08fe912d6350472996a71fb6565422f845d2eae492cac090812ebe5cd44d595b7135e5f9c72089c52c3e334c4db8c0d29de60140bf975d31ea41ac59992010b061892c7ad3e918d2436c8ef93f317ba643460191dd18ca4ff48f3994b27ea37846ad909121aa5d9496593f92822636487097cf2b9a244448798f4ae6b26c4857931d03ba3c72bafd61f136e61fc4df83792ebe12aaaf3c9b12c3e26bc4db92912962579cc49973527ce42bab9ac9b12c3e26dc12389af1fb656dc94894b12bce5cd4bae975f28c640e44d5818521f205fc0be89b12c3e334c64c8c7318b230344d797e71e1a53bcc028bdd321a300c8ee8c6523a24794c6c845f207226dcb5382471fb63a7c72993e918d2436c8ef93f323a6479cca593f525223904c3f8fc91f82424482281cd237666144bb890f2b9a4164aff8ebb20525ffc97f90d5258a561c870960d137a349c92a8de11d215836b0f89b71ca6))) (q (ReplayFast.packedGroup 6 0x41147e08fc5020a50a41be845b205a12940f5946b25ae494c7428eed20ee4d2ca308edb30f1572691a89c5136a08e4cca990910065424c3f89bf137a09c47888a532ec63f047e4917b138e44f443d9505247a469c7a79045291e4b0c0a895c9020a50a4069837d08b6631cb7897f920ee445cc748f5ab18f26d4c6394cb205a06c47ae55c9936a08e4bb18fc11f8a4204b1094a72b9249840f7905ca2f761fc4df9235138a26d411c99953212200c4de8271208a523c78895092586294cbb18fc11f8a124c8bd90812c42529cae4926103de41728bdc9b52c3e4c642498151137a08e4cca948f2ec661fc4df90451f823f24082942901a60df422d917b227a21eca82923d234e3d3c9d196f12ff241dc88b98e92c8d4e8ec6394cb205a3b6c7ae517ba08a26d411c9995291e0414a14845b09265d8caf38fc11f8a45ec9d194612a0a572491e926129963b54102910ca2f726f4c3f89bf208a26d411c9995291e0414a14837d08b6124c83b911731d2591ac84c9b504726654bb18f112c3e48d44e295e730fe26fc8228fc11f8a3f24ad289c709264f7c98c815d02a26424840917b10fa21dc8b193a127025414c289077224a3b84a4f9313118a26f4138923d28924644bb09184a2f726d4b0f89c726324f7c2498239332a523c59997631bc25a6466992351c82271464d95e730fe26fc7e48fc121223c3482289a32f0e394cae68c0d17ba43e4cbb958d234a52441be81ef2852498408296f122f65fe481490772ffe3ac47a4993f23e264c45fb5909936a48d44e295a5138e124cbb182391f823f14a5395c924c207bc0ed905ca91f5d8c4da8239246a2714af38fc11f8a5d1c7fe94a5138e5724249926103de523a7f1cfe330853c464da8239246a5606b0f89c52c1256dca355647937e26f41758f5ba34e3d6cb2354a5ae8e6324a535235936a48d4bb5961f136d48d62299234a69f26ac4df9461290e41dca579449055a0ad49a755ddab2a200cad252359e1a53bcc0289b5246a12649478bcf212a5774b0a96a52b2a579ca529763276e26ac7e08fc90926271c89e8de11d3e431c7298cd30472326cc3f8d5b137e424482284552b023c445ee8be5180a60f4c848c6b2656477c9f999d902a24054599906b30764db4c9b8c6727fa479cca593f53322390c866997708ae31849ff91e531b25f8ca1296cf133a389460681cd1fc240b4aab81eb2d5e418ca02993f282250249f58e872ce2659c70e8e1b280210dc2118d411a7e5a2ca8e82b5008a0664944955908fe0872cc8cfc11f92271c89e976313325b3ca124f1183a25772a52d5dd136a08e4cca54e3abce4114ac6942129c548d6aee9615136a08e4adb81d1246a529423583cf24d2115c7885235abce61fc4df96a5234a565491a9991135548d68228457202a48d4244908133b2582408254a59c86577460681d117ba074c0e6961519a626d411c8c9b2bce61fc4df8f0d29de60148228fc11f92394cb528453234a1154aca9977202a555c1bc99912b022ccc6f089ab02a25094835976528224384a5290f7087a1efc73c91b9306552964d58d3f2caa5a2c15e82bb205a011400798e9294939e621e899d306543de7868fc91f824244c3f90452b023a54a77980520d64354c868c0323ba319496591e531b259c4c7e8c6927fa479cca597e32656477c9f993f51ab6389487b932527d6659ca0095ccb00326ac69f96552d160aec8168045001e5122a00cd53329e353cadd90cb1bce3524a00991b218e4dacc0090cca1ef5abcbff992d205a40a47c2846d21ed3a56a779805321a63f49958c6923be4fcc60191dd18ca4ff48f3994b27ea41ac86a92cb23ca6364c9f8f8f1d2a64b27f0c46b079e3c4493455e7abce115c4d855e7abce26c4b0f89b7136a08e47f08e79138e124cc74845d138a606c40190f9118a4d6c89294689fc326c4b0f89b72bce26d411c81db1cf2271c24992612de23f84aca90af21025d8ca53581babce26c4b0f89b7136a08e473c89c7137a124c0ed89af1fc25654c0d960b2ec64984b7894a7210242bcc74931930b23b6cc3f845d1ca63784b4c8f0d166641ac0ae81511a4e326c7208cd3181a3164a7798051f923f04848963b32625dbc5ee8bf72eba416474891632b9a243c488887ab03739e44e389b12c3e26dcaf389b50472076c4e290f930362024a3491252e79606e9898e79138e26c4b0f89b72bce26d411c81db30fe26fc82282eb303611ccb0f89b1136a51acadb963b21f227144d792bd0926117c22e840524b24664930902923e626ac78596cab03739e44e389b12c3e26dcaf389b50472076cb9ec49308be1174b9e91973036498273cd61f136e579c4da8239332a39e2771c3ff093212aa73cc9b108ba26c473c961f136e579c4da823928d626bc0ed89c51ffa5d747718e25208a61fc4df89992ec63f047e4913d24425b3c4de845f2852349c43d95052b4a54240e88bdd039a56dca32815d02a21014b4c8f0d166641ac6f08c9b1c82334c6068c5929de60148488f0f020a452c0258e532e2a2fd4c2c8e91218e433474396b511761892b8acf732e2a5fec1e896669e1f26f44d8961f136e26d411c946503b626bc8228fc1210202c407994a730f63dcc1e88f0eaebb587cbae89b69dc741144e2987f137e26c44cc97631f823f2489e961f136e579c4da82392442) (q (ReplayFast.packedGroup 6 0x96c98e89ab208a61fc4df99d930b634942028455227a5d8c0a88b33181a0744b0a923f19a63a7cadb896b25226724a54862530c20414a84833b32da487c814874f2ffe4d3c686827d2b1a523cbf393e91e1a53bcc028bdd321a300c8ee8c6b2d3241ac86a92c517fe645c63393fd21be4da49b78c6327fe4fdcca5932b27f64fcca7097cd138a4114c3f89bf33b2579ca5281611f823f246f08e251ab6424462b8fe12eca4c949fc940f31b24384cad917723f663c288ec1d12b6e4474a5499c89e233c444ce89c69e233c44a15d4a52f9a2714aca948f30fe26fc98e942513553c46a5289c72b2a0584ba2cfc11f925d8cba257cdabce5634be658658c6a1be4a5854a5a91e4a44af390452ec6529480689ab30ca26f4af3948f2ec640344d59291294a411478889c533b249c419d8343251240a4085942b009e5edc4db96a52e1a4e3c78889c52bce523c9489763294a40344d5904533b249c419d8343205250ac944810b2a1218e4320942d27be25aca4353dfabce523cbb1900d13564a44a52904533b249c419d92890216013cbdb93df138d521eaf3948f25225d8c80689ab009e3f247e0913d290e618431f86350cde193c8f098d110de18a4a218f751f714e3eaf3948f25225d8ca528f11138a40344d5904533b249c419d8343205250ac944810b009e5edc4db96a52f8e54247e08fc51f924e3c337945b048e4dc44e390512eb625acad096d71e761a1499c91252962634491986412ea650b43098628a71f579ca4792912ec6529478889c5201a26ac82299d924e20cec1a1902928564a24085804f2f6e26dcb52938f117a22cc8ae970da91e4a44b8698cf138e4dc4ceb538fabce523c9489763294a3c444e2900d13564114cec927106764a24c30810a9e23579ca479763201a26ac94894a5208a200c4628f112f9a43e405f9273243a6764b04810aa01b45f480657cdaf9a271c9c792c31f823f2489e97631fc63c44a47929130fe26fc7e295952ff25774aa6924b10fa449c83b89bd210226aca84837d04f6116c02897132eda591a961cfc11f925f344e3938f227a523c4b58fe31e22587c96195a530ba5354a3255a59f823f244e3913d1e225d8ca8488812b4a3ff4a47896b1fc6579c8228fc5210245f44d599992f5e4aa48e0918533b226f4aba961b118a52cc3479272af5f54240289609137a56dca2d97af2bb253542459574a5875f344e3938f1ffa3c44af3987f137e3f047e492c3210245f4c4d89ab00a264744de880333194b0e7e08fc9138e44f4bb1948f12d63f8c822985d3052535481c945b13565824961538fa91e579c9c789ab22fa40e4bb19828a71f3f8cb0595e72f8e61fc4df991d1f825f344e38fc91fc6058489e948f12d63c44948904504724dc482894b10d0a4e3c48d99db29c64564b8d880313795f36be692351fc6091c0e89578af9b3f8c12395e71e22523c94890452ec64784a5298292ff25f34840917d28b626acc6194632c1218e4c4d92a9334a4704897918533b226f4a4f95ab2022672291acfe3048e582caf3948f25225d8ca529039135641dc91a8fe3048e3c44c3f89bf208a6424b049581208e246cc2e88bb29223a04316927d267254bc937929930020ffccec942901a603440ce92c324e60df413d98d302ba200cacd89bcab03579c81c89ab32125824a4792912ec6529483b92351fc6091c788987f137e41147e08fc51f925604aa697892b2a5f3499c92a925864614b259509137a0df4060827b31a623148e0840532163a9c93f92991d463b9c7448edd26955606af3903913566424b049077246a3f8c1238f1130fe26fc8408e812b024ce43479801323a18b493e8f492c824a62c00d2351fc6091c78890452a1260c493796c533b249caac0d0f9292164267f182472b6e587ca355579ac3e51aa91ad48f21f2455a788d61f1332271cbe08fe32c3e334ca4797e71e2230349f48f0d29de6014af392912ec65294b4c8b3320d6435483292c5180a5034635932b17fe645c63393fd27f64fccc3f89bf134610144cc89c7048e394c6f08d5b1f923f04848904517ba48d4840917d135643e4cbb958d22ae5244bb292cb2af2642499c93f927ee3904249931929ae6364ca595cd0956560474f81cd2ff205449fa837d20ee50a4b258f492ace5ffcc00909d29765f3ac84cfe32bce3c44a4792912ec6529464c8c57321205440ae961f19a63c34a7798052fce5a64599906b181a5d94a0890e1246a45f45ee8999138e091c72989a31bc261fc7e48fc1212255e472095cd1d2a524cc138bc6aaf3579c822894f08ce6764abc59099fc6587c6698f0d29de6014a4797e72bce3c449489763294a5a64599906b181a5d94a0890e1246a45f44d5908117ba26644e382471346394c6f0987f1f923f04848904528da516c0e981cd2c12042ccec80d11c823a54ae65235a96e579a788cfe31332271c123960a9fc7587c4db548fa91e587c4db548f936a579c11c961f291e26ac8be90391fc65654a32548fabce523c8be90391fc666644da548f936a66644da8239332a523cbb18f112c3e48d44e2987f137e41147e08fc9321254244018a53258626f40ae827122f6271c89e887b2a0a48f48d38f4f2b921264929908101824a2407294a71e423b3c1ed902c9d9f26d411c81eb30f63b3c10e5253936a1264c3f89bf04e2) (ReplayFast.packedGroup 6 0x574e4cc90f912d218e4897845f0da225acae999d91d275b14ac495952cfa3a4cb8759d9a25e3c1c93955d393323c1c94294b927ce26fc20291a52dc60de41b7924b1356574c74ccf072a12200c74c89bcaa9705f40ee95d49fdb5b14a5499c8aba32f1cae88bc4a4f339047838e42ae3b5c7493c50fbabce5f62bbbc6cf0d0e53eabe6d4a52f995b464d8899d2e8a5b4cb68968da2b64afcb469484a42349b49f48c6923a6479cca590dd1806477463291d123ca6364bf190db217e4fcc9fa90cf300a2f3c5f28bff322e3184a0b941121c259c468d992932565e949f5997324215aaeb5595892eed58c6bbb95892c613a964da86f51d49509686a92c4a4db587c66956c5ac3e26da8edd15b257e4242b1bd637136563be4e395e7106e25acc7789b2a0a739044e289a31332414a906c4072f024834a5e58f782fe26bcb8089aaa54326c44da8927124a26ccaf3902b23664a829f0c9c727c2431ab69d24d2da55a6e92696712fc63784b14921f2d36514cc7b9400aca3033cb285389a7125d5a8c0cfc723013f969fb994aa51b6434c7e8c6923a64ff46398c65262e47745e7928ca9b726bcadb81d12f8e563487c81612b8226ac85c94d8a96f0584be394b7135e0744adb94db339252a4312552da5de26fa783cf072b2a54b47f28999135e476c24084572d894106a299040a0fb55944da51db88ae26bca968fe513323c1caca91db20fa26c48ad92bf2b42254cbec95e7136645f44d5913d10f65d1c40189bd00a2455c4da949124da26dc840985b2a0a252ca84942507be26fc91e90fb23fe52e413a82791e463fb4b9c92a7271a552a8edd07d1fca2664bb18457136246cc3f88925123e25929e1c7fb28a624649e1554b936e2664a35976b26e23e44aa5507d88ae43e484f55d18c2618244e54fe5935e271c7f291af25de26fcae8894f134e26dc83e91a3080a115c22a92032332120422989b5205a455c4d991db33b2091c98655d1938e3f94a9692ef137e46bc93689b72ba2115ccc5891f08aa12ac901848108a6123c24989b522ae26cc123946b2036476cce0957f2b6e5c2c316598b9fca4bbc20289beaba3115c4d84fe5938e3c1caca845713624edc4d58fe512a6255c40195d12922662caf389b322ae26d493196f1297250944df4fe588ae26c44e38fe5128a253c4d39491136e4ec412392412f36475a9d8d52d1fca269c22b89b1129e524499c945522b642049d894211e0e56549db89ab138e51acadb96092eea458c43f9505267a26d42499261091211548fc533d9362269c4db946b2b6e4b3c4aa913f129e524499e9177090e114c8f9577588ae26c44e389a7136e51ac4aa913f129e5244bba89b522ae4cf44d9917708ce114c8b55775934e26dc24091969fcb115c4d889c71e0e5654cc5952d10fa3f94bba915b257e458ca0e89b509261204883541d938e115c4d88f072b2a662ca96887d1fca43e4a489157283a26cc066846733b23be48605775a1f2427a7f2c9b1047e091c7f289b526f626cabd6d7ad28d53c1e22b8f069d434cb4a3195891d413c1e783961f136e26c424489af22fa626c4d58ea92c113c1e87c909ead1b5624b46552d935e54b422b89b0aa5b43e4a9658cfabce26caa96d52d02c20d2cac691ef28aa26acc4d8ea92c1154b6b0f89b6a54f19f44da92a724c561fec3f97c71362587c4db8a01285656dca8490f908ae2714b5389b32a5a535c4da95651ab6334c638997717ba4c5c86e8c0d31fa31a48e98c9923ce652cbf38c0323ba31948e891e531b25f8cb5194ef300a2f3c5f2958721c259c46a9994f21b64fec9f993f5283226fc20282ef06f2633c720845d1e0e394c2559775239e12e41a389bd1a4a23149af833322fe4f044d597ff31ba268c8f992ff205a5734c1d8f4f26d2342c9b78d15282634bc9f58d4f209e4fbaa15d61f28cd61fe500961f30e9501e81c9406aae74eb4c6754a5a072238c83d57cda07246b299dd699267626cac23d453308d3e8695f91b32fb23e82cabcfd32fc251328dad61f22d95c0681c9776ac5f26d4840962f2e0246d2860c4912182655c883548f880a4d62a26d1ff2899579e4d795e72c3e26daaf3d5e7291e5f344e294a5048e4114ab998f0a94b5f344e2948f294a5654af390451f823f147e489c730fe50ac0b097632a9a267480690812e8a26ac84c89bca857523ca5295952bce3f047e28fc92e8e5532c3fd48f294a5654af38fc11f8a3f24c3f97472a9961fe60689c7294a0584aca987f137e5f344e295e7291e5d8c80689ab284a5d144d08cd328565dac64c896b25223cec6398f0d29de6014599969920d6435483292c5180a50347e28fc11f9255348288c5718ca47448f298d908a6101482299d920de5f9c96e8c6b2656477c9f991d323ce652c9fa8de102a20574ac390e11a3659c4bf18bdd18ae61fc4df89c5080a5ae469290c71c86394c86689ab1c4a356c7e48fc121223c44b5793d920be656c00b8011079e4f2c7f0506fa10262f483781052a1265b2828c69133524142788d87f1ab6354cca78c731e1a53bcc02969920d643549628bff322e437c9b4936f18c6505ca0890e1218e43347128fc91f82424484e93eb3256659c7438f851a9e4a3ca7c542b938e431cbe68e4328563c4472990cd1f8a5294aca948f1f82579c7e4911d02c2553484097cd138a))))) (q (q (q (ReplayFast.packedGroup 6 0x5654bb58239300a661c93491e5137a01448729429040a126cb0886d3324147969269750b30f5424830975113795f560b096c4a6ef4ddcbea902ca253587cb629129138e08fcb1d5129ac3e5b148949987252641844de96a92dd254248f281d130ea652c912976b263251acb1980f501d626cc9b89751243e26fc8d7945321f25d8c8a291a5245e4a1411082252052534c81e8fd927e640ac49a92fd2b8242247669938a3cb5b148949987252641844de96e90f7e267487c8fd927e626c48f291af2b124bbcbb196d1137e5a344d9840530be08e4c4b84aaa3cb587c894998720c226f494987bf2a12487caca9874b30f5b140e8961f330e44a498c91e521f23f6484f51e5a3ca3f644d851e5ac3e5b1478689c7133a51ac9b894672b2a4afc8ad917d2da644f44d589bd315e4794847912510f6629cae291af250a46944df5987ac3e5b14cc3912903a2652cbb5946b24d243e4c028fd927e626cc9b89125136226bc84f915723de5244840915b317a26ac99c81051e4a58dc307861b035e4b3c0bd844d2af63d44c7c9527228e5924a3c5637ac6e5944a505987a25243e47ec9420a253587c8949986a7ef1fdc49794689f233e444e34f0dac3e45b2cc3d987135d491e4939168aef75b14b0f8f07275a51aa880c927293d661ecc3910121f2587cb62977b28d64eb48b4577b83a25b12cc3d61f2d8a661c4e3823f2c75661ecc3885514a65414bbd92469f2b5b14bb589b321f2590a923d6c503a25dac4d990f92c855deeb62961f128e5dec9235987a202661c7ca90f924e53e56b6281d12dda26fc9779431220221dacc3d61f2d8a294c3fd99871de2251c0e897d328d64bc47ca887ab30f587cb629987138e08fcb1d5987ad8a294c0e8976b136643e4b214f919f22661a880d61f2f0e26648805807b00e26bab41d6c5224a24bcb419106a4f726c477b845d20593c1e783927aa93f3c1ca4f549d9e0e5272939cf0724e551a67839468a2d33c1c8b44fcd88d62712b2ac46313894d8623289c4ad530cec4e2593388ce2712c6cc3cf138947961f489c4b2970f844e2580588aa27129f9c45313893dde23f89c4add30d0c4e25061869a27129bcd1ff26f15cbe8ff972ea6374c6c4e2508da11a18baccbd997136146ae8d59060a94b5294b7450b9809e42e2a42d7452909572eaf395caa80f501c4d757cdaf9a26baa47d48f137d5b2eb6589b0a94b52944d75117a072445aa5ad8d1296942ee94290baa7873bac9e153dba9de4f6a9eed3dd24f23dda9fdd26d27f64fca8efd26d23be4fca8bad26d22ea4fca85fd26d217e4fcaa76d4ed300953bea7798049fcb49b47f25109a4da442275fd26d1d7d64669369918a3cf49e49368e252c5234944de8c0d251a479cca590d5135e5f9cc868c0323ba319496591e531b25f8cc99941121c259c46a98d1b21b663f463493fb27e64fd4bd2982b1a2a433469796a91a9e4d8487a905b304a413c9f5941326de4da4c1d99bd251e55944df8d5b2caa3f32ae2c9af23fe5712b69d6d3133a5d12872d0812e8e04129e2d26d278a43948164fc5aa125f1c43f4f4d8c163d32795d3a525ae3cac2645939935602bcc9c58f1a7aa18a43379314a0a7414c87c942f31e1433e93696c518ae26748239585337e054470d8e1d084a108c0ae992d219e601484a841b12e23f14aab92dd18d2436c63891d327f64fcc6018bcf13663c3497f90a5307a31948e893f732964fd47e0905308aa4cec5ff97631202394c0b08de12b2a487c4028b3327ca43a4630941727f26364bf1972d21a249e493696c52ec65654a538c71133a411cac299bf02a2386c70e842508460574c9690cf300a425420d89711f8a555c96e8c6923a6300c5e789b31e1a4bfc852983d18ca47449fb994b17fe3f04202905308aa4cec59993e521d23184a0b93f931b25f8c86d93fb27e64fd48228e251ca658a40b08de131d6326c606941126de4384a09967127d6354ccb3994f1a9e5004a7c968b17ba5ac483750d1a1a243e4a2a572da4da49e4bb1962928c247847f591412e6e326c6a0941121c259c4a008d2f1a2a34349a987532e5950beb62867d136a414c78389ab267238941ef96ef285e0d34c2d91251e4a56540ae815108a6115410896bd1e86271cc2a8e871c3a386cbc78425084651fc45e90452ec6567c81496b11d5627240da94cd04b626bc91296b9243e26fc3af9738a8ff44f41ef924d205615c4ba8947f137e1d443a687550eae509a7a1d61f2d8a3d0c4da823f2632124cc2c95b731d226bc7b9911728c55af6b6290531e0e3894ac28e8730aa46ecb5e92a7135e4d24a5c9902b0ab49e4c2a90c69f8b3f147e095e71d4a26ca7e6d26d24f22f7494691e73296347469b90db27d231a48ef93f327ea643460191dd18ca58a486a976525964fe4a088fcd31b2438468a96711a5e5002c1acfc330695bb646296ec9f9b49b47e651c3a3865624cc95979a57e65e2986c7f12fb246cccbc588da4da436c9f48c6923be4fcc63991d323ce652c9fa94ef300a2f74c868c0323ba31948e891e531b25f8ca0c89bd1a4a5e949608b33311945667839158ae1f579c7d089991e0e4a148ac90812bce1fc4af48e932e0252e44d589bf234a0dbc74c4fa193323c1c7d055d392d625a487c89991e0e18e489796431366574c7d0c9b11f425152b21cf072c85) (ReplayFast.packedGroup 6 0x46344e390c7330e608c47488e12d2a5efc3288e53181a55244998bf7219a52847438f9d285a0144b7790e5300a3c94b1b542d9bc226cc98b8c7117ba26f469291e5285a48448a092d52355608e4d891292faa26ccc1a93152bde3aa487c909f22b656dcbaa89c7227a5f4ccc3946b26e24bbc8ff921d2ff219c4c0f89ab22ae326cadf8de11666315cc11939f137a5d443db91e51fd65cdc8a087a30eba1d6c3a4978b31e223e4a45539faeaa271ca3593711c4a31c486d90bf22b6476c89489b317ba4c5c86e8051323e5bbc872980527e64e7c79299252676601cb1b94ef20d64b74601860d179e4294634983d17fe64dc8e98c6518c244248e8941727ea6464a0890e11ffe101490a4fff938e35647ff9854b047271ccc3915b25de26cc8ff8ff1137a0144c8f96ef21ca6014a11939f30463c94b1b8feb236650cc3c194a928e150ce79289c725de487ca199717231648f47ea8ee91eae39eca7b90b29fe33fc487e4ea9936244a4be38f331d524f548a590f929b14c5687c9420b24356dc9cc91ff20f66484ab2931522054f8646089972c85491e4048999248d63fe74390ccabdf57bc88889c7133263fcaf78f332ae65dec76f90f91e0d49e693c93e0ad3749e4b4d54dba9b65b12a5bd4b72d89587eb0f97aca86350c4b625573aae65b12842d6c52c3e098ab09d6132d8946f68de96c4a4db49b48425401a4f2500274ad26d1d29465e8cb96c4a54f4a9cb625625ac4a5b12754cea92d894c66b0f9318aed75dacb6256a5ac3e5a929d6d3ad2d8948aeb0f922aa10f49e4843555dad8a587caae5999b3325b12a35d61f28d54ea69d496c4b36f49b4cdb5995b32a5b12cc7d26d331d498e93196c4aeab587c98c593fa4da64faa7cd27924da53e2ce4d9c92d893cc679896c4a0db41b4b625467ac3e519a748d26d1d2166aecd596c4ac47588cb62599bac3e666a888d61f222166a6cd496c4a6ab49b49aa5971b2e25b129c1d27927056416b0f96a4ad4f587cb5355cda4f25732877d26d21dd438693690e0b2436484b62593ba4da64eac52d8a52d893e1693c8f84a353587c8d45859b0b25b12c3ad61f30e9439eb0f90e6b127624cb625799af325b1290bd61f242d5f06b0f97c0aff35fe4b625819b0325b12819d0332d895786af096c4a6e34dc4b625465ac3e5192b1dd61f2c7545b6b0f916cab5f587ca33540ba4da502a866d27921994fae93693eaa73b587c9ce57d3afa65b12910d2212d89535eb0f94d6a20f587c8b6518d84765b12826c24b2d89610e11f96c4aad3074cb625525839a5b129a4c15d2d8961060a896c49e670584b6251bf84865b12b37c2392d895a7611e96c49e6f0914b624f9584b65b12932c24d2d893f4612396c4a8db587ca36589dac3e51aa982d61f28cd5deeb0f9464a27f44fcb6257ab83a25b127b4c45f20514c568ff96950c2e41ea8d5c9b323ee46acc7893151ed153869368d191a6634546978d4f21b642fca708bdd251a4dbc88494132fc664a49f58d53209e5eaa9c6d0f9284163feb0f916d2bdf5b14b0595ef31fe10049c6977b2b7240cc9ae577ba71a582c87c977aa71b5b14af798ff208e5f544d991ff271a5f544d995b72bde63fc8ff845d260957beb0591292faa26cc8ff95ef2b6e6274458860d0c5957beb6292ef23fe3f6c11f93ad2fa6271c8f0945f2d925f64af78fd122d13da67b494a0b1ff63fc932961f1176582c98c8f95138d4996b6298ff11d247fc93258ffac165f544d998ff1e6e43e4b214f37afaa26ccb0598ff124e3cdc87c91689e6f5b14bea89b32c1663fc79b94311e7f4bbc8ff8f3f2a0a65a279bc92725de47fc87c98352756590c8b48f3713564c4c458969d2a125f644de805128465efc3bb9822b1ff587cb62960b2faa26cc4e3823f31fe59bc87c946b2c4a3c1ab37d66f2d8a587c4e3823f28d559bec7f95b722525f544d9862d2d2a5d74b37845f264d63feb0f96c52faa26ccb0589c7047e51acadb91ff22e64c1687c9304ac175b14b0f8999138e08fca3591ff2b6e582c83d54cba24a51a2993d6c5138e124c11f9327299663fc8df81e31e6661049a4560bad8a44a4bea89b31332271c11f960b13625a5447084072b6e117422f862d240244bc8df863d3241582eb0f96c521f247fcac6949128d656dc93293d511d2507c9c657d5afaa26c4b058fd8a7334e64312560bad8a08e4b0595249dd75b149368bdd1c4a07347438c0d336d64c687c946914ba4f02a92d61f2252549497796a52b2a4e74adb91ff2b6a160ca2f55b5ab6a1892a92d0f92a4961ee4939168aa4b587cb62927924da2cccb4c94ed25de5f544d896a52b2a4e74adb81db18b208e4af391ff225252e4c5896c92c42117ca92845d215e239447498071ca6389460694630da659bc64d985930f664c499390c71dd626648f296b5093243344d59173137a349c743817d2c8655a481657d5ac3e5b1411c95e723fe44a4bea90f925de6664c2196c923665f64a3595b727aa5634826918d23ea58464959468afab587cb6296a502c2587cbea96a52b2a579c8ff92ef2d9258448f2991f13795846b6297d52ed608e44e38493326610dc88657d5ad8a587cb529595047247fcbea92ef297262c49db96c922b626acb0889c7092664cc95a91072b5e542483099052eaa26f2b08d61f2d8a579c8d990432d4a)) (q (ReplayFast.packedGroup 6 0x43e44d794211fb2510cc3f845d08be5634cbb8e832856439cadb9259335e655e76f9464b35f30344d797e727d231a486d8c7123a64fecb5194ef136666bc60191dd18ca47447f293f5262e2f3c5ee8be517fe645c63094171d7e5f8ca0c89ab248e4cccc648de12a1250849fb913b24e6655c71280bf137e356c7299217219a573464c958721c259c46a9994f1f4e189427b89bd32c25ffcb6592ff23e660ec1e893c49f4f0bac4de84f70c49510e4d990f9135e50847ec98c9288650ac87395b724b226ac7d393f732ae26fc91d82eb2b7a26f291dd0f9135e50847ec8e8321ce50acadb925913563e9c9fb845f017e1894c649957137e26ac27b914b0b0626f40868271231648ec791937526f2611a7d3c8b12aca64744df5443a1f226bca108fd91d06510c98988c111762314458915d137a519cab289bf1f4e41b4a0394231355510e4d789b321f250847ec924731923a0c9fb913b32ae26fc7998de130824d24a2192c12b6e3f6cb0f904d2b4612aaa21c9af319243e4a108fd913664fdccab89bf10125c0489d92472a0a0bac17189bd1a4a13dca2197991ca657344d589bf135e65dc60697e727d231a486d8c7123a64fecb5194ef136666bc60191dd18ca47447f293f5262e2f3c87c942108be56347418fdb2632413464c992d32324bfc852958721c259c4ad184ab234612dc6e88f8f3252342c796828f24f5568e87c89af284246bc25395a2a58343e44d794211fb226cc7418809248e44eca3498c927ee655c4df8f33269261046f08e532e024b04ba48fdb2c3e413425591af2b455d264d589bf224a26cc87c89af28423f649238809319265dc60697e727d231a486d8c7123a64fecb5194ef335e300c8ee8c6523a23f949fa9317179e117c7418f952f56549421b8bdd2e92531c5f284a70926561c96b8c9921c23bbcc8c8d1b325a5f8c97f983b26d24dbca0993eb27064efc82052c19356111ca1197ab258144ee40489a324e5472e64c93eab3b743e47ec99daad8340e4a3156d1a50a12aaa33d5b728ce565487c8e83313a5b44b608fd90ce220247ec959526e23a0cb7191cb22763f4c4df96ed250a3ae4c9889c7209a568c2554fd3a3fe3f4ca2f94610d9a4f42ad1d5952b4626ac7ec90f908ba117cac68e832dda0de440480f701fa51a4892935102fa5f14abe5351938e47248dd950526a25bcca3b513b9fb24a1474195e71fa2271c255913b2736542cc9856c1a50a26c4ba384ab235e5b04a5356d1a1f25b44a105041a8a64104a2f97eb32855b46adb989d26e2519caca90f91d063f6433896d1101248f4a58949b252250f4adc94a92dda26fc9ae995713324bac7e889c6a87b50f47ec880921f21174ac694672b2a3a0cc989469138e44948d4892f0d5e03fcabe99572e025f842c689bf135613dc7d3817d137a28648e456d1ab6e441a91ed835275a26fcb769468b1ff394cc7f4e83935e43e4a108fd910123a0cac989b49d0743e4a108fd930aa51a4c648e82b0ab101c45d88b122ba5e04a5e4e83a1f250847ec8e832b6e10144df9957124a24bc4e3999b13653a0e203978120f559e6ab2892d125626cccab95952d4d564e20289bf306a26ba857ceb5215d4f564d798351ab626fc8948fd9332a5deca358e9f2b6e65dcc029525181a26c487c93d522964ffc91789b32bce46cc82190f92852530c7bb90e4a7ff26c49ea914b292245f44d5915719364ffca8295930d5a4234b3c906113794ffe8ab8c9b17ba26c48ad933b2e8e2ccca76990d324a41ac86a8be5180a60f4632931730764db4c9b8c6127fe6464946910927aa452ca4889c71bc26104aca917d13564afc8ed90811d064394c2a82eb04e2647c846923d21e25b44a42993b285d61568ab8c9b17ba26c48ad933b2e8e2ccca76990d324a41ac86a8be5180a60f4632931730764db4c9b8c6127fe6464c7e8c6921b64a349fd910927ea52444e38de1308256548be92bf23b626f469296d12cf2521471286ad21e26154a0b993b1ca648bca788e872d624384bc7968b219e5a6a741cbdd22b64cecba38b3329da6434c92906b21aa2f94602983d18ca60ec9b6993718c24ffcc8c92bf138e44f46f0959522fa476ca8490612d523f1474189bd1a4a4c8491798551c4a59e4bd2902921e25ffca0b936529e24384a705593a2b64cecba38b331bc2476c6388bdd13664c5c86e94ed179e649483590a5180a60f463291d130764db4c9b8c61282e3afc8be9841251a3f94c9d97e321b642fc9fa941121c259c486389c72b2a26ac95f959321ca4184b5489bd1a4a394c91796d30e9e43348148e251a1a632ca7055939bc26104aca80eb2b2626f469296d30e9e343468a8e53245e34bca0096b12d15564e138991f0ec2564ac91d429205226ac0579922a62b3ccc9498100b06b57bc7ec91292faa26cc8ff9835262a26f4b3c969520f54c56c1a91ff20f644a4bea89b313624c54af78ea925de47fc87c909f2102607c4d598352172418408097f926926104872915b23b6455c64d94911bc22ccc62b88e511d22384b4a97bf1ca659ec99b96ef1a4e4014803980527e63c9470e99252676601c9539637218e4dc48668eeb28d560d64d891292faa26cc87c909f22b6476cc0f89ab22ae326cadf95ef1d524bbcc1a8c5723fe56dc338866f243a51acbaa97d31c4a61049a497f926e2) (q (ReplayFast.packedGroup 6 0x4ff44e38fd91f2243e48ac58939fb250c49fe89c71fb226647c8997a9f933f249fe89b5135e271c7c88fd91332624cb4886390c8243e4cec4fc9a7fa26d4b5194ef1f863f24b27921933b62ccc83590d5135e5aac4d580bf138e61947c896291fb2266464c8c0d27d252e44df8d5b207a5b2491497572bfa61c4ad48c591f1a4dc437a86fb18d24f644d98c7323a6552ca1296ad22121174cca9585180a5034ac394653352378443e8c6521c261049a497ab2a4a20fc8e88bdd1d2a489cae899192062663cbf196711a365a2c6a9994f1ca649e281ed3fd136a48644d794b9137e5a8ca778fc31f92593c599906b21aa02fc81e8f91138e3f644cc8c99181a4fa499590c7235e394c20290f9219a469422e987b32ee117c4d98c7318d2552ca1296ad217e474c602940d2b0e442463290e127ea4744c8c92d7137a3494462949d12463cd4799963f05de636a79ac9b5243252e46ad89bf1f923f0cb148de12bf2389433887bf10f2260c4c09691122e238c8ae52d7937e014417592d71e6a4ef27c8c9af136a3f64a8488090fe2200caf489bd1f2252e4b8093e7137e26ac1388051020a51848d797632fb2117c81e82eb2316469420292d71e464dfaa30c9b528c23e467ec89af138e5654749967d2bce26ac4d986f51f2151867ec8809100626f44da95e90fe254244d794b92e024f9ca3089bf135641dc88b82eb284609c4028944902fa06141e8918b020a40b47ad8f231d5a0ff4a578f2908be40a29fecfd927fa49bccab93ad1012200c42f886d2bd226f49258f332cd549be4d78fd9138e57bc4cc926f0fe21fecaf189b3124e1bd4b0b915f2eb6182c302883f1086215c4278f8932fd578e4df8fd9100626f440495e90ff61fc4a8489af2bce5f6474995e3207a4f9c4d5827100a2462c0828f23245e3da2937cfd9138e26bcaf789bf133249bcb3797f728ca56548b6887ca4df271c7ec8999136643e4c3d57f7938e20ec7ec89af2bde26fcb3794652b2a5c044d5916d32da59bc4d78fd9138e2664bfb91732b6e51aabfbd66f28ca4d240ed8fd9138e26bcaf789bf1332440487c949d08be564c8928fdb2fee49bca92984986de61228b6d66f28ca56544e38fd9133226bc978922f220243e4a4e91252dbd655e7ec8f3332ae45b29d6cfd91e6651949d690f928d14ff664d93fd27c144068808fd8a7c343e44e38fd9133261ec4d789b32ed656dc7ec917324e561eec3d8fd8a7fb271c7ec8999135e200c3fd89bd21f260d44df845d27fa26cc49393e12c864c4cb7688bb1de2564c17593d7089e3b7cb0b98932462665497892e510aa5f0a9fecfd910122ccc3fd87f132e6271c87c8803137a26bcc1a89bf08be4cec83594ef22523034cbb97652822438486a8bdd321a300c8ee8be517fe645c63392cb323211749f4932b18d6477c9fe910927ea356c69395092c52266486395e72cde076cbec9995207a378496682eb28ca5dacccc929d235e4bc47718e53245e590c94790cd2dbe40a4639983b08ee3c84b40953b26d24ddca708ec71c4a57542219300a53b26fcb008443086e389470d8e871ca64332b00c9bd05d6508c4d590392c024a747cb945c9f231fec3f889c71366249c4cc8f912712457a9aec9992fb240ac492949ca713215c427924aa59b5f8ca0c8d1b2e3a4b32cbdcfd921f249cacdbcc59336d5ef66398b33282642749b797bd251e65eaafec9b5138e2664afe8fc7271156e67ec96ed2b7226fc9ae89aea8cf26cca149466a8870114b58810ab1b73cd496b5781880e5e0483d5075ad4653bc9fe928d18d2303cbf390749e573cac9d28f35099149b6638926ca0c753bc98b8bcf17ca2ffcc8b8c61282e418cc6d8c709f1726d49ba975720563e2ca30552d880a54b29c6cd5b2fc659c46a9994f137e2f1c5e299bd2c4e06740d0968b1f1e353474395bb1c36432c6f390831bc64dacc8d8d491a5e659c68a93eb1a163bccc9693252fce56644da50afa8224382b55d0392d555f464d590292fa242bac7dd7c118e15b364e398432d9a4d6ab56d90d2d5a63eab2ac9c72caa3cc2cedd9db271a5634a2189b51d0659bcc2189b3138e43e49234e839d0623149899443136a44a4a35977b2b6e03fc4d7983524b226fca1189aa9d0720249c69443136a3a0c8228999135e271cc1a9843092646644df90f91e1211741b794692c464494886976f288626d4abe9572a08b20249e0938ca8cf64cc7e8926eb123647cc485443a886271c87c94211fb2519c4049930a8cf26bc45d88b122ba519c4d7899922e5510e87c89af28423f6422e958d1d06510cccd96a72b6e411498988c1118a22c44de95652f8226fc92c82eb1356113c8dd81dd02fa55f2822c9af21f250847ec94431012666cadb8fd108ba117cac69045326249cca3491252cf226fc89d978724b226ac31284f7229626f413882eb1d3e129c886935b086e3c5477b4e9f9fa23cf44df96a71d064d6413882eb00e6513c74f916b03ba05f4abe4e9fb336549474f8fd11d765e3477789c907a256c481681dd03320872822d0f9135e5084a21999b2b6e3f647419203137e2024b3c9468a88743e44d794211fb23a0c4d99443208a50ac9fb97e1240626fcc6498b0a85726bc45d88c5116245744de942b05d626fca339564a85726bc45888c126263a0c9eb9565240626faa21d44301fe) (ReplayFast.packedGroup 6 0x3dac808988f180a44246ad91dd27ea319496599192fc659c4a0c8d53329e65144de8d2732c23a44b918dd3262e24bc35a96c724d965168da8de133b62ccc27784f5328a3a529d4c9af28c65fe436186c70c6a41ecaca91b525e23f647ca93a90966587c8d696f92a0a400c4de887f287e6054a3984f51f795886ad797811dfe26bcc20845f08ba563487c96a7224a3f64c98975528c6465c64c97e72d4649cc90b8e53236a268cae699772b2a303482691af094e5884bfc86c70d865a0cb8089ab2c124d6c7ca93a92aca26fc9a8817d2f8a57529adc9ab236a3784ced8b3325e258ec9ad8bdd2d5e5b2cb4f993ead07129c87c96a7224a563422e92f11fb224bcb4189b323523c9c7e881f52e69465e97891990da646bcbfc5755a09a4bc47ec89b530865d542499129306a465c99391992d9a44349ad8ec1086e26fc0da8f2713565dbcccb8ef51e164d7cbef8f1b2b8d419eced8b3325e2419c83596a3136a610c24993272d9a4d6c76b90c2a42f26bc7ec96992ffa26cc90b892d137e582c83e57c1b3b62ccc9788fd917ca42945ee91292f8226d44d996a3125a41acab297fd258b485c4df4eff9fb264c4bc090f92d4e4494ac6845d08be65dc4d799db16664bc481c91ff135626fc90197fd29da5b344da96a320d6435477f90e131f6429685292c513653bfe4d7845d2b1a43e4b5391251fb264c481c89ab2d9a26d4bf396a31932117cced92f12f0247fc4df92032ffa582405f90771ca646d493989a32b9a65dcad7934930825654606904d1bc22ccc77f969f2052410c74a8bdd2f5663dcb1695d523e2511c76c982f205a0afc8d156cd817e4bc424996cc9e5b40a4978969f236a3784ced8f2d1f1e349406a98de9dff676c599845f25e25e044d791ff137e480cbfe94ed1fb240e44d59609017e356cc3895a91ca664c499990cd236a43e493989a32b9a3894b53912532ee436cac6845d2b5e4d24c209595181a41346f08eff2ffe5b2cc0497d127b6437c0bf81f530422f9c5ee91a90c166434946936d262e47dc35a8c05322e43acca28c7118ce31848ba91d1282e3f9475f93f532b664ec7988c989e5b5f8ca0c91b51bc24bc4b4f8f2d20515a9e7ec984da8d2294c7834f2d9f1e3cb4c2658fb936a5a8ca7789af2fce326460692f12822561cc7d9764a42f4bc42029202a09b4bc4a92904d28d556be4d792f12b5e485cb53955d30ea55a44da89b317ba59f4bc09921137e356c7fc903933b626ac05f92f1242e3264b5389b3262e2ccc4d789b52fce3034b519915323231c49f490dd1806477463591d322125f8c99590bf27ea53bc5e78be52ef649948da8de11fb265dc22f93c13262561c4d190e11ca6480cb3895cd28865ff4c9d968b2d3e4fb4bff998f32cd3fe6ced95af25e25decc3a89af242e26d4b5389b33242356c4df967d2f0231c464c8c0d2fce4fa499590bf262e2f7486e8c0323ba31ac8e9910927ea2cccb51991532325f8ca0c94ef179e2f945ff99171ff24994ab4955d236a37847ec862d318641ec3069995226a4a5ca8f89991ca6480ca3495cd0d662c6c835983b26d24dbc631941728224384b388d1b32ee117ca0993eb32ce541c9c190872d3e4f0cb4580b1288626aac90c9af32423f62b3ed2f1242e26d44d78fd90fe21fecb3e89ab280e40e4b8096ab2fea5624c1459959fb243e493951b5a5e246d4cca9957237a444479995b7136626d4c3a89af30fe18b43069565137e10141bc93cd096e12aa749d3eb209d4bc64e38fd9133226bc9788803137a3a4c98988c11e7e26fc20282eb27ae45ca749ce931fb24bc44018d27137a1fec3f8997321f25424a96949f33b62ccc4e3962913324ff49428c0d135e590c4d995e72d325f64bab89b5193644a4c1a966f320a4e745ee89bf332a572cc2093492a4a58046f094a707a20f6c77291b32aae66dababd75725e13a4e97890f9138e3f644cc89af2862590c4d995e733323a4c4da52f1938e3f644cc92f1286265eaa96d3fd2a5a5b8a978d2f1138e3f644cc90f924e54bc64e38fd913324ff44d7995725e221f44bd90f922d1527e4e38fd913324ff44d790c7293e2304cab943125e23894cb4887d12fa3874c7f59699fb2527c46289bd135e50c44e3899925e23cfc4df82eb32d13cfe7ec943132ae271c4cc8f3f135d527e9fe8fd9293e1fc43fd89c7133243e4b2189b32bce5f6490c97812dc6200ca8489af218e5d5c4da9835273a666494e5757a7fa3f643f887fb138e266487c96431366579cbec92192f025b8c4d78e932eae117cb875219abce4ff44d795b7303262749b8976b136a4864a5c8f8b137e1014b71549f938e3f644cc949f138e4ff44d790c712f2387488086711c4a63fa880c9c727fa25e470e90c7220238947438e53219944069fe97812dc6271c4bd8fd913324a144d79101256e239448889bf06f22202880d3fd2f025b8c4e3897b12f23f644cc9101136626bc48b98a510fa666481989b52ba65d727fccff91fe64dca9fecfd9138e26bc9fe97e7136a57bc4df899917ea2fdc324863d225e43e422f845d2c863dcc4d9966f03b6559c9179428a7fb4ff47c889c71fb226647e489251fb243e48b44fc9a7fa3e444e38fd913323f244d990f930f53f269fe8f911f92624caf3902b28a645644e38fd9133226bc4da995730aa5d2cadb9172a2b3)))) (q (q (ReplayFast.packedGroup 6 0x470e8e195aeb30f3f64a2a5777aeee56ba950cfd925414fee7ec9454a1b7436c9fd5175a1b645d27d0cfd91f41536ea6d95aea0a7414cad751dfa1b6477a85fd0db217d5d968da9764b137626cad74e95a36a3a52b12cfd92c495f1ebe395aeb31f46d4cc75263a4c656bac9fd1b5327d4c968da9324a8af3f64a2b552faa5e56baa7cd1b529f1635ec6b95aea59746d49655545aa8a56bacd5d9ab2b5d42768da909cab9f3f64ae75355a36a4d52a61d4c32b5d43be8da90eeb2973f64a2a593ba36a64eabdccfd92f71486e90d95aeab0f46d4ac3537b9fb24deaa78d1b529e15f2e7ec97caab833f64ae053b7a76e56baadfcfd92b7d502e8da940aa82b46d4a0a5413a36a504aa10cfd928414eae7ec93aaa4eb49d4ad751fba3f656ba8eccfd923b146ce8d995aea6734ce4ad750a3a14656ba982c67d2b5d52667ec9498a9233f64a48509f9fb2427a8add15b2b5d4afe95f95aeae8f5d1cad7517da2fa56ba7edd1b518c13c368da8c64a96346d463457538d0256ba818cfd928a93dfe4da968b1efe40c4ba994b0a25307c48d857abaf5644a44da57abab5e3f644d797ab1e1a3f6c982959521f2455c4d995e71fa210144e396e93296661c934820b2bb226f4a11805b20da26ac872867120724cb4be555d9af563f6c9828f3321f23d048ab89b31fa2271c78684052bce5654b69924d20da57627a0d5af1fb24afc7a055d9a1b646d47ec95af1a4a3c34bd589af1fb64c1479990f92842455c4d984052bce3f444e396e932965764cc393f3300a49a41048fcd04164494a8e966f193231cc60697e72d4653bcac190951806477463291d132322f3c599969920d64294ac390e127d231a48e993fb22124fd48df93492b2a3ae49b89751243e356c8d79453234a5b44729918125fa5b4c81591452a4e5a6cabd84232c0a5a2c85d90290092007c25194d129ea1cfc85a56e99fb25bb47d05987a1b646d47ec95af2f5626bc9828fdb1e6643e4a1080eb01f654248ab89b32cde32646398c0d2fce5a8ca779583212a300c8ee8c6523a264645e78b332d3241ac852958721c24fa463491d327f644249fa8fd1138e58a48638f0d080a579c6f0959526e2652ccc390612dd2356c4de8d252bb2487c8d794532da2394c9f98f7723024334b698e252a4e57e495c81af1d9648ca87dcfd92b5e43e44d19157213e23044d992bf21f649ca8abcfd922ad3c36bd58f0d2fa656bc7ec89af137e62c4c5e91ff25de5b2489489b523c251ac8a192f1138e661c8f290e5137a62bc87c820b22ae26ca978cfd91fa226cc87c9156a28756bc7ec91ff23c262c48ad92ef2d924c3487c914322ae271c7e889b2a1b7436c8dacfd918ad56be4d88fd99fb256bc8da92f1240226d2978d1b51fb226bcac992f12626230446289bd306a26fc175844f08ba46ec0f19612a36b46d49788fd9286226bcadb922b33365bb4a3589b5137e4dc4c2a91ff240a5bacadc55af88be56bc87c96a6ab5f394c4d792f12b5e56dc91589b528d64dc4ccd89b3243a4d24c2086710cde19acc0c91b51fb24494496892f124e5734af4958d25de47fca2694b9240a47848e393751f9e1174b9c9135205e5864c3b915d207e1a2caf09285080e520c8dd91c91ede51dca82922d108221faac6d58d25e2676c9158c99333631c460689af136a5f9c9f496a329de26cc98b90951806477463591d322122f3c59989bf080a480cbfe906b214a2ffcc8b8c6723a26464bf18d5b1ca64ccc86695cd2e024cac85f93f528d6413462c958721c259c47488f8f1ba2374c94f84bd1f3e2104c7396f91efe4d4c69296749f1f676cbfe8d5b137e26ac05f92f1333626cc98b922b136a5a8c6388c99236a3784599980332763e3c5ee8045279e3cb475a95d4a53f26ac05f845d080a4bc491589b528d641348da8dd1253e5a7c25b84bd1f86514cb6591a5089653ec9a895051f9e66ea748d2f1245626d4b5194ef193251ac4de8e912d6e5be2af4d2f133b656dc91589b52d4653bc4d797e7333626cc64c921d269261043389819181a41345998fd910061fecaf4933b253e52e4c75906b137e31642028e90ab5f26bc9788fd92b5e5654c2090f908be1174ac696a7224a5e04c9897551246249c4d98fd127ce26d4c1a92c52dbd4f9e7ec87f114a626bc97895e92e0255949f389ab137e480c74c57559fb2200c4de87f114a65424b53912533b64bc4baa95e92e0252e49f389ab137e5824b6682712406508c175810523163a641e883e5211a3c8c4d986ab0d6240a493d94c51d1e3ab420691a32f76533c15e9448b26343e4b5391252b1a117422f99db16663f649399931242e53b483390d52f024bc4b1084ab250a468cad78eff135e676cc20845f08ba563487c96a7224a3f64c98975528c6465c64c97e72d4649cc90b9067166653b472989a32b9a65dc9a49595181a4134be098fb21c24ea4a2992ef253e3a4496d97ab2c764f3ccb89371125e58bccc952db981a46d46f099db16662f7496d8e949d2326fc8da8de1137a349c8368bdd1d214ea6cbb845f21f25a9cbe0845d2b1a44947ec993124e6485c83395af2f023bfc4d799db30825d54a31919731f64384978962109563034bf393e918d2436c64c91df0c7e18d4aca91b523c25a8c59994ed1ca6268cae69349209a37849d4963b17ba4e64316990d251a) (q (ReplayFast.packedGroup 6 0x353469295bb2196379c9b38de326d6646c6a499671a5e4fac68a8d0d1a165e9439e91b326f631cca09936f26d260ecae895b30df652d2be3d611135e5f1c90d89bf06f210149e698a520725cbcbf258a59fa253e4b0889c7243626fc1bc97c7279a211420282ef2bce43e47a0924d314a46b4a5b946d1e6e4e94938980f020626acc6b93072c625ecc39690431e5e3bbc94a8e8507363a5c1ce94f31ee146b64d79313118622f445993d723594e96a14820b1e5e4e94b779603289d486eb0895e71fa25eac4e390f91e822f74b5194ef321a2cccb4c906b21aa4294602940d1e1a41d4a108c99221226bcbf38c0d25965d9475f941121c263f4a5890db27ea431c72990cd249a58a48ab8c732f8e5f8cb388d5328324bbc90d95c523fe49c471294b728da081c1059677178a49ac93496ef1ab260ec98998d91a4a5cfcb4b93691a9a4dbc87a941327d6659c6a490f3219646fcbd2904f26c64dac6f494e721063e146f2902d2d5e43ba8dfd1b31f3559deb088fd12f565f1c90d92712cee0344a7c9429019a571471295e7138e43e47a08bdd2d4653bcc868b332d3241ac86a90a5180a503478690752842326488489af2fce303496597651d7e504487098fd2962436c9fa90c71ca64334926915718e65f8cb388d53283246fc103820b178a49ac93496ef30764c4cc6c8d252e7e4da49b7941327d6659ca2d83ad1e5e34fc8c78f851d0e40b4b5a903f1fe1516eb51906b29de3f44bd58bdd321a43548528c05281a3c3496597651d7e5044870967130764da49b7941327d6659c6a7907522125f8c6a9994f31fa52c486d93f52832271c17f82e7086a64b470d940b308a3a1aa10d6a52c21534e94494d2ac2326cc87c9156a9f33f449829804af3f353c7e890c7219a5eac5ee89c72d4637849be8e871f0a5e7ca7c5293a3ca26fa982c9c721f22664462880324e53f4687c8fd113664c14a48593faffe64fa7e8cfd12bce3d044d7929332965f648d997b929225844a1092ef2aca47fca2d92052ff240bc36388e92979508694997ab17ba26bca1090fb2922652c8ed95e71e825f64b5194ef2d322ccc83590d5214a455c63997e7181a3f44ba38de127fe26fcb5695b728b65dacb7496ed30824d2464c958728d243848928e53214657349aa8e95033a2f1ab56d2932bce3d04bec89af329646ccb0890432f562f74bdc91db2102508487d915718e65a8ca779699166641ac86a96ad214a3014a068f0d23a23034bf38bff322e3f6ca0b8ebf27d252c48e990db1fca4fd47e897471bc24ffc4d59609234a3bec78080cd2ffe530c082909d224a60c4a0794691332438445d912f1ca657349e3952aac2322c4b0851a5937e579c949994b2366410ca1090fb1e825f64b519699166641ac8ab91a523ea473483d51f5935e50848ab8c732d4653bcb4c8b3320d643548528c0d2b0e4384bd595b529225ee4ca591db2bce3d04bec96ad180a503478691d12fce2ffcc8b8fdb282e3afc9f494b123a6436c7f293f51fa25d1c6f08e53239a518c8d691f5208e3e84a3497e92b9a4494c01952ea39b394c4d78c732d4653bc86a90a5181a561c8708c9927fe26acb0489bf239a579c8d990432f562f748ed90812d5a3014a068f0d23a25f9c5ff99171fb6505c75f93e92962474c86d8fe527ea5d1c6f090771d025e5c92f902921da0dbcae6948f1e92479a92fc9bf080a356cbd5837d24be523ccb6988d2b9946962028493234a480ca255293935e50848ab8c73181a5f9cb5194ef2d322ccc83590d5214a2ffcc8b8fdb282e3f44af393ff135664cca2a91b320864a4cc9490e12b0e503cbd58bdd29e24274c1d905f27b25ffc5e38bc5337a589c00b819d2aca535c967984126923cac4e45929b2665bbc4d7942122ae31cc60697e727d252c48e996a329de5a64599906b21aa5ab48528c05281a3c348e88fe517fe645c7ed94171d7e5f8cb388d532bce51548d9904323b6436c9fa97471bc24ffc4de8d252f4a64a468a97ab1a5e2f746a790f5305657144df8d5b300a56ec8658de72d1a4ccc72990cd3156378c9b5991b1a926554b0291caad1b1efc4ce968cb05726bca10915718e63034bf393e92962474cb5194ef2d322ccc83590d52d5a4294602940d1e1a47447f297471bc2436c9fa8bff322e3f6ca0b8ebf2ce251548ed95e7236626f4bd28d2532525eac5ee8d151a5e346c94997e330564734cd589bf2faa394c64c95cd27e6479acd5d5e723665e9482191db27fe60148e68e2518e630344d797e727d252c48e996a329de5a6483590d52d5a4294602940d1e1a47447f28bff322e3f6ca0b8ebf2fc6354c6a790f52f562f74ba38de133563c048e5904f304a416c72993dcb3576014814849106de46928e5d02928ce5ffc0f6909d23953cae20e89bf300a0b8c7959028a5273f44adb946aae8f5d1c87c994aae8f441cadb97471e6642049ff89ab25265f1cb048100a5274a4c87c99ab26264ad48ab89b2b3575d1c94999ab21024c548a595b70c494ffe87c917d28a95ef687c93aaa36b46d4bde5075a36a41d2831d1b520c54e368da938c9fb33f648da93fe9d533f6475459799fb265e4ad74fc59f8a56ba986cfd9261a56bab46d68d2b5d52dea5b95aeb11b46d4c4651dba3b656ba8f3d1b523cd4a368da928ca9c346d4a7054559fb25152872d0e52b5d) (ReplayFast.packedGroup 6 0x291cb0889bd323e5bbca119125135652ac47a97cc9d8b3b148724f33b30e3cccb5159879fa2271c8ab896b12d243e4cc38f412f7244bc9ae57bd9fa2271c8ab89692c2226f4a84906121f22664bdc912f24e54b4696897bd13554b46b0889bd21f20144ced92d12061455e87c91571fa257144df89af0ce258444de98ef138e4184ac28f41227a2674c8f96ef284644944d592e920725292c77d1572b0a3f444e390f931de23047a0935ca2af56147e889c721f23d048ab89b32bce40acb518999261a24948b456a3ad4658444de99db166643e44d7915713665a648358f412bce40ac6398e2520c2647c9f990912b6e45d4a1189ab22fa40e475097caa2eb3f44bd58bdd2d4653bc606928d22ea64344d797e71806477478691d11fca4fd4bb28ebf2fc6506486a90a52c22349c86389c7137e3564c1a95651932561c7298fef337a63b487090cd2d6a60ec68a96711d0e4da46978d5326de353cca794131d266112848d7ab17ba5a8ca778c0d251a58444de99db21f226bc8ab8c73321a5f9c60191dd1e1a47447f28b3313665a6483597651d7e5f8c86a90a52ed6561c87096711aa63264b7793f322ea4fd4a0c8f4121223894693946b220e5f4c1048bc51ca660ec9b4936f28264faccb38d4f21ea5e7c8be90392f9662c4906932d312226faac2d0f91e67456c8185987a2b6661ab08d0f92c223cccaca8fd1138e3d04ac284052b3e4a4ac24c9bf309250a2ac2cfd1260a26bc606958527e658447998fd12f563d044e399db22ae26ccaf3924d2b2a487c3d987c1276e2f74b5194ef251a31cc8ba990d2fce300c8ee8f0d23a23f949fa8b332d3241acbb28ebf2fc6506486a90a523ca356c4df9745218e394c86696d31c4a4c14b148de126926104a7c95671932561c8709671337e354cc1d9355329e4da4743936f1c3a386ca09897112ea109448093eb32ce5004bcf8d3f2d163dfc69290d3009656cc83090e5294d559eb088f331fa23d044e395951366579c8f28d5b137e5a6472999db2da637849a4984129f25dac91795252852559c8d9977728ad559e4d9966f1fa25eac5ee96a329de4a34639990d1806477478691d11fca2ccc83597651d7e5f8c8ba93f5218e433471289c72c5253e482197a5205234640f697ff2362559c8da940f21c259c4cdf995b331e0664cb3992b2d165002ac2d6111e663f447a089c72b2a26bc8ab89b32bce47946ad89bf181a394cb69930529f246bca29902b20865e94ac2966f2ed648bc8ff84ab2b6e50a481493f328ae617c11495670d9647ec9bb96c11da6534c4d55585b3b62ccc9f98c732d4653bc7e897ab17ba6434bf38c0323ba3c348e889b32d3241acbb28ebf21aa4294ac390e12ce232649468fe52fc645d49fa90c7219a38944e38f332c5237849a49841337e60ec9aa93691d0e4dbca708e1d1c365614a098d25084a4facc8f82eb32ce111ca008f952c0a5a2cb599029033244a2cdfcbc7178a66fc0d0995aae8b584479995951fa2271cba28f412842514c81594f92676493491b885133b62ccc98293fb22fa5e5c4d59157136647fc7df90612dde01443a89125330243928ffd66f27a95086b088f332b2a3f447a089c72e8a4934ad0915b27f55846ced8fd1138e5844af3942123fe43e44629979330e45348ad92a128d147fe4d791ff243a4b3a8ffd1ff22fa43e484f51ffa3fe5f1c7e890c71ca64334a1096112d32579c59989ab1f8e34947df91b323861fe4a29945f291a5c7cc7396a924e24dec6ad90f91f3549c64df90f91f355aa606b96a924e13f1e83096ef24e2082cbbd4fbf993226bcbf396a329de3f44bd5906b181a5d94a0890e12f4a34547df8fc7138e58a46f090c71ca643345ee990d21aa4294602940d1e1a41d488492cb1d7e5f8cb388d5331fa52c486d93f528323494a948d2f1a9e43d4b57932527d6413ccaa936321e64beab57d0431f7e3f1c7e889c72c5237848638e53219a26bca7c96af2ffe40a4a908d4921e6432c6f393671bc64dacc8d8d5b25de615cae292051c4a3a1c70e8e1b2b0a23f44b88975208e5512a90d605137e57149f99520a3ff3f444e397c72c5237848638e53219a5eac5ee96a329de643459996112d3241ac86a90a5180a503478690752842326488489af2fce303496597651d7e5f8ca0890e12ce2354cc7e94b121b64fd4a0c95e729f241dc8ff903930e256a44df8d5b1356653cb8e927120c25aa4692937b1f8e3efcbd295291a2a34bc6a795bb2196379c9b38de326d6646c6a499552c0a4fac81497ff26494dee7e897ab17ba5a8ca77990d16665844b4c906b21aa4294602940d1e1a41d4a108c99221226bcbf38c0d25965d9475f97e328224384b388d53329e26ac4e396291bc263f4a5890db27ea5064af394f923664dec63993d91a9e4df4add90cb1bce4d9c6f1936b323635249f18d411a7e581415a82ad20524a24bff92a928864274a05804d27d62f1c5e2904f033a18244e4903726a54f66af391b32d4653bc7e897ab20d65d94a0890e117ba271ccb38d2f27d6345499294131a1a342c9ec936f0e7a4da4c1d95d12b66634437d94b51f2653eab8ecfd12f562f74b5194ef321a43548528c05281a3c3483a910925965d9475f97e328224384b388d531ab6653c4df89c72c5263f4a5890db27ea579ca7c942901b20dbcb02971d26b2))) (q (ReplayFast.packedGroup 5 0x676c59994ed179e2f94602983d1e1a4744c8c97e3217e4fd4c1a8d5b30865a747ca89c7260a042ca4b98052d6660248148d5132765ffcca79365219264dc9b78fdb282a504ca0893eb21c2346cb38996724f254dca0051af935e5ef4606927325a25494ab4922f29b6564c72993ab1a4a60d46ad97ab17ba676c59991af2b125d8ca2984ab2332593c94289c7260a53b4c02990d251a6494c7e910920d652c486a90a523be3014c1e93f51e1a441c840917d257e47fc8d993d52d1a26ac89e89b318e224d49b8969d1f2a088c8e8915f28862fd4c8c88612d16418c857969aa20f43e49fd54dba9b6441a98dd7bd138e124cbb596a52cde4c6cc9980eb1e7a44349f98f58a7575ef44d790f922ae4eacc0296ef2b264184917991f138e610c24993612332488481491af276e4fec7578ec4b23f5ef44d799db275648bcc02991f20c23e94bfe89b32a3a66649db9922affb43e4bde89af24e6303496899db2c524eacc0297fd2dde0bacc8f906127e65eac5ee8b332b825d4c9fd8ea9135642048ad8de100a209c4c92989b21ca0aa4aca8f251eae5b4cae790292aae64fc8294fa5a4e643e460689af2f7a676c9d5922f300a564c83098351ab65eac8d794532b125d8c8cc8fa513665704ba993fb23b23aa44d596d327aa410c028948f3122463494380791fb13e96bde90f92756564c8d7919923fe4fea939d0f9137a49cc830991f1f4a26fca1195c113553e964d798352f7949ce4de93ab935e5ef487c9835137e4eac4d5827100a249cc1758fa51d523e827d2c9af21f25ef4ac9949126724eac4d5994b210260d44df97ab2b7e3e947d489b32cde5a94bb59349308256dca92913f211a518c989919301d641dc22791b1289252bc7798e7f309d49ce4d7867124e53e867d0946b138d3e864d790f92f7a4eac4d58051306a26fc13889991f4264748c9829b2b2644ba7d0d0f913323e84b2198cea25f5ef487c89af275626acca5915b257e60d44df9313118244bcc8e93d73186542474097972b4151ae87c9157135e5ef49d589ab00a260d44df827129224ce4ca590812f56610c249985928d6498476d95b72b6a564c1759199245e55a41be9849323a507c8c2907725556126bde90f92b265244bd5862d30921aacc265849af7a26bc87c93ab13565244ca592bf306a26ccaf398492fb2532c93a5273a1f25244ca592bf2f5623044d1862d24e63c1cbec86ab319d524687c9490aea743e495f975329313cce8638e5321994b468ab8c9aaf7b26d48abd0f922ae5ef496895951e66456ca29938728ad3cce7998fd11e82271c89e8fd12b8a26fc4d78671138e455cbde899d330e) (q (ReplayFast.packedGroup 4 0x474c5e790a530764424602983d26da64dc7868fdb23a2505cc8c94112fc664ec8708e872ce2387470d8d5311fa106c211994f2b3264b4cc7940b339548be4d790f92f7a48bca6d93ab1a4a676c59998352f5655a48d7952513665a94ccc9841276e59bc98d980528aa49ccbde89af181a4b44b148c73217e2f744d9969929da4a3488493f5321a579c6f08d5b22b646ccb46992520865e94712906b2052435485281ed2ffe3014c1e946721be3c34799936d326e47447ed9919282e5044870938d26ca5382b37d2732f7a43e44d9966f2bce48bcac988c53296200c98291b328d24664821912506fa530aa92d7bd135e49cc87c91af2a4a55a4adb922f29b6378472993172b824feca488fed339226ac84091db2c4a618487886a91636610cbbd922122ae200ca345157a1f24b4460691572f7a26bc93999db30825244ce490f12f562f7498b90dd16661aa458d94ed179e2f94602983d1e1a4744c8c98fd2962474c88486ad0d421834adb95c113563fb4c308f4d23ee4ce49fd91db22b65d4cadf95252ad237849178e53306a356cc0299251fb264ec931985927e63a2cb1c97f9252e573497c94b5244e40ec3d989c91f8a5ac48725297a4e626bcbde92972da65d74b2a8f72b08726bc93997bd181a4b44bd58bdd21ba63f4a5891d32212) (ReplayFast.packedGroup 2 0x17bd135e43e4c1a89bea1f343e493997bd135e30349688e5327563494ced98351ab65eac5ee8b3329b637849179319210a5dacc4e97d3138e431c9829349308226cc638918d2c52433498b95c12ea64fec86e96d322b663f4c028e25324a52c499d94ef20d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000200000000110002100000000120220000000000001100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000200000000110002100000000120220000000000001100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000200000000110002100000000120220000000000001100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 113, 117, 125, 128, 164, 169, 184, 188, 225, 252] 0x1000000200000000110002100000000120220000000000001100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 58 ≠ false
    have hv : Q7.OrbitH7.ext p d 58 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 82 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 17 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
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
    exact (j2.mp hpred)
