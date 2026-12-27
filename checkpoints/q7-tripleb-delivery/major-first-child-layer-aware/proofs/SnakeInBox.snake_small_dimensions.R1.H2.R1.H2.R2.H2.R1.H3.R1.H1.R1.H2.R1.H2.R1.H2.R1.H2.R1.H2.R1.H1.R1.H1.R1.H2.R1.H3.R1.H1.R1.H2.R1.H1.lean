import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xfbdf03de)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1656c3298)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12fe5827a)) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1942a835) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x111e1c436)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xea1b432845) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x146685508)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1422644b889) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x107607262)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x17a6ed2a4)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x13b66f280)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11fe38270)) (leaf 0x118a2f)) (.fork (leaf 0xf21a432829) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1488e0)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xed5d3254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 21 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 51 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 36 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 27 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 42 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 24 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 39 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 31 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x101dfc260)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x14f8ee)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x13666527e)) (leaf 0x1e635c69853)) (.fork (leaf 0x18628c41803) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x117e2826c)) (leaf 0x17a2ec5683d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3946a8c5))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x14ce92522)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e88d) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x10d613266)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1887092ac)) (leaf 0xea1941a825))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x14167b4f4)) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x16228448889) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13b846)) (leaf 0x1ce35c63847)) (.fork (leaf 0x10616d) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x15e6b5568)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227448821) (leaf 0xf4de2258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 23 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 38 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 29 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 44 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 26 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 41 4 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xfedf63ea)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1696cb29a)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13365f4bc)) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x114e22442)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2ec4f89b))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x14968b514)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1762744d88b) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x10a60d264)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1816fb2a8)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x13de744e6)) (leaf 0x1f23646b859)) (.fork (leaf 0x13e23c4580f) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x13a844)) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x15a6ad292)) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x14227c4e821) (leaf 0xf0dda256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 22 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(prev h 28 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 43 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 25 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 40 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 48 5 (by decide))⟩,(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x103e003fe)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x173ee02a0)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1386694d0)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623445883) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x11be3026e)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a433865) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x150e9a28c)) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4d897) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10fe18268)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x2b5)) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x144681286)) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2744c895) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x13c8c8)) (leaf 0x1d236464889)) (.fork (leaf 0x1e61d439863) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x161ebc296)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xf8dea25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 23 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 55 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 38 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 30 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 27 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(start h 2 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 42 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x12f82e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x14d8ea)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x13e84c)) (leaf 0x1c234466851)) (.fork (leaf 0x106a0b) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x113e2043e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x148689510)) (leaf 0x1ea3b472865)) (.fork (leaf 0x13e2744d893) (leaf 0xe2dbe37a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10960b264)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17def42a6)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x141852)) (leaf 0x1b235c6a899)) (.fork (leaf 0x10e18d) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x121e3c272)) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21b435865) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x157ea8290)) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e899) (leaf 0xeedd63aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(prev h 28 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 43 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 25 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 32 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 47 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x102dfe3fa)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xb215422815) (leaf 0x150870)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1376674cc)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1378be)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1d239c728e3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1468dc)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x10e615266)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x18bf102ae)) (leaf 0xde1ac1782b))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x14267d4f8)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12964b276)) (leaf 0x1b232462889)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x14b8e6)) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12d8aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 23 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 38 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 26 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 41 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 34 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xffdf83ee)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xb615429843) (leaf 0x16bed029c)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1346614c0)) (leaf 0x1e6354698c3)) (.fork (leaf 0x14622c41803) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1368bc)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce19c31847) (leaf 0x17a2ec568ab))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x14be9028a)) (leaf 0x1ee3a473867)) (.fork (leaf 0x1422744d895) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1338b6)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1857032aa)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x142854)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a224447889) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x125643484)) (leaf 0x1ca35462845)) (.fork (leaf 0x1da1b43584d) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x15d6b3294)) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1c22844e899) (leaf 0x12c828))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 22 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 44 4 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 33 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 49 4 (by decide))⟩,(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x105e04262)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1776e72a2)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a66d280)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x11de34270)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xf21a433829) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x15369f28e)) (leaf 0x1f23a472869)) (.fork (leaf 0x17e2844f81f) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x110e1a432)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x2bd)) (leaf 0xf61cc2d853))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x145683504)) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x12d653278)) (leaf 0x1a23346584d)) (.fork (leaf 0xea1cc2a835) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14c868)) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xfadee25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 56 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 39 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 31 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 46 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 27 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(start h 6 (by decide))⟩,(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 42 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 35 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xfcdf225c)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0xc214427849) (leaf 0x165ec4298)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x130e5a27a)) (leaf 0x1a233464851)) (.fork (leaf 0xee1cc33837) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x11361f26a)) (leaf 0x1762cc5589b)) (.fork (leaf 0x1ca1d432845) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1448d8)) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1328b4)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x153876)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13be70280)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2744680d) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1398c2)) (leaf 0x1c631c61883)) (.fork (leaf 0xf61ac3182b) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x156ea6290)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xee5d5254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 21 7 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 36 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 28 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 39 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 47 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1025fd3f8)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x16fed829e)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x136e664ca)) (leaf 0x1b23544a855)) (.fork (leaf 0x15224444809) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x118e2a26c)) (leaf 0x17a2d45689d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1b235c6a8d3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x14d693524)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x10de14266)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x15787e)) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x141e7c4f6)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x128649276)) (leaf 0x1a232463889)) (.fork (leaf 0xde1ac3382f) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x15eeb656a)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844e821) (leaf 0xf5de4258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 23 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 38 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 29 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 44 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 26 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 41 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 34 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 49 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xff5f73ec)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x14e86c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x133e604be)) (leaf 0x1ae35469893)) (.fork (leaf 0x20220438861) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x115623444)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1de39c578a7))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x149e8c516)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17627c4d893) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x10ae0e264)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1558fa)) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13ee76282)) (leaf 0x1c23746689d)) (.fork (leaf 0x12223c46889) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x124e42274)) (leaf 0x1ca354668c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x15b6af292)) (leaf 0x2023c4748d1)) (.fork (leaf 0x1c22844f891) (leaf 0xf1ddc256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 22 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 28 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 43 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 25 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 40 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 33 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 48 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1318b2)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x176ee62a2)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1408d0)) (leaf 0x1ee3646b897)) (.fork (leaf 0x15a2744688b) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x138840)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21c434867) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0x1478de)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e2844f88f) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x110619430)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2b9)) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x144e82502)) (leaf 0x1e6394718c3)) (.fork (leaf 0x16a2744a815) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x12c651278)) (leaf 0x3943a86d0ce19832c4504a)) (.fork (leaf 0x1e61dc39863) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1626bd296)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x12e82c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 56 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 46 1 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 27 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(start h 4 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 42 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 35 4 (by decide))⟩,(low h 101 [102, 103, 109, 117, 69, 37] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xfe5f525e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x168eca29a)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x132e5e27c)) (leaf 0x1e234466851)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x114621440)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ce1a433863) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x148e8a512)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17627c4e89b) (leaf 0xe35bf37c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x109e0c264)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x154878)) (leaf 0x7e0bc0f80f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13d673282)) (leaf 0x1c23646b859)) (.fork (leaf 0x15e27c4888f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x122e3e272)) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21b43582d) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x1498e2)) (leaf 0x1e23bc738af)) (.fork (leaf 0x1822844f89d) (leaf 0x12b8a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 22 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 37 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(prev h 28 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 43 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 25 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 40 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 32 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1035ff3fc)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x172ede2a0)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x137e684ce)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1922a444809) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11ae2e26e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xd219c32849) (leaf 0x1ee3cc738e3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x14fe9828c)) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x134838)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x18ff1862e)) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x142e7e4fa)) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x12a64d276)) (leaf 0x1b234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x1616bb296)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xf7de825a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 23 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 38 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 30 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 41 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 34 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x130830)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xb615429813) (leaf 0x16ced229c)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x134e624c2)) (leaf 0x1e635c698c3)) (.fork (leaf 0x14624c41803) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x11762726c)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce19c23827) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x14c691520)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744d895) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x10ce12266)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x15687c)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x140e7a284)) (leaf 0x1fa3746689d)) (.fork (leaf 0x16224446889) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x126645274)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1da1b42682d) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0x15deb4566)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844e891) (leaf 0xf3de0258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 29 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 44 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 41 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 33 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 49 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x106605262)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x152874)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13ae6e280)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2744888d) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x11ee36270)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1d21a433849) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1546a128e)) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4781f) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x11161b434)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x63e)) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x145e84506)) (leaf 0x1da394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x13d84a)) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21d42a835) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x164ec2298)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0xfb5ef3dc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 24 5 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 39 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 31 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 46 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 27 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(finish h)⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 42 6 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 51 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xfc5f13e0)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1656c3584)) (leaf 0x1ee3cc6b877))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13065927a)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x13583a)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xda19422825) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x144858)) (leaf 0x1ca38c52865)) (.fork (leaf 0x1422644a889) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x132834)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17aeee2a4)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13b66f4dc)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15a2744680d) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x139842)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1566a5290)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xeddd4254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 21 6 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 51 6 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 36 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 39 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 47 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1025fd260)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x16f6d729e)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x136e6627e)) (leaf 0x1ea3646a895)) (.fork (leaf 0x13224444809) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x11862926c)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x14d69328a)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x10d613424)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x188f0a2ac)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x141e7c284)) (leaf 0x10e1dd)) (.fork (leaf 0x1a228448889) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13b8c6)) (leaf 0x19231c62889)) (.fork (leaf 0xde1ac3384f) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15eeb6294)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844e821) (leaf 0xf55e3258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 23 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 38 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 29 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 44 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 26 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 41 5 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 49 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xff5f725e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1696cb594)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x133e6027c)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021f43d86d) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x11562326a)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xee19c31847) (leaf 0x1da394568a5))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x149e8c288)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d81b) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x10a60d418)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x181efc2a8)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x13e675282)) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e27c4780f) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13a8c4)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x15aeae292)) (leaf 0x1181ef)) (.fork (leaf 0x1822844f891) (leaf 0xf15db256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 22 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 52 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 28 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 43 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 25 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 48 6 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x131832)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x151872)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x140850)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x11c63126e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21a433849) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x14785e)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e2844f897) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x110619268)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2b7)) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x144e82286)) (leaf 0x1ce39471863)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x12be50278)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x161ebc576)) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2b452825) (leaf 0xf95eb25a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 30 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 27 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(start h 3 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 42 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(inc h 35 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x12f8ae)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x1686c929a)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x13e8cc)) (leaf 0x1e234466891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11462126a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xd219c31847) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x148e8a288)) (leaf 0x1ea39452865)) (.fork (leaf 0x13e2744d88b) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10960b414)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e6f52a6)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1418d2)) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2444788b) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12263d272)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21b43584d) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x149862)) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e891) (leaf 0x12b826))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 52 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 28 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 43 5 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 25 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 32 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1035ff260)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1508f0)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x137e6827e)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x11a62d26e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21a433865) (leaf 0x1ea3cc728e3))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x14f69728c)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x10e615428)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x18c7112ae)) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x142e7e284)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744a893) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x129e4c276)) (leaf 0x1d232462889)) (.fork (leaf 0xde19c2782f) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x160eba296)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xf75e725a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 23 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 38 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 30 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 45 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 26 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 41 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 34 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 50 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1005f93f0)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x16c6d129c)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x134e6227c)) (leaf 0x1e635469893)) (.fork (leaf 0x18622c41803) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x116e2626c)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc33847) (leaf 0x17e2ec578ab))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x14c69128a)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4a88d) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10c611266)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x185703604)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1428d4)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14224446889) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x125e44274)) (leaf 0x1ce324638c3)) (.fork (leaf 0xda1942682d) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0xa21342280d) (leaf 0x15deb4294)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x12c8a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 22 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 29 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 44 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 26 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 33 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 49 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x105e04406)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1776e75cc)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13a66d4d8)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15a2744888d) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x11e635270)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d21e434867) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x153ea028e)) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11161b268)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x2bf)) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x145e84286)) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x12de54278)) (leaf 0x19a32c6284d)) (.fork (leaf 0x1ea1d439835) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x14c8e8)) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0xfb5ef25c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 24 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 39 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 31 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 46 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 27 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(start h 7 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 42 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 35 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xfcdf23e2)) (leaf 0x1171a7)) (.fork (.fork (leaf 0xe214427849) (leaf 0x165ec4586)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13165b27a)) (leaf 0x1c234466891)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x113e2026a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ca19422825) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x148689288)) (leaf 0x1ea3a472865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x108e0a264)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1538f6)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13be704de)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12163b272)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1576a7290)) (leaf 0x1da394668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xee5d53a8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 18 1 5 (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 51 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 36 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 28 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 43 4 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 25 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 39 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 32 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 47 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x102dfe260)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1706d929e)) (leaf 0x6d05a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x13766727e)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19224444809) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x13783e)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x14685c)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x10de14426)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1578fe)) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14267d284)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x128e4a276)) (leaf 0x1b232463889)) (.fork (leaf 0xde1ac2782f) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14b866)) (leaf 0x1f23d4798e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12d82a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 23 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 44 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 38 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 26 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 41 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 34 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xffdf825e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x14e8ec)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13466127c)) (leaf 0x1ae35469853)) (.fork (leaf 0x12622c41803) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x13683c)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xce18c23827) (leaf 0x1622bc568ab))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1458da)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17627c4d88b) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x10ae0e41a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x184f022aa)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x13f677282)) (leaf 0x1ba3546689d)) (.fork (leaf 0x14224447889) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x125643274)) (leaf 0x1ca33462845)) (.fork (leaf 0xda1ac2682d) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x14a864)) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1822844e899) (leaf 0xf25dd256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 22 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 25 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 40 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 33 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x105603262)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x176ee65ca)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x139e6c280)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19a2744688b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1388c0)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xf21a433849) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x152e9e28e)) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2fc5089f) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x110e1a268)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x2bb)) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x145683286)) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x12ce52278)) (leaf 0x10d1cb)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1626bd578)) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12e8ac))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 56 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 39 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 46 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 27 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(start h 5 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 42 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 35 5 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 50 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xfedf625e)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe214427811) (leaf 0x168eca592)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13365f27c)) (leaf 0x1a233448851)) (.fork (leaf 0xfe1ec3585b) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x114e2226a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xee1a433847) (leaf 0x17a2ec4e89b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x14968b288)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x109e0c416)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1548f8)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x13de74282)) (leaf 0x1b235c64859)) (.fork (leaf 0x15e27c4788b) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12363f272)) (leaf 0x1aa334648c5)) (.fork (leaf 0xda1ac3284d) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x159eac292)) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f89d) (leaf 0xf05d9256))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 22 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 52 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 37 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 28 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 43 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 25 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 32 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 48 4 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x103e00260)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1736df2a0)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x13866927e)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x11e23445883) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11b62f26e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd219c32829) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x15069928c)) (leaf 0x1d239c728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1348b8)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x2b3)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x143856)) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2744c895) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x13c848)) (leaf 0x1d234464889)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1616bb574)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xf85e925a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 23 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 55 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 38 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 30 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(start h 1 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 50 5 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1308b0)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x14f86e)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13f8ce)) (leaf 0x1e635c69893)) (.fork (leaf 0x18624c41803) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x11762744c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14ce9228a)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744d88d) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x10ce12422)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1568fc)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x14167b284)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a224446889) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x126e46274)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x19a1442680d) (leaf 0x15e6b5294)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844e891) (leaf 0xf45e1258))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 29 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 44 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 26 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 41 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 33 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 49 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x106e06262)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1528f4)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x13ae6e4da)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44888d) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11f637270)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d21a433829) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x148860)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x111e1c268)) (leaf 0x1722d44c839)) (.fork (leaf 0x1ca1a432845) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x146685286)) (leaf 0x1da39471865)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12f65727a)) (leaf 0x1da3346584d)) (.fork (leaf 0xfa1d42a835) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x164ec2582)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xfbdf025c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 24 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 39 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 31 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 27 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 42 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 36 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 51 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb9c3154c19980618aa60bc6170caa026260ac06906fe185a609c95712d530464df8b57138130365248c0c981f188c17381f096b72d6c5294c0d96b62942605c5ab0b5218e2604c5a10c512cce3108b33166e140a603c615093e0e341d44b2b8c422cac5968502964718642158b23085130161c483669807186c1738bda980327e415889fa96b729345ad8a4e97ff11d42398b3e97f3147c5fc4bf597ea18525fec615093e0e341d34bfb8622189a5fcc51d167d2fde08b861a97eb0e9c34683a497e713843144bf18c3210a434b842697df14fc353853897db21b40b8886e97d713542f5858e96632cc43124be98c462f9c33b81f097cf07d43114be588de18b25f1cb5b06152f8630d80cb05ca2e0a5efc537165e14f25eec0cb053d2f6e088861a97b315e42bd8b3e97af17f43164bd5875618525e9c54517a52cc6598852d17a715245a14bd1875e18525e7c06702b12f3630d84490d2a111a5e5c5110a2a2cfa5e4c1630cca057a598c6250a522cc42964bc7843a086459e4bc583f608045a04bc394da29f25c2cb85119d2f065c288cc977f2e144654bbd970a23225ddcb85118d2d965b287e497732d943f14bb796ca1f825dacb650fbd2ece5b287dc96e32dc43eb4bb196e21f525d7cb710fa52eb65b887d097572dc43e74b6396c61ee25d4cb630f6d2e9e5b187b4974b2d8c3d94ba396c61ec25d0cb6f0ea92e7e5b78752973b2dbc3a84b9b96de1d3a5cccb7b0e652dd65ba8722972f2dd43904b7796ee1c525b5cb770e252dfe3828b7f16d61bda5cacb7f0de52e4e30984049723183c1a34b8f8c1a06ca5c6c3d307aa18e25c5c4d10b5a13ca5c4c0990c2d2e1e47084e111c52e164618b4b11892e0e086861a961318840f08aa303d12d9e395872d16c30dd41bb861d00c218925b1c7ad16921eba5b8c7cb0f9a2db65b68403019e18a25b6c0cd0c352da63dd865f0f792d963ec8b510fb52dce1c9861e960f1e04042878297032e043c987810f062de45c08b7d16de1e4c58387450eaa1d9c5c087950ede1dea5bcc7590cb21d6a583c7830f021cec32b873c97032e045838b6f0eae2df43a48b790e722dd43948b7316ca2da45b68b7116c62d8453d8a790d712d865b086c696c72d8c36a4b7196e21b7a5b6cb6d0dd92da65b486fc96cb2d943864b7396e61c6a583cb6f16fa2dec5ba8b770ed61db43ac875b0eaa1d143a3873b0e7a1cd43918715160e2dac5b386f50dee1bc43728b090dc52c1e38286ff0e02022c5834b818ede1dfa5bfcb7f0dc22d143714b7f96ce1b92583c3bb0c2d2dbe3a58b4f0e992df65bd8b790e6d2dee5bd8b7d16de2dac5b387070e121c0437a86f70de21b9458386e296fb2ddc38b4b7b96ea1c925bccb7916ee2dcc38c4b7996ea1c9a5bbc70f169a1c425bac71d168e1c7a5b9cb6516de1c2a5b2cb6916ca1bea5b4cb6d16d21baa5b6cb7116da1b725b8cb7116e629e453b86b696e72d843624b7196c61b4a5b7cb6516d61be25b2cb6916ca1ba25b4cb6d16d21b6a5b6cb6d16de29dc53a86b496df2d843614b6d96c61b425b5cb6516ce1b9a5b2cb6916ca1b625b4cb6916d629d453986b296d72d843604b6996c61b3a5b3cb650dae2d9c5b48a7114de1aba5b4cb610d792d9e5b186ca96cb2d945b38a7314e21ac25b3cb610d7d2d963668b638c221b225b0c60d0d752d7e004868300152d76004868100152d6e004867f00152d66004867d00152d5e004867b00152d56004867300152d4e0028649000d2d460028647000d2d3e0028645000d2d360028643000d2d2e000864100052d26000863f00052d1e000863d00052d16000863b00052d0e309860f0c692d06308860d0c652cfe30786130c612cf630686110c5d2cee2ea800a967313c40034b3789de001a59ac4ed000d2cce2758006966313a40034b2f89ce001a596c4e5000d2cae2718006965313140014b27881a001a592c40b000d2c8e204800696430e140034b1f8706001a58ec381000d2c6e1b2800696330d8c0034b1786c2001a58ac35f000d2c4e1ae800696230d6c0034b0f86b2001a586c357000d2c2e1aa800696130cc40014b07865e000a582c007065a0012581c00706560012580c0070652001257fc007064e001257ec007064a001257dc0070646001257cc0030642000257bc003063e000257ac003063a0002579c00306360002578c00306320002577c003062e0002576c009062a002a575c31300112ba60ea800495cf074c0024ae583a20012571c1cf00092b860e6800495bf072c0024add8392001256dc1c700092b660e2800495af070c0024ad5833a0002569c19b00012b460cc8000959f065c0004acd83260022565c0db00092b2606c8004958f035c0024ac581aa0012561c0d300092b060688004957f029c0004abd80f2001255dc07700092ae603a8004956f01cc0024ab580e20012559c06f00092ac60368004955f01ac0024aad80b20002555c05700012aa602a8004954f014c0024aa580a20012551c04f00092a860268004953f012c0024a9d8092001254dc04700092a660228004952f00940004a9580460002549c02100012a46002801f000d2a3e002801d000d2a36002801b000d2a2e0028019000d2a260028017000d2a1e0028015000d2a16000801300052a0e000801100052a06000800f000529fe000800d0005) (ReplayFast.packedGroup 6 0x35f6224861a9af70a7c3144b5596aa130a6bcc4310c3135de11a86249aeb2d2c2634d738b3a18a26b8c5a50c5135be2cf86289adb166c3144d6b8b4618a26b4c2530c4d359e1d386149acb0e9430a4d63875218526b0c48d0c3d357e244861e9abb2d3c1c34d5b8a5618926accb4b033d355e5ab856a9aab052430e4d53969202a26a8c1470c39353e11b86249a9b08e43124d4b847a18926a4c23b0c49351e0f086209a8b2d140134d438226186a6a0cb5303ad34fe15086289a7b0aa43144d3b854e18a269cc2a50c5134de5a880dc9a6b2d641764d33821e186a698c1070c3134be08186189a5b041430c4d2b858e18aa5c9cb6d172534a65a483e69a4f2d540ca4d25828a1872691c14f0c3934860a6861c9a3f052c30e4d1d83d2188268dc1e70c4134660f186209a2f10b430c4d15884e1862689c42f0c31344628186209a1f10a430c4b5d96ba1822686c1f70c45342e0f786229a13177c3164d078bc618b25afcb5f0c1534162ed862c9a07123c30f4d018bca18b267fc5e10c5933f62ee862c99f7025c30b4cf9812a185a67bc3c30c2d33d65a3836699e70f1c30b4cf1877e185a677c3c50c2d2de61e0861696eb122c30f4cb9890e187a66cc2b3056e18da5d3cba70c2a33643d0876f0f2e1e643d183d10f061e1c3ba8cb90eb22dcc3ad4cd999b22dd43c187810ede1dd45bc8cb899db260c61e898499d7187c244869b09192a7e30f849f153d33a607f861899cf01fc03e8b3c99cb186c07680c51705338e30a8341180d338640e844f103d337e1388b3c99bb0b1c3154cb7996e1c0a5bacb750f1532ae6558a4299b732ac5204cd996ea1e325b3cb670e5d327e64f873e98d705a40b38621168206ac63581e899af18740a58661029d335626a852e99a724cc101893499a321b423d886e999f260c2a58984999b114c09a8b4319972d4c5a04cc991522dec4534cc790f621f4436886f10c219c442c4cc583ca1882661c4b5090d330624d8488997f0ba43114cbd82c205641538ab318cd32ee08a861a96ff188c1328c88960f151c2a1863896df05940b04b7d8c0e0d225bdc61f16f6064425c861a96f712f430b4b118c422c4458c85029703091c2a58624973f07cc3114ba1854618a25b1cb4506652dc605d83f30c312d961f6847696d324cc1098934996b32d45b48b6516e22ea43e48b6317422e7c5c08b7b16fa2dbc3d487970f561d643b78b070eb61e6439683990c292c1e3998747160e1d6c3ac87990f2e1cec39e80810762185a583c7550e861d4c3b4877b160e1e3a5cfcb9f0ec61dbc3bc4ba18ede2e843bd879117021eaa5b4cca70fe532d64038805196a1fd45b487f6996b2ea43e28bb117722dde65387f097532ea45bb8b750f2232d45d0877c96ef1e9c5ba878b0f021e0c3d287990cb61e5a5baccb50ede1de265ccb9d0ebd32d65ce8b9f0ec92e765ce8cb519722dd45bb8cb716fd32e65b38730996b327c3a04cb78c4632dc65a86170e020d4c37f4cb78c361c0402186fe996b1bfc6288700996722d45aa88b6996323bc5a988f0995f189c65786171366099c4da4caf936615a44da4cad995a285c2e48a14995b18846568a150b96285a656c619142a0b7450b4cab947e320451e4b9994ba2d7452f4ca994ca2d7c5334ba1973e1da45d08c9f16fa1d125cfcb9f19522d9c5cc4ca9993e1d0a5b3cb670c29329e3f38ca70fce187c20b87e8994f18643f480eb0c552e1e31188e311c22e1c0e08628994b18742f68ca387e211da650c0c10236045264fc73b182a1cf264ec7970f320f841ed8b4299370cd41d34ac38c360434561811099330cec2184c9787160cd41994c958a360dac1b34c9387120e2c59f4c9193f20ad44fd4c8f8b261a842ca4c8d8a4e1892645c0c318b532263118bc5168200d45f44c8788561862642c03b03dd320e20b861e990317dc2f7861d05f618b258ec61707822c7463fc3cb168531ae310816502ce05ac5a0821518d618da63ec13702722cf263dc5eb0ada179263cc4a1030a186263bcad9168131d616582d30c6d31ce1d6861498e3194c0a64c6f8c32038c30c80b302360412636c1670166053a635c6210596085c0f44c698272016a633c2ad055e2d02632c2cd05aa18da631c62303e607dc32785690c2d3186282850f16852c7630b83c1163a0efa62fcbc503c53176294862498b7059c0b04ac582b2057c5628c5982d22d0262bc3dd07be18e262ac5af0b5616a42d68b4307ae0f6431c4c5393f216c44fd4c518082188a627c86d02ea21ba626c3e307ca18e2625c36b074d312622d84590c71311e30d8623181e0b9c60181ef021a2b6460ccac316812a7e30f841308e61222621c5fd17c218a254ac0290c2a2a5430c8c431877187c24f8c3a988718ac30d8c4315462a4c6074a95952a2a4c54f8c43184e185c32a809898872a4c54b8aa10052186462186150c3e127c61d8c190c45311630f84b308de1232621c6170c4e09943114c418c520b8c1634c3f893e122261ec5530a9e2d0a61dc61f08220e3425a848a98730c0411a4c378cc6044a61ac38d091930ce5fc85da986307c43114c2f904620e2616c86d02da21ba615c5fd0a3a137c614c5410d1614ea613c09b0c2d309630f84110921308e29786249843104c60fc3eb07cd30765148b591455306e26f859a9833186c60c86630226)) (q (ReplayFast.packedGroup 6 0x1882733c55b0c4939960158d449cc715b46844e6184122d0272fc44b168539764f689fc9cb72074097881e9cb333844058da097631dbc5d84e57927a395648989269ca7207422b881e9ca327e42de89fa9c9f2074091881e974318a45d086771a7539362a483790a79392e4ed89ec9c9321144264e4798462c8462e4e45903a114440f4e4391a2135c4694e418bfa0c1c3144d299a522cfa71fc12d1a6938f64bd898e9afb2c6c5878d7c9c77234471288d29c7306fc6ac4b139a1e2c4c6894e3793be27c45004e3597022d02719c84d10c133d61b48cf4964b163c59285969c6333cc3458b789c5f0cf41e58c729c5b189426a85f518b938ae1bd8cf4962b18542ab83410c2a0dcc2528d669c43127c7104b1996322c546b14e2982a6055c5c14e27893638542494e2589b206c43124e2382ba198c0af4b63967e38645b14e218822124a709c4751c2a384c5ff4e1f883a32e270eccb90d32358270dc33716c5386620d8419167d385e0738b3c9c2b10542098b3e9c270ce45b14e11818e354a707c413183d38362b78571167d382e59e8c7d18d938262d685af1685381e0718619190630fa702c61b1bfa2f826ffc2f11bfd380e5b086149c032dec6b04bdb8c32047c0168d84986f186c61b8bda9bff320467e4cdf84de337a6fec187031e18da6fdc4af092e360a6fcc1a51ab137de05a8d2c9beb12bc24a8d609be7039465c4df1818a354a6f7c11b023e2d026f6c185188937ae1ca8cf49bd315d42bb8b3e9bcf0b3c6954de593b227ba6f1c9d913d52d9e4e789ab16cd37864c389989bbf257c4bc4ddd92be25ca6edc939129d376666489229baf243c4914cb1921e24a2659ccb31961375643988869b2721cc4464d9b9b2221725ddc84910b92ede424886297472e8c41c4ca7994e20525dec7fb10293676653880e9b431fec4074da59b4636944c44da39b3e368c4ba4d9f9b3e36844b04d9f970e367c4a84b87970e367449d4b8799922e1c4924cc999922ef45db8bbb11b133266648910977b36645de8d9b113d36666cb8d991111365e6ca8d9710e936566c88d9510bd36466c88d93109536465d18d9110752e8e5d58ba310492eae6538bab1021329e5d98ca70ff9330630f80e301e2330430c4cab968a00ec0134ccd88a204cc6664c218c3e106c25a8397090d301628f8369168e11ac1bd8c0496932d242bb847318412e662608406995b181c2b14c9f861206d25d8cbb10f0e327c656879e97672ec45d98b990f11307660e8caa9b5730746d54da79b4e36aa6e9c9f7140d37464fa8a069b9f27dc5024dcd93ea28126e5c9d513c937264ea89e29b8f268c5b54dc5930226526e1c97f132937064c089929b7f25fc4c94dbd92ae25b26ddc92f128936e649889469b6f2e9448d4b8591262e126dac895170936ce435887e9b6321a443f4ba990d622025d3c84110a932d665a8830973b32d44174bb197622e743b04bb18eba1dda5e1ca5517852ee652a8a589b5f36bc40c4b779b5e205a65acdaf196a206a5dacbb50ffd36be6d78b7717722ec45d38ba90f8d36be5da88029b5b2ed44004bc394ae2f0a5adca4b16b532ae51d8caa9b5728e46554cdb946e336a6d4ca3519b530765098c1c9b4f284460e4cb7941e32da657ca0d196d2e565058b9496d726c45b54b97935e2e5a608c9ad182232bc4dc4c11982227126d2c9711b4725746d0c94d1b3f24dc6cec921170f33244864ba591be2e925d6c8dd17592ebe46d8bae9963235c5db4cc99776332465888d5170e2392658ccb111e5332647e88fe970b22945c24bc191462f025dfc8a1177d32ce44e8bbc9777366c5dd8cb3113633244554cb3996622e26cdc8851b3321c46cbc85b1b2b211c6c9c8371b2320845d1c80d1757329c3fc4bb38f3a327a653ccad194e2ecc5d587bf0f362e8a653cca70fd532b63c28b998eba1dca5cdc6f1173532a63778b9a97872f0c6548b9914c532a66548a6a97872f0c6568b9914c132b66548a68983b30745138cad1439307660e8a30996f32dc5128cad143532de60e8a2e972b2e545118cad14312e5660e8a2c96d72dac65789bc96d730444e44b97972e32bc4dd4b979822271a5b3cb67195e26da5b3cc1113852e965d28b67170e23b25b3ccb111f52e9647e8906975b2eb45d28b8711d52e9665888f8975b23f44824baf975e2eb45c388e8975b32c447b4baf91fa240a5dbcbb7175e2e1c4734baf996223d25dbc8fd12012e165c28bb7199222ca5dbccb311812f065e08bb7199222c25dbccb3117d2efe5df8bb7199222ba5dbccb311792ef65de8bb7199222b25dbccb311752ed65da8bb7174e1f0c5d74bb5994e1fba64fcc9f176a2eb45d287c0993f329c3f64b9b9736327c5b38b9716d62e5465b4b7187ea2dc430e4d8f868618526c6c2770ae618a26c5ca1f197e288262ac5690c2e09a43114c77969618840f48b0918ee067a61acb7b186931a65a3806718d131b65a480ed018a02a264cc619089a326264acb47192931c630e8167016631c46364c97968a325a60fcb49183d31ee63d862c98b702fc62d4c578b5216ac62b8c54989718541c78c4a97bb17f4314860317b92e2e5a98b8a9b1318541d4868917a1361e5a882af0182046c05a80dc9b0b1864080865d0205309e316867905ed305e60b8c269b07122c30f4d81969e01ea6bfc4470c35) (q (ReplayFast.packedGroup 6 0x216258fcd63163e359a613cc810bd617d4613861c9e9318b467e869f1a012ebe5b98d5e9d6f24cc49a8cd30a1a188265eccbd0c513a067408eb696d72dac75b4dc996d637225dfcbbf175d2dde5bb882a9b9736bc4164eb79d6e372a7a3ceb713c12e96608898713392eb65d68e3b174a24727a2cbad12313ae65d689169823304475c4b9793422e5a63ccc79030a1874253861498f3186425586149c4f3854713849318f21872706c4db1c1939ae10c8e6a9ddf3bbc3154eaf8c0217f47208eae9bef37dc30c4ea795fa3a9a6facdf50c3d2fce231836d1bd537ee6fd861e9bcf379c3154c9193f227ec6488bf29c2309d47084bf797ee186a70ece1d0c3d2ef66d68bbc9e8717f46804f418be233fa79fc60119fd3cf61398f3b84ea2cf279cc46519f93cde2f5862c9e6b349405c86189cc718b428985fd1cc53cce30e8373094a3292798c2731cd13cbe4cf8b969e5b0d046c78d4696e72dcc30a4f2b9d023722794cc591db13c9e62986289e233c4c788863695672eac5d18c2f1c9e202278acf15199e189275fcebf06a6186a557caaf1566347a5c7ce25171d3c964c58f239d72266c6084f218c3e2a3c5438b751abe2dec34e806515893c7e5478a8718b201947114f1d8b6e27ea78dc81d0262207a78cc09f07a2185a55dcab9157a347a55bcab71576347a72fc44d1cbd3c5e5938b429e2b260c12689849d3b1e643cb809f0c2a3a8c30b4e7d93ae276c4f98dd31b4e2d6c73e8c0d1b523a746574d758be62d72788c9331e2224d2706ce0d099235d2789c935126608343114f118422188a6f0cde119513c3e30f84110962340a785c62b05ae3c2a786c90b0a022422785cd2b1d26107430d4d318c3234c43258d2c9e1309643124f078c3e32e43478d029e0b0f6c30a4f038c320d042558d0e9e032b945a04eff90c221da74dc61906823a6a71bccaf1d6e38da650cca10c352fb65588dee989f313c5f6863698b3059c62c4add9af62b7469d4efd87de163a613c62d060a04ec6134c7b8bfa31ea77dc1a503d52fce15d8636972b2e545f94d198c42331433a8d189df33adc4ef4ef785ce2e0a77ac3351a1d3bce33a8d4c9de30dc45a14eef85ce379a776c62905ca35ea775c62905ca34ea774c2bd0b6218a2708c0ed1c213b9e5b8858c9c4b389426b8620983334b46748c1895bf2b7c1058b40987f187c70a8c3e9dcb00fc6074ee38c5235c434a8d6e988f186c62386230c3600dc1738c311552300a770c49d06e6359a76fce73169a2d0276ec5910d26165a62fcc5f0c413b6e26f8d7496cf187c5b38d0308de3b660b0865502b93b5e30d8d430c9a32ea623c03f188d3b566418d2a9da72a8454c8d429ce32cfc6f48e709da306345c14ecf8c3231e40568ce89d9b18946a68d4b00ba069459e4ecb80be3532558cb89156233e2764c5ff1a093b1e40e881f026604d45a04c7f879231fa762c621035e0b3c6a34ec38c4206a468e4ec1815602f46a94ebf8086188a5cac1c10c452d9e5bd84b102c1371e30d80c10236350a6adc5550aba18e2611c6251846356a5dacb9b1016186c30c87f71c9e2ed440988269d033a046e34ca999523a045b34d8b9b162e52608ce81182136b65cd8dac996738ec6594cc9973638ec7218cc912512ebe71d8bae9b2f2e6c7218d9711192eb671d8bac9b6f38ec6db4b7797362dda75ecb9b1769329e7218b9b194d36be5cd8dae9b3f390c71d8b9b1b3e25ca6ecce43173638ec6ec4d9b9736390c6cd4d959736390c6ca4da39c8638ec5cd8da2970f390c5cd8e3b170e253a6cece43173636726cccb9b1c86366275dce431736365c4434ba39736390c5d14bab9736390c5d54bb39736390c5d94bb19736390c5d84d919736390c6c88862974f2e745d34da79b16369a60ecd8b183936ae6c58daa996f362c65b4caf9b1632ba6e5cca91b9537266548dc8972f3a045cb4b6b9d0226945b54eb99952274275bcca913a53ad61c78391167d3ace2ae8b5c9d6303246a94ce999d22a846964cc39986187a757c62901960582756c87b198e30b4421884c9d4f185c57f834d1639326630c8c99067611347534eab88fe11f45a14e638bd6398a754c6191af23a9e3498c8697ef34cc3348bf69d4b18b423786011a093a8e3cc83d10f2d3a865b883f11a453a7e30f846f0c3e31142598699090d3a166f48e85167d3a765008a0318a627a44f64e9b894a343a74cc9f91ce627ea74bce4317362eac6178ba319c2202a74ac1fd03fe18da5b0c4d904662d8462e4e938c560b5c0718d2a9d23032c65d4e8f923e188c4a089431d1b334c4938e8b9212244a744c93d127e334c4848dd69d0f2d6c6d48c0d1cf932d62d882bf0c5139ee24f86149d0b17ac266858e973b2e6c5ce8e8510123a0c73d8cb49d0b2ddc65a4e839c9e1fd2654c62b139636344e64b9b8f762dc43de4d8b9b1618aa721ce431736363c6544e438c32390c5cd8615068a32a2721c621195200bc5cd4e3b9c76390c3104e819352269c73fce670c2939f652d8bc29cf72ed46d74e7998c22fa273bcce10fed39d61718d7a9ce716f42dd8b429bef046c6fb4e718996163a59acb35165a14e2586ccf7161a33c2717c61507960cf471786871ac539be1e683cf0c7138be717861498471a246114e6d8c32171c1f88bf09cd7069c734c1bd1ab1399e733855f04be) (ReplayFast.packedGroup 6 0x334442c5013a02632ca80bcc9d1bb1313e0c68cf89e273c4c6598c4f1ba940567a389f0a0273fdc6ea501192161884311891f19a63f7a807c7f70c32186c4058e4f1ffd40364939000a01730b443b500996a22d025b7c18716dd401e4478bc0996b27e465a89fa9e03117c24e8d6095532aa47805005904e3f42761c1fb1d85400e797898b1df23c8c7e14ccd999a207a800c93d1fa92e365c68e089fff36846174d4183f635027fec66f02b5347e6aa865d1a3d3fee617884e9ff30dc46ae4ff7985e2eea75bc933126a3adc28486389feb336c6064fb19f62376a7f9c915124d3fc65dd8fae9fdf25dc7f6c93d1faa258a7f5c933041224d2744ce891fa9390e2f58e429fd3207440f8ec7169e38ea7f3cb5319393f964458bbe9d0f32bc7434fe39fc61882551c619023e2a8c6c24e579cae3f527f1cd1d0c96346a6cccd991965391e26a85eb1c8d3f264fc8fc913f52fce59f837b17e537666ec8b871bb63f8666989089fbf375c6ed4f398c5a17c479c4ca38c3a17d46514fdd90da05cc4374f0f8c3e11bc7874c49989211545a14fdb80ca2d027ecc33b07963622584c16b02ca18847a78b089a272dc46894fd79cde362273ecc7f1b112e6e4048b9b0c352d961b985f516c9395e48f86230c42242c6698e56973736745cd4da5996e3a1a716c3731c5937ae1b5837b1bd52e6e6178e771f753a2648f8623122a249c7444b5f8ace2d7a721c4d518b938ee2288453168532a60568eb0982339041828d009f7b21b47de886e9d4f31fc753834d19e71a2c6794ab3969e2d0a7e7c0c31a6d2a5654a8fce9f0318a44f389ed1f0136a66d48c0c9f4b31e46af4fbb9f763e945594fc19f823eec7d28c109b5f3f047d28fbb1b5e32a471d8e43173636944cc4fc39f8639f274bcfbb1f4a3a5a6edcfc11bb533267dd8fa51b5e33226cbcfa51f76365a6decfc11b79304e7e08c12994f3e946534d9f9f823e947dd8daf1b3d37667d28fbb1bb1366e7d28fbb1b3536567d28fbb1b29368e7e08fbb1f4a36bc6d14d9d9f4a36726cccfa51f76366275dcfa51f763aea5d1cfa51f762e8a5d5cfa517552ec67d28bb0985f3eec6174d919f763e946c84ba79f762e9a5cecfbb173a210442b4b5b9f862d6a606cfc318193f567e089529fa73eec41f4fd19f7620f2573cfc112a92c2668e8b0915ce3162716c5571c593f3e0188d44981318a41fb85af181132ae59e8ce7005632aa67dc06519f5354e0578d529f9b00ac03f8caa9f9700ac7c94b879f763f047d2891f170d3a1e7e18dab1d0d3f2665a8b4f1ce53f1e65a8d3e9f8b3eec7d28d9d185e3a0c5d14d939b262efa7c5c61d01723e2a7e1cfc30c5229143028a469f8729141838a469f83189c4a48fc11292145c4a54fc18c4a087c4a54cc790ce331a772cee50c453efe5bd8d6097ab2f543428bd09f7b06040be8b409f7720cc7b088349d5b21644328eac954b2a945a04fb9805a080468c4fb7805a317a7dacb6d1a9138de4c78e369f673be44f84e1781d2385a691cc711a453ec66eb8faf9baa32ca7d6cd8f005e1862691c61d18b22d0402f8d229f5716b476e4b2d965a2cdc7714b398c3a2114616884d1dfd2cbe5978b391dc53c2629085131e1235a2636c0b118d93ea67d286170f023a8c5d54fa798b2058a5d9cfa5176618527d2c75916e61d6a78bc84f10c23c5a7b0cf610c3d3e8e75c892a991b18942ab8373191938de7978e369f432f140bc8e949f3f02dc6aa4bb397662ec47518782961b2f4c2998535161934be0168a9b1a5d302660486a31ad53d3e12b8f4e9f3b187c24e8cea9f37187c2328cea9f332efc43b888a957335dc55c8d4a9f2f18941b98f96982336bc6088b9b1c76390c6d2899c977f36bc5df4cb39b5e32ca5e0cdaf178136d66d78db4970b36bc5c24dd99b5e37625c3cdaf170d3e5e31285f118b93e562f38e6e9f2701fc01c8d449f2318ac1358f8f85a234aa7c6c6150aae0d046b34e8f925a3a3a724c87b198e33447244f8b8c3a0c046a84f89990217b46a84cb59dd232d45a04d8d9b1a18aa755ceab02da18727c3c81d08ba207a78bc87710f230b44218bba9dbf32d476f4b1396263c5c6894f85873a0e6c7544f8385b217243104d738c5235b43548d729f03314c4fe4e61926624d45b48e609de33bc43124f7f96a62d0a76fcee91dbd3df65638d3c966334846aa8c791c06359a778cef116613d4e31285451ea539d673a86289a532bc457a840f07d60fec6944eed8c52032c7764f7b82d6059431b4f7982ce030c76c4f778c4634343278b9e9eeb11a42358b3e9ee724cc63089349ee3188c175803f1a153dbe31685211a0936be44c8c79112d372e6e58daf1eda204a6d7cdaf10553db640e881f101619b44044d299bd234a27b5cc810bd635327b4c38d0c2d3ac609b82751d613d9e3378d249a9332fc1718d6a95b72b5c56d8d489ecb2ba45718d489ec706e46ac4f61827a119c30e4f5f872a0e5c59f4f5d8c4600fc1328d0a9eb7048408e8636955f14dc3528538956f2d0462c805f156e2aec5578d809eb31fdc5de8619104e20a472788091b413d5e1c684929eab333c4c54c518c32112c1f78d129d7f3afc62886169ea7134c6114f5186a230c27a7c25d0c6d3d3669086531a453d2e436817d10dd2ea63128d490ca6352a6d9cdb3175221b443788650ce2)))) (q (q (ReplayFast.packedGroup 6 0x2b3c5d09025188604642278b191ec211942ec8eaf02b2187476e816902da316460a85bd1dbe37bc5a68bd3206e0dc475483a31ab92c6631685eb19fa15dc2ba8b1b9d6a357a59dc61704ca063401f862d0bd6185424f82e71a0233fc74985770aea3ad45ff8b75066a3aa46c4843b1e322fdc097906182522d025b0c2c520a92b8e5718b609ff318b430a8cef071a127c7ec8c7b0c52032c2f58d031ec21194237861d162639042ec8eaf1742056476e816d182a39cc2a483c91ff12c4e31685130c2a127c6818475071a3f642f58d011d2637a483a8dfb066a12ec7548d8907920f3c1db83b3077214f45ef854717a62c4c22a9060979f06345e74cef96f641d258bc03718613cee5688f3a96272c4c5a18c8706962c5c6774b338c52032c76e8c1117422dbc5f5c2bb056a18da5fad06f18f641bc316851317ea363479c861d1d4a1884712862904d6032c2e38beb0bd60fbc67e8d0118223b747b085f90bf6185424f8557068235d481b8d1116662d0c59d8b1b16322c442838639071a120c5aa861702da3b625b0cad71a7d2fd68378c7b20de18b428986150c420b9c5198bf50c2e3f1424f8e2516c211947cb8baf044608b46b44b619c4a41bc3168615093e18a41738a3317ea185c01f85130c42155c7e290690682312c5b0906f0bd618b25b0cb611f1e42147b08f02a10b18b424f8cfd1abe0e446f4508399ce35a2834c6210682155c28985eb0b8e40dc6888b271cf13f16132862697eb1dbc5d98dad1b962e7431086150aae127c1a089090a2638946718ea3071a2fd458a8e9f1abe2dd470188831876187442288591ec20ee41db83b3101630b44288db110ca1e044098fc5177221ec834900b1776401c7f28faf1d72244c8158e8f125a36e457390831f1e3c0a841ca090a26333c4b78b370bb2265c29e908320053c0e31480cb04fe0a1414385eb0b8e3bac6a88f030b063042841c52512b13d0631684651e81420609381250c6d3fbe7918fef13152e3e0718f90993f327c5c74c7b8c5a144c63d4b2787de16345938432a0ff2b8c56b9076a0fb155c2898beb0bd60fbc81b8b42966f18841a085570bd6171c76e8efd1a222cdc63f507b8bd633f283cc2bf1de141de31480cb1a7141d624f838d1b0541ce0b78e94a0e32d045e2803703f141be188862697e706345f04f8f81c63e3a72ec62913d2300472e4bcb97962fca829c0ef20a52b2e7c18d2a958f2b1c5658ed6a0db05fc0bd8b40a0d70fac68750699cb23a0c8025067941232ba832c12917ed418e0608118a0c3171431c4f1d9e3a27e282fc3ef0b5e164a82ecae118b12e362d485ab171933c675f803f19e1416e4268eff9dfe3f9272ccbbd200a39647e84bd997b23b6a82cc62901820abc5d050558196058482a8be0a0af2b5c62c5055806e3162812c61701de03b459e8ce720492c4e5808b0507de2c4c2c6505381da2cf264fc2df193e0b82828c4650936340a5b2c61d0c2a3b845b28bcaa09f33fc3568cfc9a07357c3488d02978321dc5e0504d97762ecc807504b97622ecc3c18f010ee13b8630a83911dc141260508b40a0832ecc8204cbf997e18aa646c6a51919411e4a08ae6a08b3ebc6688dbca087046c6985041977a401281fcebf17d13bc67308b4f1ee5400e4eb8fd312f6370c7959002983718a420d8e1917b2306a6cbcd971de14036311891f19a640326cbc4cf18452f0e16880b906020a227cbc5571f2d2d6e5ad8bc2a033364c80c8d969d4f2bf4753503d93162e5a81dc5bf0b52165a81ccf451255406e80d8f729817302c31c85bf0b25347e68f861c989b1e646268796a06f0dc42a485309953039c6544c6198c2344281ac91f0c46245481589271212334c8004ee18c2a155c19b8ee096cb1874230849d16c940ce5d88da09b1725047e94ff592de377260ec9dd13da280c6578c1d16b62f0c7fa8d8b13fa27fc600903193ae378a817c9092055402e422884d0c3a2edc805502d92fa263a815ccb11faa247c6eb4dbd908a365430e8c2d1f5d3e867d081771d293336666881c975b27e476f89fa9d0f207471d881ea007258c8014dd39e8e3f0c4f88c011402374c7434d2995f211c46944e0d95e62bdc7064db59b6a2eb25c2cb85175936de6da8db697732e146db4b5b96b62ee2573cae71b7940a657389689fa72b9c4b34b7796ee3f4a6e5cdcb1fa52f064488bc09fa320a47e84c939926185255bcab70c39390e72186249fb33f6430a4e479c8e18927dccfb90c4134be6978618996709943134dff9b1a37fa780cf010c3d38b6716862497ab2f5430a4fbf96e63efa735c26d1cd5383e236857107fe383a6cdcd9b196538de4bd8e3696f30d345bc5027931e25bc4bd4d59836e3562812c06719f131a602e8c689aeb15646ba4ebb9d7632ca801c98f12ee400a7e5c0e11f9533ee251849918153c6630b8f1919f53c5e43b8d92a043408478b4bbf92de25da753c61715fe3a9a6cbcd97177d3b867708614963b188c5e28b41036e2f9a679c61718fe33cc58e4b5f897e2d7a6eacc2f176d366e6cd8ebb1baa30b44214cdb995e336a5dacbb51fa13d667ac8fd09fab24fc7ea4f01871a12cc780502389623c1a810d01910ed407e30d880b1c9e2e1a80ec2591ad1324e63f8c9318e530363cc80a10f2d336e60e8d8b16b6336c5dc8c0d1785406e5a88e60a033) (ReplayFast.packedGroup 6 0x127c31682e719fa34046088f611d5e2f7456e8f1f16de056462d816b037a3fac0338b89178a31d48298df119ca04645b88411089e35e2624cb270c5a17ac6248d8d20d233f423a8d010c2a0e3424f8d750bf217ec7a48cef082a3a142e084251fad3d26593862d0bd631246c690691e9233f47b08d011c8231ec31480cb16de0c3c2fd85f90c2a0e3424f8d751f8a41fc1738eaf18b605a40b58bc518ea36245ac849f071a3f646c483c91cde39cc2e08edd191e134c1f78e7c96b339bc69f8b590b8206ec7a78d1b1fb217ac30a834109aa362476e8ad720f9346e62c8d1d1a3600dc1618aa1023131d66c78341198a346c12b8c74a0d32c9c289862c9eaf12cc2378f569893312430a838d093e35d4593862d0bd63f141738c7b1e7e18a48348b13172a06ec62183070bf217ec58c8c83082a104476a90551f0630d423a85d91d092c66593862d05ce3f1430a8c4916262e5462185fb0bf231ec31481bb0bd60e3483480cb093e35d458c8ff919de11cc23a84cd09a63abc59f816918b20cd401b8d891cfa3fac73785c11645310e31685eb1a0233fc6148e930aea11d45ff85451c2a0cd4824857d1ff12c4e5938c7b1892185424f862d0bd63f141738eed17ba105419a8d0116263a4c2be85811a1d312659385130c5939367b08c3e9bf718b42f58f3f18f618a4065838d093e35d47768bdd082a0cd467790751bf63aa40b184bb182a393429e8bdf0a8e150c6248b06a0d30b9c8348a83007a310a834c62d1ec231f467f81bd17b92cd66098dbe964f0c443134d758b8a35d2836c1fb040241b259bc1bb03f607e27e2c6210c2a127c26a8fc50c42171c26a86150aae0d04688849f18960e346718b370622189a59bc62d0bd62cdc2ba8e15187e360c59385d9076e0ecc59a8e7c9f8b185c01f8fc50622189a7e2c62d18f63f143149069190610445f94e2380c6388a621c62d1ec231f467f8e1d01de2dec25a8c429ddb18a43168eed17ba304467f84751bd12da662c820b1ef53fae0718def023141ae70a906a9f43127c30a506da0da3e8281ad001206a3fac5b48fbd1f5d3b4e0c68ce4965718543108557068241d46719049076e0ecc5958bee9d0b18541c685eb093e104c7428e1495c730ec4054e859d0a13341f784211dba39f456b8d88966f188426a8b3695d72e547ae50498c2a0e3424f8b231cfb185424f8e7c966f18543108b3706823622827c62d08ca17c48274f198c2e3c648244c618c422c8c6304c6d826e31b2837cb3d18fa31b258dc49f16352c6624f8b189eaf127c7ab4ef58c2a3ad461f507fa0fe185c01f8ef50822320c8378aeaa0f706346214aeb98f62fcc3144f3f8c5a11bc79f507fa0fe09e483f8d8d15d63bd420a906f0c5a41ec23784650c3a120423a84851ec2104c2088c830d32144c17385eb18f6340431485f90bf639040658ae320aa06340c786150c4e3b4c31385eb1b1a18742898e2505ce3e0c16981d905963a1477e8b71161a308c11882331aaa31647bd803704c230c2769c30d1da60b9c720862901962b8c71285eb1dba187428981dd0b8e39c42ab8efd16e240dc5868c2304622f2c0b4816b18b23b7c01b8e3f17d23812769ced30b8a17042128e6f1b113b4e2f5861d0a2638947428efd16e22c346118231045a08cc6aa816702d231647698c5e97d309845f4507f95d641bc316907b08de119430e8ef5082a120423a84851ec210442098c830a2638941738ed51dde3e0c16981d91d0a17ac63d8de907de340476e862920fe3904065905516de3bac0c6818f0b762fac30a862719e6098481f4aeba0de18b483d846f08ca3bd444184851ec21044504869912de265c5758d8d04f221644228ba70c3a30b46d88909177218844058c830c5a144c6678a331c4a0b9c4eb85eb18f6171c680858f0c5239045b8841f0846032c40f87f515c62ddc75e905510a2204c0c68865200a1e0443d8b391762401c7f28da11d72244c6178e8f125a2eec6dc8faf15ce40ac6df902920063cac4bd8959131e08c47978bcb1df2059c0b48fc31cc23c8c4c5897712ca376c48f8dd695d741bc31686210c4e3bd420a907b17fe2d2c23784650c3a11d42428f610826320c34c82e71daa2b2c575830f16660b2414182811796059c0b48f7b15be09846188d0d006e415a599c62d0a26389474285eb18f637a42118b3320fe2bb464f4bcb9aaa380c7c64ad78b6639ba83dd06f0c5a144c83d906f1dea1044209841519061a6456b507b9b1a41ea56bc62d0a260b9c2f58c7b19fe33f4314860117ba0c1c2ba8de9159e2b5c5e58f5f168e18747009055026e2e8277acef504f22fd277ac2e720de185477a8bf49713185c0c6803f05ce0994673902517122ac4552811896c318541c6849f0aae3e346718523076e0ecc29e4ba1a0a62cf401e8be09deb127c316851304fe17ac63d862901963bac1838c1119fe15d42bf85831f1e3bd45ff4bf597ea41bc316851305ce17ac63d862901962e848378c7b0c52032c31685eb0c2a2fd42898e2505ce33bc7fc8d8d1d4a3ce467e8c110c3a3d845718c3b16c12e8630b818d174236345688ea51e72340467e8c110c3a3d845718c5b1d5e056478f8c5900ce2f1479d9053152a02347724ba18c4e0b9c8378c7b20fe185c0c6803f0c52032c31685eb0c2a127c2898e2504ca2cec3008bdd1c82)) (q (ReplayFast.packedGroup 6 0x2d446764f958bd23e525cdcb9b1ffd408613290209b4b27f45198da49a7b18a469e86651a71354630e805d027235427c1c25b04aa3d6a69dc167023634da6c3c1671b0d3d9e30e80b906023d9c7c54c6784d62d0463381ad178538d64c28f151c692b2e18786269bd7038c30c4f1f88ca17b4683507f886a10ca692c619093e3cb46874ae595ca2ea255fcef11fbd2aee0d28d769537188c1738f5c9d3718641f48e9a9563185c132803f1561355602f8d549ec706847b14ecb8c4a0bf41248eca9a330b5c68c4d278316027469350838c4e09948414c77834e31da65dccbb15362e0a699c6671a652af65b98d68959f187402f8ab91a9a2b3c55e8abb19ce2afc6924cf999f218b2554cab91552352a64cc619093e104464c4cf99e7e1aac7524d0988ca17b46844dd3946631ec6e9506d978a41b473fc05f1a3d2f9e64082f91a0d318e3118c5518c619445f34bd19b122f446b18e031cfe35da6bdc41d0c3d3ffe404861b0c321fd46708ffe9efb3df46bd4f198a9a154431c4edb89963b6a82cc3110c4d36be31182e3037a342a6cfcd9f1bc236bc667895a982f36447f24ca3931a3c8a63ac18d1d5d2b160d481ea956b3ddc618803500762d040db8b3c95c330fc30a4ef39de635dc5708b41150e2ad45624b159ef2322273dcc791cf6017470b8ce89e832d045e281bb1eed3ede31082d7150e2a247db4f7b840a3dea76cc29d1db1330630d8def1682030476b4d65817e3faa6fbc0e31bed413e08d904e9d270b9c749504f817e32ea70fc0e31c3e186a6c9c61b01c60b9c6c94b07895a12dc5834d4f8c3a060c6904cdb85ca3a4a7c0c9e713ba27b47c08a0319b53b4e30d82e7007e3b4a779c6251de6353a724c84d1d5a219c7244f39889e04a430d4df785a237da810c617167a339c01d8ab09f9f319c5a08c591f9d36465d98dad102640144278d91204230ba811ce1920453f161a085c7086541862ab90369c4731f462c8e229cdf39bc6b150199b2a406275dc8591d75313e30b8067189d396e7c98b3c989718542ab8c4aa0df337c8374d35841e34d2763c81d103e3b1c30c8ce10c36396c8304ac9967a31f406481609e6b127430e830100be187463c849f1e693b26316846f1d912b065608ac91dad3b1631082591d8940c62378d049b27047c01b8c36a017086c7b74dd393d2374c3144c2f976636b440990051b4230bc80588450c3a36546168d9296ff2a1c5448a8b16fd397665b8e5d206227fa7ecc33f1d512c9e593862d1fb23f146c685131e713f16593862d1fb23f14289904e9f8b2c9c3168fd908ca3f141738d6519823d046b28b151fb13d066f386209acb2c9c3168fd908ca126c30a838d06e6189c6b28615071a185c313826516e62c9c7ec8fc505ce3d026b2cd650c4231d46514d658c2a155c1a08d649e83185c01f86290c5a144c7a083070196063460b905915ba3c627eccfd90c4d3cce31685eb1e653f665938fd90c3a31ec30b82651f8a18a41358cf918da339c0de8f709fb32c9c63d8fc505ce18a41358fd920fe3f647e2862904d60b9c6958fc50c5209ac593862d1e3e37ac1738fd915960b4469d507f9bce18827eccb270c5a3c7c6f5846f1ec2185424f8fd91f8a18a413580cb061e187483f82e701c6320c6778f83180e41dc7208bdd197a3baa83bcfc5164e3c7c314826b1bd6038c641862d0c2a127c7ec84750a2641dc5ca8c2917a6309c6808de90afe0cd45915077a0ee3f14314826b164e18b478f8deb01c60b9c6418c070c2a127c7ec8f831b063d84187907f18aa37ec5ca81ed155e347466283b31cce363c6b150779f8a18a4135861d164e18b478f8deb08de038c1738c83180e188430a849f1fb23e0c6c18cef1ec20c3c83f907705560ab41578b0920e22f24031905316962ffc19a8d89076e37ea65ec2ab16120a3c0b04dfb8c3a18b4289862904d641dc1558b091bf5301e316846f0c2a30ec24f8cef1ec218a40658341180e390465e80371a6604bc7544c078c2a127c3168d830aae0d0460383b3076e144c5ef85c720913e0e30a849f1f060b3c3108b2b06822c8c5e94deb8c2a127c593862d1f8a18a413585130c3a31b41738e071bd638047d081391c9a30ec5a58ba09f4338845f080371f422a9c30a849f1f1a380c31685131bd63abc66b8d0519fe148c5b08c291652389a553cde70c413e86314816918b2319c0dd90769c4312d47104d3b88ea144c31480cb1a7637a42c1841506723e846874f1f964e3f1478f826b18f618a278fcb730c3a2c9c78f8c7b19f3185c132803f031a33e40338ab1182e3f1463682e70c52032c55381bd204a2e8408c8411089e312466e4aa78c5241dc0fc8aa718cd31267c182cf05a2188430a849f0682321a69dc629184e09f46088d3a9e3f0e3430a4f339bd233f2593c3110c4d3f167e2861d164e18b42328f330c29419605f9064964f0c443134fc59f8a2c9c30a8f1f1892189a78fc62718eb185c132803f0c5a17ac1738c7b0a263cfc31480cb031a31d46c6827504e633f46088f611e3e316c5c48bc5037607e263ac6170c5a17ac289818d18f618a40658265007e127c83f8c750aea15dc75a8eed037606f48128be1082233ac2ec8b3a9ddb18b42f5851318f618a4065861704ca00fc1738bdd1dda07e420a81fb167531d630b8f3f031a18a418780cb007e) (q (ReplayFast.packedGroup 6 0x2f2a76fcbf91e852f2e7518d9c984740147418bb0961b3fdc7418bba9ceb09cc0de8e74984b127c612500f8c32171c8074c9b9d6a127c64d4f7b9ef6083c62c4b69a00e3b727bdcf7b16d13bf65db8eac990b188c6428b3c9c4b36847fb500f8672403a7fcc2e51fd5406642c8c2d10c22f025b1c46520b22aba5d8cbb1200a3f447b690329c5b41544098fd11fae1fdc8194c8d991a1892820c6190fea33848204d1b977a3fec3fb8ce11a361fd2646c4d50bea32347164e85974e3a125c2cb9d176e36cc7568b84994f41546534fd392863f4a814c94320512b9e4a18ae69b7325048144f459e8a36e256acf4512593ae675c8db89fcb21e47f24b7796ee214a6e5cdcb10a12ede6e58852973b372c5ce4e979d2e2eda5ddce9717752ef674b884e97672ecc5de4dad976636b25d8cbb117792b4e5698ad497db042c5f64f5f9ebe2d8a711ca871c452e8e5d19018a08b411430f4cdd99ba18aa77bcef70c35300e601861a9c4f389c3154b6596ca185278fcf1f0c593b0e76186209e672bdc7994d559aaa1872634c07d18d12f665798bd89983330430d4a9580fe2a525c7cb8f0c553aae57e8eaa986b3b44314500f8c32126c8074e859b663a125c2d00717093a167428b84a0ab2ec46d64b1990b230b45964d159a2a186269ec62904d634f26f5cb271bd5411620c8cc295c32dcc5704d959b2a4112634c21d18d1313e30b8265189d3aee1fe8b48a08b411475d4c4f8c2e00fc6274c439e962d32665ce9d181a332c64e4f559bbe3d526a9ce171aa52c4e5bd8e1c9a67186c17580cb1da2063401f8d3297b32be45fc8bd899bb0b440718cdc9feb256c6ef8ff49c63185c1a784b51c6141f63168ad78c3e0e3474f4be1990610445f04ee993f227ec2dd8ee9103a207c83b8ab31f9218642298d1b9c9e186a7a6cf4d0c39375e290862c9fab3f5448f8dd69da3186c01f82eb1da12a66316851f19f1345e30f8c3b164e186a684c5fd1a1130e6312805d1871345668a8d169e6f08741108f370c492a865508a9917ed3d3e122823f1eb5300e01f8c029983038c5488a8d15120b946604d918c322bcc57785c706723642755cb051d5539f66998b829dbb247c3118db91b763f8475c4d578aca355a739c2071ef5396672c87f7093e187a72cce590ede2eca5acc62304ca3dc256cc6231536099401f8ad9181d3f5e30d880919c22e22742ce49200d3d2675e82f31a093bde0718ef6a0d331fc6714b9b97362eea6bccd8d1d7a0bd47ac4ce58932128c31c4e3b960a2c0471d81230c353ffe7ff8e349be3186419a8ea89a7b18a40dd82ad1a7936e66dc891f125536865d98da0967737bc5494eed8c560b5c6954ed18c36032c7684bed82122fb2804ce9d181a402464e4b899026401262dc51318213126208841d1f221862713c0e91f212cb6432887a9fe32e6c7f84f579c2a3d5a559cf8715653ace2518eb2985f202c30d86190fee30ba5eacc7f17a93b9e5b88ee70d56164a5bcc6171c122e345bc4b658c3a18945b28e2c965f18a426e8b2f165a2e2a594c037023e04625eac49d17a93ede3108c7105ae3edc7618b409ee3188c0de8f7096c32d8430d4bdf97be1862687cb71015a343a5b0c2eb1705335e5e38aba9ab306846ac4c099812186a7c6c98304862612553c7f501f61fda7d0ccbf1ae133de30b83cf0aca33da595c3f1086538c671886169fc706a47f1504983f6080455b4c2f9c9e30ba5eac36f17a93f9e74e8e531fce3b1a715c51f1c553a6e30c84131d352f7e1a08d0ea0e3068c6ac4e6d8c32126c7364fb98c420b5c7dc500f87e23642825c8430c3a21845db88592096403a584c2411eb5345634c8d14988336342b68c409b1f186c077803917e5399e5478a910c462f140dd82e31eed39960748e64988f311c3114ab39ca62acc7634b4d99da2d3471a4aaf955e18b2799c62d0a323cca662c62d0a263cca557cde90bda32f26fdc391071e37a2591c26304aa35a26a9cb3d19be354a683cc8105de341a613cc1506fa05727fecffd02b130a67918ff59fea26327c0c5830aea15fc6c8c6191c2a343a5aec5570be6170c2518b5c9a4f05e46934fbb88ca12747004a93831a00fc08c4e918c360b947484fad9f5a18826c2cd85152630da5cdcbb3173535561808d549d2f3a5c7dd86189d7b0c1c302862896c72cfc1a78b6296ef2ddc40e8dcb1d7a1fdc3fa866b103d31de31086250c4e09642b04b918c423eb45c84acf959e1892836d06d0c392b5656a8c76956b2ad43114e23950a388a80cd019185d365e31285571b2d2e865d0861aa043408430b4ba39746364272dd0531cb5305e5d18c16a047408c30f5035a06a188a58dcb1b0c3d41ee83d861a97b32bdc5ec4cdb99b618aa5f9cbf30c35413e827861a9db715bc76d4b8f85ca2e3a7c7cf8f0c554146828861ea0cb419430d4e21871a388283ad0750c3d307660e8f809dd732fc2e84cbd8c5a341c3538cfc9eb317943164df79bee1862749ce930c5531b61388c6c9aeb12a46ba4d039a06187a71ace351305396672c8f589e873d0c3164bdd8622189a619caf315f218b42fe8c329c830c44315507795162a1c7634c0795222a347634aad98fa3e9a54ecd0d153a342a555caab155a347a69cce09168613747714b97972e262c4c68ccf12b6377255dcabb0c4940c6818862c9fff) (ReplayFast.packedGroup 6 0x2e6c64e8e9d15d9432674e8b86a18f3fa48094bcb8ede2f2c30a4b398f321e5c74e83db20352bde763901b15ed3a2e8238e1f19a63a2a73bcff71cee2ce2862c61d185a220c7cc50c3a1162c147f450c18c2e1e047518b9aa17f3fa475650bd985a2f0285dc9632145374e6678f251ba542e681f884d10c2220c7cc4e258c321fd46708e2498a336843c18c3b0fed3ec65cd8fb09c8f155c7238c509c570dac7154d979be22cfa6e7c9db1b9d2f4e5e98d96a16f2dac79290b69ee739147b94d5582d2355272ec9dd1cb92ce63b7861516723fda85bd0151e8d36965008da499231e643cb8baf0146029471e8f2f19213b262b68ec8a16b38f47978b6b1bba37844bb8f25180130767518b869cbb27a46e889ed140636ac5ad8e5d1b5142ce2378cf90a3a42ca600c9dd213a3d1c6008c5313ae27a48508c1ca1672a64811507f8c3a30b442c88450ede18548098faf167339145dd8b39160632725a4c49f08220d042e38f0716362d241f5907ea163277484e4eada0263f7a5d7cc0d211e3ffa71fca0118a638fa6e7d09d1e8f3d1c6e74fc39f862ebc73b8e96a1433be46e88c5313d1423664e8bba9e4f30047934ca39b8625dc795900f1e5e3be46d38b5b1b5232bc5008e2313b63c94651908d1ffd30e6312821d1871310e7558c42a07f36b481f4c918c5227a464890a096ef2ddc75650af9402276c4f68da49f8327b45ad8a031f81369677c8da495a72d4456950ad974a368c83b8e3495f73cac4b18dcd2002369c5448afb16b63ffc71b50a79b4e429a855c6230c2e2d646274cf196f633c25c4cb8917653a3e7fb8e8f161942a66038e609a83350411f82450c6d42368468ddc9c7f27a43148a01140627e44fd8e5113da0afc71f50639bde418c5a04db192de36c2851cdc1205a372485150a19b9a42826e7cda71b9d429e7e08b5a97133a0c5c450a597623a0c6534e379c6e36a2681c9db1c45320e6418d029b63370c4bb8f2b1b62428e6e68f2f2143369c84fcfb31b9f2d6c5008fc1995e36a26d1cda3131a3f025d2c98b1749378e6f189fe9e8f3d1c6e7509d9e8e27ca77ccef91b9d388e77c89f2a01f25f44c84dc392f6370a6d8c97b13212e765ce8db09b672e746d94ba7974e36ca6d3ca331b4d36ae5198daa9b5328cc6d44fc79d7a3f1a814d0290c3d3b7e76f862c9e873d0c316501da03a189a84cd0990c3d3b5e76b861a9fcf2ec47f35057a0ae186a721ce430c492bbe577900e9ce739cc7bd4af595ea187a53fca7f1c45426e10c8df895e32bc430a4e759cea18a274bcbbd1d2d3cce5798f329e773cec3114bbd97662ef2802c44f190d329e6539004a0970b6c8254ed781be031c76b509989763582562c1fb1589425e4b78d9e9c5f38bc7ff50958c5a119455750938b9634aa7d3c0631f4d38be5448fde9e3f416478f4fe38c4209647f14f1d8c2a3a6478e8e2ea12300cc7fc50299c32330a7bfcb7b02463a42738c5c7082610547385073a0e62f127c3ce531f0e3dfa5eac615071a2c045ea4f6d9eda40a2847c79907c21e5a846cafb1fbd3aae4378eab10d9422e5488a8f1cc12bee57d8afd1ee52c165818b051ee52a265438a891cc13426316856d1a114226316851f155d421e316846515322aba66ec62b05ca09ac66e4f038c5a17fc78f4f7f9efe3b1a585c909205e32c48144b0f961e2c2c6884b2b8936171c5954beb8c321fd47298bea9f2f0c447cb8d60a10b18b42b68bf91a112ebe6ea8cd0993735ec0718c9a9fab3f544b14c239026308a5eacb0317a93e5e232862c9bb721646ed4d659aca2d02627c61719ce313c59e4f8380be3b2c7c14f1d93f227ec78e85b91ab52d564ad8d8a9abb40048144e059c0a188a791cf231c6a262a79dd0391d192b467298c9c954b244c5994fe79ff63f9c5de4ddb9ff6376a5facffb1ba92d1e6588fd4993f1e0c1de878095db2d44730505781960bac73e4adf9d3a3982599cad518bd2ed64418fc317693f4e3158f3d19b5326e30c83f117bd3c7e316856d1e3d3abe62c8eae9a3334643104c95992a0dac29a853095e32bc45798c9aa027216461690129c7f38fc4ed4e8d9b163a347e9505b985a416a6edc86119a333447e1cc2d1f31400e30e884517d13d567aa8f22a09706bc0f54b439eb216147714fd9a01a40ba628c6190b8e314472f8fd9168534f631482e31a79371648a891f1d12249c4b1902912fa37146e48ccf131d2ed6441861b0c32393c5da8ffb20963342747ce9d1d8d2f565ea86149feb24546584f559eaa3fd259ccbbb1fee3a746664b3785d600fc1328b369fb73f6c7d34d7b81e235ec30d4e438aae390a612cc250c3d33a630c82d119d12f6e30c80e305ae2f6a7b9cf730c42334c3114e619cc2188a752c62d0a3a3a9270fcf6d15cd38861c68e070c3612d47108e1f0c313e0e3128f5b1f0609046a6503f97663f5c3fb4beba0663fda7cfc61d02ce3e7a73fc1691cfd38b64048e2c98bf3f4c7b6c91f124d2bde6ca8fde97bf18642e38bde9e5306ec14b82931e512bd657a8af708ea2c6a7e8cb7b16e93f1e2cc8fc69f5b0d147d64bb3976640147e88f6d1b4139f673e861a99a3210c30e8f991fca334442c8ff69c8315b4720862c9e8714847a14fab89a23eaa702c61704ca185c311861b1562311a5f4cdd5185a3e6271fcf23169a262a5e5c6170f02))))) (q (q (q (ReplayFast.packedGroup 6 0x304c4898d77124e435c4b18bbf1e5e2dac6228859185a40147d78e53185228247ec4baf975e41446998622a0a32ebc30d86270c3e42f431086150c462d6401f826520a2186c59386250c4e3644738861ca0a306348128ed09eff171c1a0862d19f21474835ca99093e41ac7bf4e718c3606346348ed31741429e0c68bc89eff18b42378a99187d2cae30a8e211da12ebe30d86150c3e127c3108341217a18b430b838d175e038c595861b175e1dbc6d6880b17122edc6d9890911062ee430a86171d462f2c3c08d1b198e401c75c861f0c462c9c4ad8c13217a18b47bf89e90bfa3c7c3168c530c36393c3118b2712b6242448f8fa30c2e0e34441849f132e400c582891314123374853846f096635827bfc61b175e1dbc6d6880b17122edc6d9890911062ee430a86171d462f2c3c08d1b198e401c75c861f0c462c9c4ad8c13217a18b43108f7f0bda0fc46028cdd1ce241427bfc61b1c9e188c593895b123e3e8c1c68883093e18b48018b0512263dfc23784b31ac13dfe48f89270c36188c593895b132e436c4b18a0919ba275c5774b2b8c3a17b41f88c0519ba39c45958f7f1b05429e30d8b2713ae249c4228e4f12b625bc86d90131b26258c6514baf8ede186c40589091106185430b8ea317961e0430f8623164e256c312891f132e42f431087f51b224364489892721ae258c6228baf0c39311630a861f071a127c85e8c450c592ebe48488831b5a2e245db8d1b198e401c48f8fa3160a2efc6d98bb91d72304c6bb8f2f16d621143fa862312de21646168b0d1f5e394c6ee8c291b3e28246004d91893e18b41f88c051b222d8a842c96315df25bc5594e9b9d362bbc84250b5977e3cbc5b5876f0c2a25dc6e9895b216a30a46ee8baf1b3e3002760cec11fb533fe3558cfe9e630864798507992b62acc4b1891f0c462424310891315f6249c83c4ab392ee38fa582caa51b16400c8458b05156538fe6bb8bbf1e563cbc7d98dd11c7e429a66ac6250bd6335272ecc291bba40546cf8e5c95ef3c9457b8c289ee73dcc7ef4d319e5e43465b58fd9a02a3d1a60bcfdf180e39147784bbd999e25644b1902d12de3cbc4bb8b6b1ba52ce648486210ede18546c58b391779430e6c58aa521162c147f48dda977b36b45d98bb7177a331c8038aa51b16430c60b4afb92b6244c55289271aee2bec6d84f138c363b4401f89e7186e37340908da716b636a46578a01202a3c944bb896320023c4c7ec4fdd93ae27a4851896f196a42d47ee901ea0f327e44fd8e5120f24002846c9631b2a40aa85ec62b0622189a7d8c76f207e21344308f991226249c80089630c2a3c946148baf1f6139be79389d69cff39fc30e4c299bbe30a25dfcbbf201d35de4b78dc29a7702cc69d505d901236826a6c61d1a3e353482e8d7695bf24244898927108a1dbc56f86149a87350c30d4ce599ca39ba617c44b07de10447e24d43823e00dc6a14fc38fee2ef4422861d1f8630ba604ccbf05ce30226ddc91f1b763b748458b05156642f2835d06b1d69394e3fa8619121218846ec8fdf180e394c7784cf39d7e33ca5f5cfaf1d1e2d4c5f550058ede1e045e58b0ca1b7211430e90011fb2422c58290daa1232a1c8484c398c4a06bc61c4f879d7a3ff2568c4750a3e3412747c8450c3a21646168e8ea1b31dbc86c4be99cd62e8286cd0d91d3a21143b787f51766213430c861d17d22b445818f8697c300fc30c82e5019606347688be1200a2a4a5f5c7f50ede18545f5908c95a321143b787f51766213430c861d0c2a43645688be89d1f3a3c7d750639af641d2693c11d0306349a546ca8d1522418a81ac91f12123aac48989270f06211430e876f206a434474e8bba9f4f3e9c5a050d1908a1dbc5d9884d10c2242431086230c3a1854788900117762c148684f419e82188a6f9c61f1d3e37b423784b31be634c2571c76f1b5a18545d98b8915c61fda86dcab32025436642287f51d2e18746168f989a9f18740b28d4e9547188c01b8aa3181d2bde4848621123e188c4c189851e2a091c2a98af6a1af40047ec908b160a2acc6de4d9f9212188448f8623108a18746f08983130a3c5412385531d8e406c6218d9e9e23247c7f28e55206942a67ef90a91839398630e8e611e2205dc6a74eab908a1e0c5d8884d10c2185c30e876f1d563e647f28b531f7a30345dd50bd908a18746ea90bc9d572ec4426876f0c2a21847cc8fe51d56423280bc1df186138de313901d84ca40726dcc99719a636e46e08f2b1b9a38da7a5cdcb1b6538ae71590289a5b31e424f8d2ca19708048654d559aaa18725a8c02b1d2a07aa869c46f09623c1a71bcda716b625bc71b4adfa056400456f90d31b792b7e4848913124e2b7a61cc259187139ee20088589e9b31e4168861d01723d847c58f4d1cf631627cfcf611f3d2b7e817900115be3652864c8450c3a1dbc30a8fdf21922c145a88f4b202d2bb64898aeca1ab25bc71e4aed923e249c57650d396a22c1464e50d1a1a2406a863c8450c3a40bc800908b160a431a868cb0119394326422861d1fbe422c5448e611f7a4322867cd8b1d1a422c5448fbd1f3138964048e250c3543063b790c10c294336404861b0ede18643fb8da11ced30763b78c1d0c29432e016904a983b185c3c08c1c9b9f37047928f2b1b9d2bb6422861d0ede18548009035160a) (ReplayFast.packedGroup 6 0x244c56a8e1f191a24245d786190c36393c3b787f71766202c6d086271106376c4898dad176e3fec663900715aa36cc6db8eb91c3e2164186830f0c3e038c4b78997217a18b430a862305ce364c6cd8b73071a0e3c1c8861716c60634768861d108a413c558862920263fdc71a8cb517a62c2c6588dbf1c7a256c5048f2f16d63c4a6cdc909175e186430d8e4f0ede1fdc5d9880b1b42189c4418ddb122636b45db8ffb198e401c56a8db31b6e3ae470f8859061a0c3c30f80e312de265c85e862d05ce364c6cd818d007e3b44827907b0c5238d478f8c5317a636fc30e884512b6404c7fb8aa5196238f47978b6b14123c4a6cdc909175e186430d8e4f0ede1fdc5d9880b1b42220c6ed89131b5a2edc7fd8cc7200e2b546d98db71d72387c42c861f12de265c85e862d0c2a185c3c08ea31b3640bc5858dc316ca24245d786190c36393c3b787f71766202c6d086271106376c4898dad176e3fec663900715aa21643c086150c2e3a8c6cd8b0b205e364c1738db31b6e3ae470f861f01c6265c85e862d0c422bd424e84650bda301484a8fbb1bea2f5484c8cbd14123374770904f1e3a39044eb895b1c6a27a485d4af592122ebc30c861b1c9e1dbc3fb8bb3101636844418ddb122636b45db8ffb198e401c56a8db31b6e3ae470f896f10b21e0430a86171d46366c5858dc3205e364c4cb90bd0c3a21146168b8712ca2efc7978b6b15ea314c5e9895b1852319c4eb89db213a28247a34af592122ebc30c861b1c9e1dbc3fb8bb3101636844418ddb122636b45db8ffb198e401c56a88590f02185430b8ea31b362c2c81788450c3a30b45c389651b6636dc75c8e1f217a27a485b4b658c52279c62985fd17a63c7c4ad861d108a258c6168bbf170e3cbc6148b6b14123f62646c62512b232345b28ccf154a21148098dbf1c7a40bc797896316d625dc5048dd298cf187405c8d871aaa319a72ec9e912de397285bc96f132e282466e89d715652f4e31685fd0ada17ac2898f58975f188c30f8baf0822185485e862d21a6187c5d784110c2a188424f8c2f0b8e0d0485e862d17a6216431090bd0c5a187c5d790b71fce1e0c313896f0822338430a849f185e265c484876f1b5a2bd44418e6d14123e6c1c88b631bd218744228c2d18d2372c7a58b2d1772401c75c902115f22d2c48f8ca719523ca459e4ca78c52279c62985fd18f63b7c26f8b2f12b63b8c64e8c130b0e329c4eb884d1dfd3e6e30a90bd0c3e189c5d790b71412220c208862d10b218847f3878312de127c617899712121dbc6d68d831f3618744228c2d1b963d2c48f8b2d1772401c75c8fb11212185485e862d0c3e2ebc2088627123e220c3b78dad093e3e6c4228dcb10b218746168b2d200e3e8c7a58bb91d7242dc6348fd104ca39b4504830d061e3f9c3c1896f132e0b8c6548f712172244c7458aed1eda3ca45e38b3d1e7a3dec0de8e6b1b5e3d8c4f48a9d13ae31646298c7b1792256c04389631fe2328a7bdc2e30c4e31a4132896f132e2f1c59e8f3d037a39ac7988daf1ec63ddc4eb8f7b20f22f24116808b1ad13ec631489e718a615b42fe8c7b1ada2cbc4ad8809207e42e464e8c13154a2bb46ce8d7712c62c145df897721163cbc7d890d097a718945e9855716ba2c9c62585eb09aa144c2268b11161e344466a8fc51b12142c1f58391160e37a46be8bcd1afe3d645c985fb1732174c7754eff9dfe2bea810cbff16913fc63cb8ff09e5332a41718265150603a454a807f007635146428f2901fa34aa7b8c2e304ca00fc56c8f71019640847f54e6d8c4e220c30f8baf082242f43168615061a0c3c42c8621216e3f9c3c1826519c2127c61785c70682265c484876f1b5a1fd464c8e6d20822fc47548eab19da187477e8b8507d6244c6168c69200e2b5475c8e8b141242d421d8ad915363b9421b843d16ea2e547bd8eb518ea2d2c6b9905317c142d648f896f1b7e21143fa90bd12121dbc4048e251f5e40bc58590c912ca25dc85a8f2513ce436a6b6c44505ce110c5758d6c9fcf30ec30a50b7975e185461d861697a7189428985eb17a541ae619906aa1b72efc6bb8f2f16d63f6479389d71c7d36ee3168ad1187d2ebe30f90bd175e36ec86d86270c46186c0c680e30c5a18a42fe8b271b26300c31280f701ea2b6478f8d22a1b7185485e862d0c2e2b5c311880b1796186c3b78dad1712220c6dd8e4f1bb62edc30a86171d461e0468d8cc7200e24244898ad51b662ee475c8e1f217a18b45d786290bfa314c4f389970c3e247c5048f1f1212186c7278ddb1226249c593895b154a35dc6c9896f21b62c144b18a91177e25dc71a8f2f216d36ee85e862d175e18a42b6861f1b763a9430a8621217a187c2e38dbb068241aa6ddc61b0c3e188c593895b0c2a188485e85c7175e18a474d876f1b5a202c5c48bb7108a39246d9890911062ee43fa8da1109a36ec60990071fce189c56c891f18a6279c4b7899714122c1274dc62d1d3614746844b0592123e8c42c86210c3a2114616884d10c22c147cc8d771226249c86d8963177e25dc7978b6b1fb230a47928983130a3c542a9901b1d8e3ab27f3c80b0ede1fd46d08baf0c52314c4f38dad0c362e245db8db31212220c5dc86150c3e18844cb90bd0c2e1e047518fe7198e401c75c8623123e2c9c6c88fa312b6187442290d9160a)) (q (ReplayFast.packedGroup 6 0x18b2624c2e31891428630c8265031a00fc81285c717c13ace2f485c31d653d1e5048cdd13ae42764ed909d1e8e42846298da713d23f0260bc7810ede185430b8ea317763ebc4848c170c41323605f8d3aa1b7377c61490daa17b187c85e8615191a3e745d74bab8c461fdc30c8da11756202474e8c0d05ce00fc56c818d1ac93e76859862c975f323430f90bd0c2a2ebc6fdc62d0bda119465e8dfb1f392ebe484876f1b5a2ebc3fb8bb3176e36cc77e8db710b232344b78619132e189c85e862d0c4218744228c2d109a40644308eb91e0618a44f3862318a615b42fe8bd3165e18944ad830d182639dc4418f9912262a946e18a09061e247c4938afb13ae02e41808d551fb2099430c80e305ce063401f8ad91aca18641688aa29fb320246d090c712c625dc5df8f2f16d63f646148f25130626141258b811cc242fa73bc9090ede36b45d787f717662edc6d98efd1b6e1874422884d20323ae485e861f1e0618a45e9895b1826323462989e710b221844b78619132e185430b87811f520e3425a90c51cee3a9c5528dc3123e220c83f8f111412258c4bb8bbf1e5e2dac7ec8c291c5e3c92781c623121221643b78baf0fee2ecc422884d10c2187461686190c4e3c0c4418f99122636b477e901915aa2edc6d98db71d72387c646896f132e42f431686210c2a0b8c5498615217a2ebc30c896f191a1dbc3fb8bb31b5a3bf430e8845109a4064781885910c230b431388831f3224244898ad5176e36cc6db8eb91c3e0b8c65489970c5a188463490a712b617ac26a8ccf0a2641845e98dbf13d2282473589d71e5639cc71e8f2f1f6637446d38b5b1b5232bc5008bad1cfe089411782311e62420a853c61d0c4e3c0c63490bd175e18644b78c8d0ede1fdc5d98845109a21644308c2d11063e64484891305c632a44cb8a091cd6275c8538c53123e249c6e789632002431c8458a891b42202407180cb031a00fc5468fda9b9f242442c87f71766211442688610c3a30b47cc89131b5a3bf480c8ad5176e36cc6db8eb91c3e2a946e18f2b05c618643108977177e3cbc77c8dcf1b4e260c4c28f1516b62e042a98ec71b52406c6578a011c46276c6148ccd1fbe038c82e9012a14f265c48488590ede2ebc3fb8bb3108a2134430861d185a18643138f0311063e644898dad1dfa406456a8bb71b6636dc75c8e1f12de2a9465482e318d239ac4eb8a090c2a42f4646862d0c4227a45598963123e41e449385eb09aa144c83090c72002406c6d0806502d2429a549c62512b217ac26a8ccf0a2641847398a091b7e3d4c71e8e871e5e2dac6e9897712c640ac8098da11012038c065818d15b22a4c848811b1fb539ce85e862d0bd6188426a86150a264184186890910b21dbc3fb8bb3108a2134430861d185a18644418f99122636b477e901915aa0c3c7b6891f124e40048638933203636847398065214f429c4044c9192de3242735ce6b1c4e2cf2666c8450c3a1fdc30c89090c4230a47928983130a3c545c08553203633347ef90131b4220240658b3a9e07188c4848c8d10b21dbc5d787f71766211442688610c3218547d490c5122636b477e861d20322b545db8db31b6e3ae470f86171d461e04616896f132e187c85e8f03101240bc6298bd30c4a256c5528dc31106247c83f8aed1412258c4bb8bbf1e5e2dac57b8f47180242746cf89db1bba275c85483011cfd40be30a90bd0c3e2ebc30c8c8d0ede1fdc5d98dad1dfa1874422884d20323ea442c8861218a24244898ad5176e36cc6db8eb91c3e3c0c40486171d461e04616896f132e18b431089e9110641fc8178b0b1b86247c807895b183a17ac26a851320c225947b98b86a01f25bc85e896312ee403c7978b6b1cba350a60ec99712b6333c4b789771e4a282486d4e5d923e185430b8ea30fee1dbc7d487810c3a30b442288590c322424310907f1cba305e60b8c1c9e070b8c313890912262b5430b838d096a3a9c422861d12de265c0718e4f01960c3c7818c5317a618944ad830d154a220c809902f12c625dc5df8f2f141233744eb8dcf130626147c68fff0496047c59481871bfa319469a828d1a553c0e7278617071a12d475388450c3a25bc4cb862d0c4227a44419013205e2c2c6e18f0312c6256c2f584d5199e144c8308e3d1d323cbc5b58dcd1412337484f4f0393d242da84fcda713ae427a6a1c6251412374a646c623175e186430d90bd0c3e323407186151a863c0478186171da218a26a1cbaf0c32186c4058627110642f4316861f191a33e428986250c0211bc4cb861d1a8618a44f38c530ada2f9c7fd861b04ca1894071818d1cfe311a7fdc9090ede36b43fb8bb3176e36cc30c8e4f1b423fec6638db7200e3ae485e862d0c3e33e4289895b182625bc8018aa51b86244c30e8a0901c6185430b87811d460e346f68dbd205e258c5df897715663cbc4eb8b6b1fb202e46fb8ce91e45350e5d786190c36038c76890bd0c5a187c6468cf90a26256c484876f1b5a2ebc3fb8bb3176e186430d8e4f101636847fd8cc71106401c8018aa512260b9c6d98db71d72304c50480e312de265c30a86170f023a8c6de80cb205e350c4b18cdd216e275c4f48c53123e328a646c9090ede36b45d787f717662edc6d986190c36393c4058da11ff6331c6db8883200e3ae430f896f132e42f431086151bb6) (q (ReplayFast.packedGroup 6 0x2c3430b84b3071a42f47b08619093e35827e1cfc31a661dbc6d688451e9624244418bb91b96186c4058b891c92401c75c862d161a187c67c851312b6304c3128a091f86393c48f884d132e185430b878117963a8c56b90030fee2a9456f8d7719ba258c4eb8bbf1e563cbc84e8af712de25da7e1cb0d0c3e188430a8f7f9efe1862586c623217a1874313862b14122c343b78dad108a3d2c48488831772372c58c90071d72216430a86210c3e18b475989971ec23f0c7558f330ada2f4c2fe895b182639ac4f3891f1f46305c6198cbd15a21fdc2f38e1917663c1c42684b5096e12b44308783206a3adc8678bab20fe258c6bb8fdf177e3e72735c76f1b5a21147a5890911062ee46e5861d1632401c75c861f1e662f4c4ad8c130c4a18b42fe856d1d563f0c85e81370272189c3158a09161a19bc42c86150c423acc4cb8f6105c639ac60b89d7186632f456887f7123e2d6470c85e717663e8c4048f071b4212d425b84ad21861e0c81a8eb71aee41fc4b18fdf1e562efc6148f2f21393cce7558fc3217a187409b81390c4e18ac5048b0d0ede36b44228f4b1212220c5dc8dcb1632401c75c866f10b218b44cb861f1ec2188430a86291e6618ac31482e30c4e3f0c13290bd0c3a04dc337862d0c3e3d8431086151d16256c28985eb198a33fc65e8b451d7a363463e8bc71ab239a40de8e751b5e08b411582331efa2a740aa8d691682020c6c04e8b923e2424441861d185a2164422876f0c2a42f47b0861f0c4e18b409c866f026e2c343158fc31d5618a45ac903f109a21847cc8913124e36b47a58bb91b962c648038eb91f463a2c40482e31cd6275c4f48a09132e188455290c7110618746168859108a1dbc30a90bd1ec2187c313862d027219bc09b8b0d0c563f0c755862916b240fc42688611f3224246d68dcb1632401c5528f4b17723ae448f8fa31d160b8c73589d713d228244cb8fe70f062bb484250c78fee368486389631b6238fc4fc89fb1dd239446ef82bf20262afa799c62512b2304c48f8fa316b23ccc6628809169230843fb8783206a2ce45d74b5985c6032c01f80e3031a2d6456c81191ee2396c7fc838d208a308407c806517f231047a4815a998b18b42ab85130bd613546628cff071e3252755d0bd161a187c7b086210c2a186460b876f1b5a21147a5890911062ee46e5861d1632401c75c86210c5a187c3158fc3161a18647f388590fea3aac4898ad51c3e171c30a8341093e1e0c617841119c2189c13290bd141230b44cb862913d20b8c8158619093e0d045ac90a0a05720247128faf20562c2c48f90c912ca436c4ad85570a2617ac26a8d11206e318473c8f77007606f463e4c178c5a15b46198b489f8718745048b0d0ede36b44228f4b1212220c5dc8dcb1632401c75c89970c2a185c3c08ea3187618643fb8fa91f8641fc489902b15aa387c7b68baf0c2a185c586862d0c3e12d485e8f61182e15b42fe8f0718662b4470c4c1791061dbc6d688451b96187458c90070c2a185c7518b0d0c5a30ec30c87810fee3ea47e1890912262b54310907f20563db47a58bb91d72387c42c861f096a0e3475390bd026e04e4313862b141230b44cb8f610c5227a41718e6b13ae305c4f486290c5a185c61d8619071a2c144ad8f331c552c164b190b6982f202448f8c1712ca2c144ad8557199e144c2f584d5214640dc74c4b059bbe38fa586c623161a42f430f8f610c562c1430d8e631bd630d2582c95b0c3642f47b086271212220c30e8c2d10b221143b78dad10162e2442688611f32244c6e58b19200e2b547a58bb91d72387c586862b05ce00fc0c6862d0c422a9458290571b26038c77b8629209e41ec5b6856d15d638d46b785af1de2363c4b19001123e249a6c7c62d0c5215b462989e71412265c85189d70b0e32f2582c61b217a187c31389971212220c30e8c2d10b221143b78dad10162e2442688611f32244c6e58b19200e2b547a58bb91d72387c58681370c56282430c87f51b42247c56c8b050c3642f47b08d8f165642aa582c62913ce314c4b78b04961b2c343114f479e8e279a586c62b123e42f430e8909110630b442c88450c361dbc6d6880b171221344308f991226372c58c900715aa1e0430a86171d462f2c5868faf161640ac30f838d1e962ee475c8e1f0c5a265c7b08a091aee34c450490bd0c3a24244418c2d10b2211430d876f1b5a202c5c4884d10c23e644898dcb1632401c56a87810c2a185c7518bcb161a3ebc585902b1e962ee475c8e1f132e3d845db895b1cc6345c4f486190fee2e3c80f89d712ca2bba5dbc76f1b5a21147a5890911062ee46e5861d1632401c75c8c2d10b2186c4058b89109a21847cc891315aa387c3c086150c2e3a8c5e58b0d1f5e2c2c6bb902b0c3e0e343168997217a3d844b18bbf1e5e2dac5db856d0bfa30cc7e04d318c52279c629856d17a617f44ad8963177e34c46148e53203e1fdc6198dba976f2424441861d185a2164422861b0ede36b44058b89109a21847cc89131b962c648038ad50f02185430b8ea317962c347d78b0b2056258c5df8f4b17723ae470f8d771412247c4cb89e91e4e30a485b8e52975f18946678dc117793f066dd86190fee3f047a34cff8c5a33fc6824f9d98523c9a7e0d01f185142f685e862a9e4f3cbc6988b6b1e4e275c84e4ec99d92) (ReplayFast.packedGroup 6 0x28244eb888320fe245456a8e1f1dc23ffc7e4900d1b713b866f690b31bf618743b78dad108a372c58c8d87207e213480c88090c52187c7f587f71b42216443090c517f6220c83f891515aa3d2c6da8f451c3e31244eb8a090c2a3a8c6168cd313d241dc6649001123e3db46ec896f12ca3b827f5cc3b0c29361e6f690b30c5237ec30e861f1b0e186466e8bfb1bf6187430f8ded2166361c5ed86150c523cc430c80e3195232ac30b838d096a3a9c7e48fff0ede36b44228dcb1632220c8038c2d10b21fdc5d9884d10c23e643c08fa920fe245456a8e851e8a387c4f4899713ae40344b78f6d1b7e38f47958f2f1b9a3ecc5008dab16b636a45048cae995731a46554d878c52032c1718bfb1e62185424f84111b0e3fac59b8c3b0c292cde30b8265007e2cdc63490250232113c7c986171952339c5f64f939d523eb47c98e5b18fa3cf47604feb8c2a10446c3849f01960b8c5fd8f31150e2a2c01b8feb152a30ec30a4a958c2e09946349025152a046463e8c4f1e7a113c70890931a25361e0c68cef0c2d42ce30f862d216618526f6c62905c62fec79882591bf6187430f86150c3637b40d7826b059e34f473880cb18da185c6c3861b17f618541008bdb03d63b546778aa09b0f31646c38bfb1e6239c430b861b18da0b3c13582e30c2a2c9c76a8c3919de2fa26c3c6191b0e319c5a08f6102723cd47b48be89bdb37ec422861b0ede36b44058b89109a372c7248bfb0c523cc47a5861d0c3e18b44eb8ded08de216480c8c2d1ce221847558db51e2e3d1485b8619164e256c6098a09110625bc6fd861d185a27a45fd8faf122a2b5462f8997156640344b150b78c2a187c5fd86291e6237ec30e862d1bda11bc7388617071a186c065830f1ec20b8c12c82d7061a038c6548d9318823bb485b85130bd6316c6808b6f0bf617e45478a7ea16f37b430d862d0c3e11bc6fd88450ede36b44058b89109a2164430861d185a2fec3148f311ce23aac78b8bcb1106393c80989151b96392480c8ad512b6317c7a58db51e8a387c4ad8bfb0c5227a485b900d12c52a3e2f58615071a18a45fd8a8f03f606ec0d48ec31a7e3f1c0f58eb309aa155c66c8fad0b2e2d5c2df8ce494ff316453f8c271a760ae46e3828b1d2a318a53fc61d168239fc53f823105fa2d4459e4ded97f618a47988dfb0c3a37b46fd88450c361dbc6d6880b171221346e58e490c522fec7988cd304b23d2c30e861f13d218b430a82d71c9e038c6208cbd0bd6256c5658859203230b47388ca91b26220c4308eab1b6a3e647d786170f023d1448a8ea3071a304c56a8c5f203a2e8458987f7199240044b190b69bdb18646f6861f0c362c9c30a849f0c520b8c5fd8f3104b237ec30e862d071a320c7ab80cb1ed22d8465d803d18fa2a7c6af841517f233fc75e8eaf19162b7413a8f3d1bfe2f1c02e8ef29bdb39c430b4f578c5a33e454c851d1ead40766408f371a992b2e6fd862d17f60b5c30d80e3188232f42f58c810c3a0c3431482e31e62096430f860115323a947b78acb203a37ec30f8bfb04b20b5c316861b01c631043008f6f15963a9454c8cbd0bd6320430e830d0c520b8c7988615071a3d5c6f68bdb18de3bb413a8d4d17423cf473282d702a6054455b906d155606a40f5802b1e79399601e8e64a03b185c80e9083166e2b8476b8f831981353630e805d027235326fdc6150c3e37ec30d862d0c2a187c24e84650c522fec2f68cbd1b1a15d42bb8eb519b618646af862d08ca17b465e85750aee3ad420a8e15210e42246528f7519ea33fc30b8c15019606347c34d258b0615fc6924cf18c5a14742ba8f589a8306a46a04dc78c360bac6e38cf1194130164cb8bbc9eeb18b47ba8c05155d3296252862d155e0da46524f31834a3cc2770c99715654296852903e961b3cf47764cc18c32186c6608bdb16812fee3118bfb0c560c443134bfb97f61884586861f1dc2185485e8f6119892fee5fd862a9ed306347b48e0097f72fec3138b0d0c2a3a6c30d8dfb0c3d3a6e3b78dad1d36210c7a58dcb132e18b458685ed12b642f47b089090c421854173861f093a326c5048dfb197a202c4418d8d0ada15dc2ba8c4117122ee43148eb51c9221347bf8f97200e21645bd8eb91b2234cc6c988611d5632847488c131c9e3e3c30b878112de3f9471a8aa71d4636fc4898aa5211a3f7274dcb0d0c2a3a6c30d8dfb0c3d3a6e3168b0d1d36187c3008f7f1e3e18a27bfc6150c422c347bf8dfb1e0234cc30b4e9b961a18b430f8e9b0c2a188458690bd0c3e36447278a09093a326c09f886d0ede36b442c8b9d1212220c5dc82e7132e18b42f6895b1ec23e444eb8dfb197a202c699856d17122ddc5e589e9200e376c4b78eb9154a304c83c4e9b8c5217f478f4d91893a326c30c83410b8e364430b8e9b17c218a27e1c76f0c2a185c3c08ea317753aae405861b0c2a185c7519004961b18ac31383110c4618b458686150c3e42cc58690bd0c363aac01f8fc30c560b9c0718e289f8718b47e186290ada2c3430f90bd1ec2188430a86190682171c8354eab8ede36b44228f4b1212220c5dc8dcb0c36202c5c48e49200e3ae47e1862917a6256c6098625161a18b450489e7123e21344cb86150c2e1e045e58ea31d56393c8018aa51aee2b5c3fb8adf12c62efc7938af712de25da755c6150c3e)))) (q (q (ReplayFast.packedGroup 6 0x3a5271cce391dc53f565fd861504b23cb27facff51fa92b9e6678ae69bdb37b431583110c4d2e8e5d18d95122a33225c4cdad171240fa82ace2d20aa308a6d5ca031b55419e5019066996f280c65b4dc19402419a6e1c9dd13d937964ed8de49b4f28246d35047a08e370a609cc131b8536fe8238dbe95cf2b9c6e05001a00225926eccdd90c4535366a68624a00b40148604c0985c63022568cad10c592c8e59186269e87086c7a14d1ba14a202c6ce8d1b0c3637547418e969fd3385c7764ded8c4e37b4312861f1fd2186c67c86190c562c9c3114fe99fd2185430b8f531bda189466789590c5a37ec2f5861f0a263cfc30e876f1b5a21146e58b191fd21e0430a86171d46429442690191e9636d442c8861185a220c7cc8f45182630ec3fb8fa920fe24545998dc11d1218945048c049ea730ec30c4fe99bda25646fd861d0ede36b44228dcb0c5a18942f5861f0a263cfc58c8f4b1fd2410442690191b6a185430c84111ea6127c723890b1d72304c42c886119322fec3158a09185a333c4f486290c46247c5bf8e6719a609945938fa31f9238946c58f171cae258c67e85750aee3ad46af86150c5a15d430c849f08ea2ffc19a8f8113ae265c8514cfd8c32104430a849f0c5a18942f58bfb19fa30447b08473162a2d3c7908e5f1d6a3aa47c284cd073e31727f4c62b1bf618743168ded0c4a17ac30f85131e7e30b442c86151ea621143148bfb0ede2dfc7338c591fd234046fd86150c5a37b431285130bd63d4c314862b17f6399c7f4861d0c3e3cfc5bf8c5912b21dbc6d688451b962c6444190071e9636d476e8c130c460b8c48f82d7185a21646c68c4119b63c2c404903f109a21847cc90391d1a330c7b0902d0c4a1dbc30a8e891cae404c721855719aa36847018b210fee397c24f80f31d423f12816c963132e40b2661cded0c4a25646fd861d0ede36b44228dcb0c5a17ac30f85131e7e2c643148bfb1106401c7a58db51dba304c48f8c2d10b218ac6c68cdb207e21344308f992072188c74686150aee15d475a82e31e163d4c7338fe919862c6c3c18bab20263a244b189972059340667e8d0118223d8463a8f79217231447448ded0c4a333c4ac8dfb0c3a1dbc6d688451b9618b42f5861f0a263cfc58c862917f6220c8038f4b1b6a3b74609891f185a21643158f6116fe399c62c8c75217240e43118e8d1b8228244cb8bbc98a320243168dfb0c4a17ac2898d010bf217ec441861d0c3e3cfc61688590c2a3d4c422876f1f5e404c62890cca05b18946678dc1141240b47978e811ba625bc4bb50cd8c4621143b78615219a2e6c6ba8e9d193a31345a085b507de170469e8c8e99f3187c6fd862d1bda18942898cf90bd618743148bfb0c36032c7558cdb216635e409c8bce9d5737ec30e876f1b5a21146e5861f0c5a37b4312851319f22c647a5861b10162e2442690191b6a216443086291c9e30b466789590c2a185c3c08eab1d463c5c7a28c130c56282466e888313ae3ebc48a8ad518be188c48f8dc51d122c9c4b187f7205a37646ef903d213a2e944b78ddc9bdb37b43154d8792de368a6f6cded0c4542ce7e58fd297d71dbc3fa8da110b221145f54ded97f609643b78dad1bf621147a58dcb0c3a187c4f486151bda42cc42c8b19185a361c404903f109a218480c8db51fd618643fa8c991c4a127c2088ce11b423c5c7a28cab0c2e1e0c13288832026245456a8e1f218a3ffc7e489971fa20e4455e896f1b7e2824806891f1eda36e471e89d71e4e06bc18082cf1e4a3cb44bb8ea912c62594225895b2022376466282271f3e332a7e8cded1bf6185430f8feb193243147e48fff216618743b78dad108a372c58c8d87207e213480c885910c230b47128f1710121fd46d0861919c232ac30b88832026245456a8f4b1b6a3d1470f8411093e18a45fd89e919d63f447b08a09168e171c1a08bdf190e2dc47338e89089e31645e480651f9e275c6dc4b47941237b48598dfb0c3a1dbc6d688451b962c646c3903f109a406442c8861185a3fac7128f1710121fd46d0861919c218b430f8cab0c2e220c809891515aa3d2c6da8f451c3e185464c90c51ffe18a424f896f1b7e10447e8830d132e31a4187878305c62fec798825913d2242c5a38f6d1c7a3cbc7938b6b1e4a25dc4b1896512b62e1c2f58c9113ae06bc13582cf1d8a31ac6928de7152e316c56450c59956185c3148b7f17f532ae30a8feb0c3230ec6f64feb97f618a47988dfb0c3a32a47f58c6919553fae30b8ded216637ec30e876f1b5a21146e58b191b0e40fc42690191e9636d440486290c3e3fac3fb8da110b221848628f45096a18541c68bfb1e621e047538c491b323ffc7e48cb911062dd483f891515aa387c4cb8caf1a7a3d32657c9d7122a27a4744896f1eda36fc71e8f2f16d637347d98a011b562d6c6d48a09195d32e6624861f1bda12d430a838d197132ae70b8caa9b331e046f690b31bf618743b78dad108a372c58c8d87207e213480c8f4b1b6a20247f587f710b221848628f450c2a3a8c5fd8c2d04b227a483b90cb1b32275c48a8ad51c3e265c48f8e8912de3db44418dd912ca28245594c498c2a187c1c68ded096a3a9c3c090b31bf618743b78dad108a372c58c8d87207e213480c8f4b1b6a20243148feb0fee368442c8861218a3d145fd89e91892) (q (ReplayFast.packedGroup 6 0x3e2c7c48cb316e233dc6054ec38c4a320478f8e7f17f618ac79882e30c3a32a4186825905ae37b47dc8ec31f6e3cdc62c8183167a3fa468f830f20da0a541468d191a8e3a541148be29f2330f47c880e9178e3b327c8c6230c560b8c5fd861905ae3c7c30e8ded1f223bb41878ee705322cc40b5907318b234bc5cf4bd79bda32246688ee30b0e314a6a6c0e91f993cde5fd862504b2320478f8f371a9933466688bd697a733445e94f7999a23de274fccd11d3d4116668904496bf33445af4dc399a2370a737ccd11cdd42be66890ae9e8f33447a34cf199a233c267fccd119fd2b466688ad09b4b33446d24b4399a22d0a752ccd11d493b7e6688ede9d77334475d4bd999a22f62773ccd11dcd341e6688d069f2b33447ca503199a240c282cccd120b132f66688cbc9eb333447ac4c7b99a231ea60dccd1183618b2787ccd11e1d3c266688f089ed733447b54f8999a23e243164f6f99a23dba694ccd11a512d9e6688b670c59375e6688dd69c2733447094c2b99a230aa5fcccd117f12fbe6688bee97ff33445ff4ec999a23b225eeccd117b92e966688ba497cb33445f24d4b99a2352a644ccd119112a2e6688a8a9a0b33446824a8799a22a1a6b0c61f19a2188c5e986251d3e2fec313825912b612cc5f28615071a334c48f862b132e3a8c6878f1f108a18746f68c8917ae372c3b78d071ac241f482c8f6f15a2408c4418c791cb218643fb861b101639245b48e4f1b420b9c5ed9007176a38d481c8f3b12de36fc71e8f2f1d023d1c79289771fea36543c08f5d15b238dc5678b409b5b18541c6861e9a1f343c3c18f1f108a1dbc6d68d1b0fee2b8c66887830c2a41f442c4ae395c638ca68dcd1b1e3e21143b78bb31c662fcc30d880b1c9e411a571cae31fad346e6688d0f0f063c7c422876f0c2a18643fa8bb31c6641f442c4d0f99a23c7c422862b0ede343c30b86271a363a5c74e8c0d208233446f686151d2e423c3cc8d0f0c2e1e5c7828e091a3618ac3138f1f108a32245eb8bf31c6638b45758ccb1dc5410630c87f5208233847198bf510b240cc404861f0c462b6474f8b40999733445fd86171f9637b463d86251e3e18746348fd297e733446f68c8917ae185442c861f17ca2b4475290229d2f334468d8f1f108a1dbc30a8e97214a1fdc71988590c3e127c7874d1b9a1e185c78f88450ede202c68d8b891c662164668861b031a18ac313861f17ca37b430a908f0f321e5c7828e0915d632245eb8cff1d4a2fcc668862b0c3e37b46448ea517ca2fec30a83f907fe11e46658eb51ac238747038c7920852fce6b782e501962fcc6688bfb010602247844bf397e639f46bd8619183e2c6a687cf1f108a1dbc30a8ea31a363a5c61d87f699a333443135093a126343a832c03f20c941b60158bfa98873d546214cc9999241b2573cae7182540565b590149f67211430e8859185a3eca80ad0151ba2419c6d44ef192de3bc2668c3110c55415640590550c321fdc30d880b1c9e33425d8cbb10c31333e3c08dd8984b3ad461250479b422fd26dfc96f1b7d410e30c8f1f0c3a02cc8214dcd93ae3cbc6e48c5393ce18a44eb8c531b9936fe6df9047199e2d52609c95b12de304a82dc85920b53ece7198fb2962f188c1008b1699af04dc66b4cb38c4632cc7a04ef19de22d347f74fe38c3a3a5417e906c95cb3c7c30e86210c4a06a45728fe29f67220c7cc4cd799ae31f26e6cdcd1f6636a2621cef91a0637046d4cda91886369a7dbcf1f1f6d2fae78f8bea9fd33fa43154e8f9e3e3a3a869c31121a618b2822c61f208a18b25f3c2f917ce18b282cd05918653fd67fa862296d339247428b6897a72f4c6f64bb18fea2ec26d4cda916b5372e78f88450ede36b46e54a9998a637b26d4cc431b513de67bc862c9d3f3a7c3164b5f96be18b275dcebb0c592f665ec862c9dcf3b9c3164d079a0e18b27cacf950c593c3e787862c9e133c243164f6b9ed618b2694cd290c59384e709862c985730ac3164bf997f218b25f7cbef0c593b2628e862ca0b315e43164bdd8a3e18b25d2c5d70c5932262b6862c951717a43164a8788e618b2621cc430c553d067a08a8715163222621c3110c4d2d7e2fe85cf16bd2ffe5ff862c9b4737746d18c431749411623990449ef33d842378f7895d72bac17386229a97179c3164b818c4a2fec0d48b811a9540c6316860120613a7e74f861b096211bc300862b17ba106420d8bf920b233fa5eecf070c293a7e74f86170c4e09945ee8b730c560c445fd8ded1e123b225eec62b17f63a7c30b8bdd0c4e0994173803f0c2a11bc7038ded1d922a6428e8f09204630fc5608ac30c323efc08d82d71a593a7e78f861d0c2a0e345fd8e9f0c3202cc08d8df297cf15b45f34bb19762186c4048ce119a134e66f68e091dc6137c70c86150c32127c69c4f1f9e3e18ac18886269a7318646f686151a723b8c22584df1b2d34e669c8dec9e3f187c6f6862d0bfa3c7c3154fe1923e3cea6b5c439086a35aa7facff31fea3f847f64b0d961a18aa668d03319a12c361718b0c9e8f3d1c7374dab835e337c5e14dc39b8637446d58cb716b539be80a8dd11b4e2d6c6d490679b82419c7378e4aa15f40544eb8c53215d32de6d48cb713fa39bc6f14fb39f663702668cbf519a12e5e4b79001a0022efc4bb8b96a15b301c8564cc98582) (ReplayFast.packedGroup 6 0x18746b08b191a1e30b45e08db511063e647a2895b123e3cec6098d050c3618ac31182e701c6265c636862510162fec3b78a9102ce046c6468d1f186e2b1c02e803d0f022f2c7478ff5177e30e25a0ce3516822b644b790051c7a3ebc7978ff512ee3c947a34c39961a3732636c6271e3e1874682861b0c5631b46f68c7b0c4a0c045fd81af059e3224668861504b230e430f838d15a23bbc6bd80e301de0b1471090530c322f1c7668a8716962aec6fc849f1e5a418c55c8bd1167e380c5ca83cb076e0ecc1da8af117de325c61e84fd15a53bbe6f68c8919a218ac30f8ad10c2a0e345fd8f1f0c3a31ec61c862504b20c040d782cf1a0a186c31182e71dde09ec66f803d186e402c315861f168a2dec2c585890c46341430d803d05ce2fec6f68c7b0c4a096478f861d060206bc1678f6117fe355483686191faa345479c812f178a2d046158c31049e2e02805d059201630fc55c861920db41b45628dee96f737b46448cd119e22ffc65e504f9a0a202c30d8f1f0c3a3584616888317d52bf63158d050c36038c30a8983130a3c547ff8e350a9e091c6f78afd209e30dc5bd8cf29a0b34147b086150c3e0e346f68cd1208a30845fc8cfe9a0b34145fd861f17a6189431382591e3e21146e58ba70c3a358458c8d0f185a2f046da88831f323d144ad891f1e76304c311862b0c2a30ec30c8997096a0e346f68c8919a241145688b5f19e23b7c7a18e19168a360c63c8c711d02185461d86191ac2187c5e986251e3e12d41c68ded191233445688b5f19e238646c18c7918e2189c7a18a830c562fec12c861d1b962c646878c2d1782220c7cc895b123e3cec31182d70fee21644228bbf1fea3ebc7e18c692106385c7678e3521a93a067978e8118a606bc1808c392196337c5d48ab715d22f0a5afc61f1bda32246688ad11a0a2f4c78f88451b962e9c30e8d611632343c6168bc11b6a220c7cc8f4512b6247c79d8c1317f6188c6698615132e2d7c25a838d15162e9430f8bd30c4a358478f8615187618646408e7f150637b46448cd115a20e348228d0517f6189c12c88451b962e9c30e8b191a1e30b45e08db511063e647a2895b123e3cec60986230c560b5c4cb84b518f231c48248fb7165e3d9c78f861d1b962c646878c2d17823e645e9895b123e3cec3118bfb0c56186416b86250fee21644228bbf1fea3ebc7e18c691c2e3f3459e8ecf1c6a409a7b3cf2f1d022f5c62984df01723d9c61c904b167e38647018e171f5a41b41a78e1b1a5a41bc5e684fd1c76324a5d2cd8319d638645d284df16863b8c5ec8c570b0e275c7958c531e5e2efc7f68e5512163c3427e8d629507187c6f68c8919a22b4430a838d208a34143158c3b0c32189c5fd8bd30c4a096478f88451b962e9c30e8d611632343c6168bc11b6a220c7cc8f4512b6247c79d8c130c46334c16b89970fee12d442c8b4b034a086459f8e191752360c63c8c711506275c7958c531e5e2efc7f68ff51caa3ebc4858fc3165e099471b903b0122320473f9049163a00b477d503b8c3e185425a838d1b06128c24c834f1a0a2f4c78f88451b962e9c30e8d611632343c6168bc11b6a220c7cc8f4512b6247c79d8c1317f6188c66989971bda2d7c64489d71e56314c7978bbf1fda39544858e1b09fa13fc27d84f9164a165c81d8c7f19f63c646ab4a839e3e31c45418a850c3a18ac5fd830119be432c8388ab69a0b187c30a838d1bda32246688d051ebe3d8456890289ebf3d7c6828bfb0c3e2f4c312862b0c4e188c7988f1f0c3a185461d8619195237b45af84b5071a32246688c8115163b0c8228ad1167e38645a2834f1c36360c59e84ff09f631e46348c391aa238c477383c917193d7e3158615187618644cb861f17a63c7c4228dcb174e18746b08b191a1e30b45e08db511063e647a2895b123e3cec60988590fee2fec31286270c463cc412c8ca91bda32246688f591bae420c7e18faf1fea2efc7978e81096a0e346828bdd1c32360c2518b5f1532411476f8b451c622cf41e48b8d074230e47af89d71df236a46e08d031eaa404427f84fb0b2d34166f68cd10c3e33c426f8ec90c4e188c5e986250c2a30ec30c8b5f071a322478f8bfb1a0a3d847618edb099613f427f85011a9616bc1fb85a70b9a3e546398d631c0631e47c58ee71f11352e30f8bd30c2a30ec30c86230c4e37b46688cf11d9232246828f611d862fec76d850109fe13f4265862519023c7c73f8a8b0c560b8c5af84b5071a352c34583791966187c5e986151876186431186271bda33446788ec317f63b2476d850109fe13f427c84cb0c4a320478f8e7f1516137c30e862b19520c3412c8b5f071a0f2c63f8b8d16a63e445c54cb398e6358c7018c791f163e246388ee719662de26a5c61f17a6185461d86190c46189c6f68cd119e23b246448d051ec23b0c5af84b5071a352c3128c811e3e186473f8ded09be3b24579861d0c5632a41868bfb04b22bfc5a985ad099238347dc84f9171613f427f85011f213ee63128c811e3e186473f8a8b17f618ac3118f310c3a32a412c86151f7213d47db8f3718b213dc63c8b3d1c2e347c5be8cad1f9a380c5c88cf718ee359a6a5cc7f17a618946f68cd119e2320478f8ec9191234147b08e7f1516352c311862b05c62fec30a8edb099613f42808d6318e631e424c8e0318e2))) (q (ReplayFast.packedGroup 6 0x3a1c2d686150b5e32743138d050c2e188c132862b17f61e0c78f88450c3a3224668876f1106367478f88451a0a1e0c3b78ded1d0e16b430a85af193a220c30e8ce10c3230b47278faf17e62e6a6cecd9d101235b456c82e7162e3ef47d78dbd1a0a185c01f862b05ce187c31387831e3e21143b78615093e10446c18b7321a6063442c8ab1177635943fa4dbd8fee2fcc5dd4d9d8c3e220c68287831e3e211430e8ded19121dbc6ce8dbd1d4a404a743c6230c562fec3138d050f06185c78f88450c3a37b46448cd10ede3b8c5ca84dd09be2bac4048883181236f46038e87169e30b45e28faf1eee2e6c73d8d48981337b426e8b950c4618ac5fd8d050c2e322460486149b7b220c30f8d050f063c7c422861d0ede18546ce8dbd20261fdc6948be509623092604d009193a07ec6048f76a02b256c7fa8ff3177e3d545cb90149abb35745734ba79a1e3c7c30e8c2d1f31425e68287831e3e21143b790969a0b188c6828f1f108a372c5d3861d1ac22c646878c2d178236d43b7880b17123ecc7a28c6d13ae37b463d895b123e3cec609899720ea3cac54c5075a0ea247c682861b0c560b9c5fd8cd31e3e35843b7880b171239fc7d98ded18f6256c312861d1fda3fd472a904f12161e043138ed318d200fc132825104322f1c82990171a892a664cb8f1f0c3a372c6b08b191a1e30b45e0876f1a0a202c5c48fb31bda31ec4ad891f1e762efc797899718da275c54c8ef918a636a46e08d031d4625bc4bb4ea39a0a358483a891f0ede202c73f87f51bda31ec4ad86251e3e187461688590c2a3a8c422862b1eaa3c944c189851e2a091c7638627043239c44418ccea0eb189c6f68c7b1e3e21146e58ba70c3a358458c8d0f185a2f046da876f1a0a202c5c48e7f1f663d144ad891f1e76304c5fd8cd318da275c31282590c3e41d46e48ded19a218ac83a8cf119022d2c5fd8c7b0c4a0964682861b05ce3c7c30e8ed3031a31a401f82651dca396c8298c371586076c5544dc98f02413c7fa8bbf1b9237b46688cf109be3b2473f861918da32245fd86151db60d042e384cb09f213f482f8ce317fa31fc7018b8b0a9e3daa6e4cdc91bda31ec4ad8f1f1ac21dbc682880b171239fc7d9891f121639547f68883209e40446ef896f1bb941d66f68c7b1e3e21146e58ba70c3a358458c8d0f185a2f046da876f1a0a202c5c48e7f0fea3ecc7a2895b123e3cec6098c6d13ae2fec669862b20ea2efc6e486151106189442c8ea3153233bc7988e710f02413c4b78ff3168a37648008997188533be6f68c7b1e3e21146e58ba70c3a358458c8d0f185a2f046da876f1a0a202c5c48fb31e8a256c48f8f3b182631b45fd8cd320ea2efc4cb8dcc968b3c7c30e8ded18f618945a2805d1a0a186c6b080cb0c2a18ac30f8e7f0c3232246688ad11c2a33bc61f8bff093e37c46d6830f17f60964186881d20ee301c78d812b1f4e2b6c7b28d409bbb3c7c6b0876f1a0a202c5c48e7f0fea3ecc48f904f1fe618746e58b191a1e30b45e08ded18f6256c79d8c6d13ae216430a8ea3108a2a6448590112002377477c8da91b82340c8568da2a0eb39fc30c86150c3e37b46448cd115a2385483a8c3f17fe0e344418f1f1ac21dbc682880b17123ecc63d895b0c3618746168bfb1fda3fd472a8beb12161e0464f8e1b077213f46714b459cfe186430a862b0c3e30fc5ff8335168a37b46448cd115a2385424f8d050c360b9c5fd8c7b0c4a3c7c30e8f311e7a414c59e90931c1530fe6f68c8919a2187c5688615071a39fc30c9059187d36b66f68c8919a22b4430a838d1cfe18647b090591c9939fe3158ded19a239fc7b08cff0c4e0c3c5fd8c7b0c4a09641868c891ede36b430a905917ba30fc78f861d197a341430d80e305ae188c1738be71b0a41b402f8ecb16123daa5f3cf1f0c3a372c6b08b191a1e30b45e08ded18f6256c73f88831f322114682876f10b23d846688cff1b5a185482c8bdd187e3f845fd862319a61fdc30d8e4f1d46202c5f3878117463fb45df8ba71b6a3d14609862b0272038c4cb8c6d18712f9e3158ded19a239fc7b08cff0c4e0c3c5fd8c7b0c4a09641868c891ede36b430a905917ba30fc78f861d17ce04dc682861b01c60b5c7e6818d007e300c66b8ecd1dee017c0a081431e9e306273fcd050c3618ac0718bfb132e31b44eb8ded18f6256c312880b1e3e21146e58ba70c3a358458c8d0f185a2f046da86151912334454c876f0c3e220c1c68f991e8a39fc64082fd05fe341c7ac8b7b1bae189c12c830f0c46247c66982e71b263cec6098f2b15ca186c75f8c37023a3d6c74a82611ea12b965728ded19a233c430a838d18da32245fd8f471f56384c2e384fd09f62c948344ae592162b9472a8fed177e3cbc618803f0f022f2c57e8e8f20223d546818da51bca37844b78ddc9863188c30d8c37023a3d6c74a826118613d1e63689d70c56265c6f68c7b1e3e21146e58ba70c3a358458c8d0f185a2f046da8f991e8a256c79d8c131e56341430d8e4f01c6202c42c86151d461dbc3fb904d1f5e3fd45df8f2f1b9a3d1c7688ccf1ea939fe6f68c7b0c4a358478f8e7f108a372c5d3861d1632343c6168bc11b6a220c7cc8f450c56265c63689d712b63414405861b10b218547518623123e364c79d8c131e56189c5a08ded18f63c7c4228dcb174e) (q (ReplayFast.packedGroup 6 0x341430b8ea5031a18ac3138f1f0c3a2f4c3128c6917f637b45758c8919a23f2c0718fd31ae2326430d8f1f108a1dbc4058b890c3a220c82d8dcb1c92401c5e9895b1bda16c42d78c8d169a3f844b78e3c9ae335c46b78cbf16da2e0c01f862297d72fac7f08bbf123e3fd2826cf1f108a372c3b78c9910162e2431388831d0a39248038f450c36341430b861d17a618946348c2d12b62fec30c904d1f963f4c7d78fe11826337c6e68bbf123e3fd266fcbfb1932186c3138d050c2e3f2c3158fd317a618946f68aeb1912334466f8dab1f1e16c47d04ea58c3e3a9474f86229d4b34143c1862b11063c7c4228c991d4a41546e5876f10162e2472490070c3a186c5e9895b1fc22fec5ed8e3512de38f478f88451b961dbc64c880b171218ac31388831d0a39248038d050f063a9482a8f450c2e187430d861f17a6256c6f68c8919a22f947b78bfb0c4a2f6c4b78e35166a18640718fcb132e188c71b8e9300fa337c61c4ea58c3e37b46448ea517ca33445688e0f1de9326630f861519322f942588f071bda32246688ad11d4a386264ccbfb17a618943158c990c4e188c7988d050c2e375c12c90831a0a185c3158bfb1932399c3138b7f1e3e187462c8bd30c4a375c31182651e620b8c54080c9026e3b646858aad1c6d375e5e98625193218ac5fd86271a0a185c78f861d1bda322466886151bae087410c8f591902188c5bf8e6705c6099470b8619093e104467f90311ec2316476c8c850c562fec31386231a0a185c64c8e6716fe3c7c30e8c59061e09941718ded01922d9c148829b060634341868e95031234dc7ed4ed99a0a185c6f6829b1db134de0558d37159a3482556cd050c2e3c7c30e808f01162ab270bc6270432087464c862b17f6385c6a68b0c99332fec3138bd30c4a341430b862304ca18ac78f861d1bda32246688c991a9a41647b08cff1ede32f4784807d18fa06947438cdf0b0e38e2743cbd312b6247c7438883174e3fd478f88451b961dbc687903f1c92401c79d8bbf1fe62fec3118cd316d240e46ae89971b99416630f8bd312b6247c7438883174e3fd478f88451b961dbc687903f1c92401c79d8bbf1fe62fec3118cd316d240e46ae8c99132e37b46448cd115a2189c31282591a0a185c1329059123e3a1c4418f0f0fee2e9c7f98bfb0c46334c6e58f1f108a1dbc687903f16d2392480390391aba187c5e9895b1fea3cec5df862b1932265c7978b6b1a9a341430b862717e60b5c6f68c8919a20c3c18688090c4a09644f387830c3a2f946168c691d7606bc18080b91b56353c2d88cc91dc6405468e8c091bb2301c7228ef11cdd416667f8f6f20b23c2455e8e1900fa3e946e68d4d17f6189c31282591e3e18740d780b9219636ac5d48ae91a453aee48f8e8711062e9c7f98bfb0c46334c6e58f1f108a1dbc687903f16d2392480390391aba2f4c4ad8ff51e762efc4cb8dcc9b573c7c30e862b1b562fea787c6231932353431589970c3e37b44418f1f108a372c3b78d0f207e39248038b6917a6256c3128e8717f6334c48f86271a0a185c30e8615093e3c3c82d8c691fe63fd481c8f3b1aba2efc75d85b11b56373275dc61f082237b475d8623193235346448cd10c2a3b8c5ca84df1ec22c6a5cac61f17a6256c48f8e871e3e21143b78d0f207e18744418615093e3c3c82d8ff51b9639248038f3b177e3fcc5fd862319a62da481c8d5d0c4a189c682861718d237b43158c99132e32246688ee3172a373466f909b1fd23ed46a94d4d8c4e341430b862b1a9a2fea80ac91f1d0e3c7c422876f1a1e40fc30e888320b63fcc5fd862319a6372c5b48e49200e40e46ae8bd312b63cec4cb89e72029326630f8ded1912334456888831e3e21146e5876f1a1e40fc724900716d220245e9895b1d0e2fec3118cd3123e34143c1861d0c2a18643fa8c991762338424f8ebb082234e47f98ff520723cec7878b01160630b46ae8bbf10b232746ec8b9716d6360c75a8ceb1ad6187c30a8619093e37b475d8bd312b6247c7438d050f06343c78f884511062ec47fa87f51e1e216467088090c3a32246688ad1193234e4616876f16062c0464e8dd91b9640fc72490071e763fcc5fd862319a62e5c5b490391aba2efc5b58d831d6a33ac25b84ad1bbe279c2d585a917fe187c6f686191d762f4c4ad891f1d0e34143c18d0f1e3e21144418bb11fea1fd430a849f1e1e216467088090c3a32246688ad1193234e4616876f16062c0464e8dd91b9640fc72490071e763fcc5fd862319a62e5c5b490391aba2efc5b584df17ae33c25ffcbff066a2c7c6ad890b132e425c6c390b09ad73b8c26f8bff1ad637c2858d0b11b853ad66f686151d6a120c82c4d838c3e37b475d8bd312b6279c6448cd10c2a360c1c88eb5132e2dec26f8f551dc6161c8574d0f8c3e2f4c4ad88831d0e189c68286170c4609945fd8cd3123e279c31587831a1e3c7c422861d1bda32246688dcb0ede18545758d6d15b20b9c01f8b17181e3b8c7de85ad0b623e648048ff31fea42947248b69200e40e479d8d5d177e2b447ff8ded19a2110421f8c1a9fff3ffc3158627061e0c346828617007e0b9c5e986251e3e18745fd86151e0e06347b08c8d1aca349c7f14fff8c3232646c189971ffe0e44797896f16f62dac4bb85871e4a42ba6c1c61f093e10446c14e879bda) (ReplayFast.packedGroup 4 0x9971e3e21146e5876f1932202c5c48e490c4e220c8038e851a0a185c30e861b17a6256c3128bfb1d4a416c6348f45185a3cbc7e58fd319be37347f08c129e5f326431586270c36341430b818d1e5e01fc0778e049e5f265c6168f2f0c56341430b86271e3e187464c861b0c3e2f4c4228dcb0ede202c5c488831d0a39248038ea520b63d144ad8fe118262dac30a8859209a127c0c68ded191233445688bfb0c4a09647698b3d1696069470a8c531932186c68286171d4a063478f861d02ce02fc313862b0c3e2f4c312821917f609640d28ba91696265c42c88450ede202c5c4888320b641346f68c8919a22b44187830d15d61854139909b05363b647fe8f791c9a30545708abd164631540498bef17ee092c8404c5398a60b3c7968ea920ca188a59ec62b1a0a185c3138f1f0c3a326430d8bd30c4a31a459e906f20a602ac7588dcc9da7188c4cb8c2d1e5e18ac68286170c4e3c7c30e8c990c362f4c4228dcb0ede202c5c488831d0a39248038ea520b63d144ad8fe118262dac3128c6917f6096413282e71da6313c5e38f31034a314c1808ab9178a2ad2616cd051e3e187464c861b1d4a21143b7880b1712220c82d8c2d1b9639248038bd312b61e0c5f58c990c36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400042004804000000000000000000008000000004004000480000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400042004804000000000000000000008000000004004000480000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400042004804000000000000000000008000000004004000480000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 55, 58, 74, 86, 123, 206, 215, 218, 229, 234, 250] 0x400042004804000000000000000000008000000004004000480000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
