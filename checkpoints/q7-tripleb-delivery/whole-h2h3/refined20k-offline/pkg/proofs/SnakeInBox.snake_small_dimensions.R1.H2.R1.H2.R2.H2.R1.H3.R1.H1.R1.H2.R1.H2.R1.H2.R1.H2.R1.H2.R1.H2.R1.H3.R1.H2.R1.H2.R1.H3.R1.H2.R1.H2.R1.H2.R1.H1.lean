import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d236464889)) (.fork (leaf 0xc21742681d) (leaf 0x129822))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xcf597242)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x10a163) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x87)) (.fork (leaf 0x17a2744a88d) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc05792f0)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021c437851) (leaf 0x134838))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xee1cc33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x14224446889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdcdb2362)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10aa13) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x1b62744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11b806)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x10ca17) (leaf 0xea1cc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da3946686d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea35469895)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x12620c09803)) (.fork (leaf 0x14227448821) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c72869)) (.fork (leaf 0x20220430841) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689510))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe2dbe24e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c658c3)) (.fork (leaf 0xc217c2d81f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22644a889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d639c71863)) (.fork (leaf 0xf21d42a835) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb355f2bc)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1b42682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd2d9e33a)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c31847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc3d802fe)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x17a2d44e895)) (.fork (leaf 0x1de2c45788f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13625449883) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdfdb824c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c234466851)) (.fork (leaf 0xe61ac33863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023e470881)) (.fork (leaf 0x1422744d895) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e43a859) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbc5712e0)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba16c2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x10d18f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12581a)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61bc3582b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x15224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcb58f240)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc31853) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe5dc4250)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1742a81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x138840))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb155b2b4)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a2444688b) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b635469893)) (.fork (leaf 0xde19c31827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5b036)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ee39c53867)) (.fork (leaf 0x102a03) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11e88c)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x110619430))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1a228448889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12689c)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021842e821) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x108177) (leaf 0x124e42274))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x20230440841)) (.fork (leaf 0x1622a452889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc758af)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd85a9248)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1322240c809)) (.fork (leaf 0x16629c51883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14624c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x120890)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61ec39863) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe3dc037e)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc33837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb5563234)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3384f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x1ce1bc33827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e899) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16625c49883) (leaf 0x144858))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe0dba24c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c234448851)) (.fork (leaf 0xe619c31823) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x20238460881)) (.fork (leaf 0x1ba2744d81d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128649276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11d80a)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6585b)) (.fork (leaf 0x108a0f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b44682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023c4778e9)) (.fork (leaf 0x12223c46889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x109159) (leaf 0xdbdb035e)) (leaf 0x1141bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec35863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xde13c1780f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1922a444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb215429845) (leaf 0xcd593242)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1d639c728e3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be36c6b8d3)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x14c691520))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe6dc638a)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [112, 72, 40] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6334658c3)) (.fork (leaf 0xba1542681d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13225c4a889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d439855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc738e3)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21b43582d) (leaf 0x131832))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19626c45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x122894)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x5602c)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc157b2f4)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c436831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c440871)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x143856))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdd5b3364)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021842e859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762744d81b) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d2394628a5)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8569236)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1722d41c835)) (.fork (leaf 0x1722a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e2444788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d61b435863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844e821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a473869)) (.fork (leaf 0x14622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc8589310)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x114e22442))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1de2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe35bf24e)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfe17c2d84f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22844c889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb4561234)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3584f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x123896)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc4d82302)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x107147) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a625449883) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xe05b924c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e234466851)) (.fork (leaf 0xd619c31823) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2744d88d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1021e434839) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbd5732e4)) (leaf 0x1ea2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xde1ac2784b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x11318f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdb5af24a)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x121812)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61cc29833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe65c5388)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1742681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb255d2b8)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1da1b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15a2744688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd1d9c336)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635469893)) (.fork (leaf 0xee19c31847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x6704e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc357f23c)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1d439863) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc588af) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e638c69873)) (.fork (leaf 0x340580a012223846010) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdf5b724c)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1a233464851)) (.fork (leaf 0x10218428821) (leaf 0x12c828))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023fc60881)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e43b859) (leaf 0x125643484))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba56d236)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3746d89b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xde19c27847)) (.fork (leaf 0x1d22a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd95ab248)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea35462855)) (.fork (leaf 0xf61bc35863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x18628c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec39833) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1da394668c5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2744c895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x128820)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe17c2781f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b62744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3a4728c5)) (.fork (leaf 0xfe1dc39837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6565234)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2744680d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1dc33847) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x2022043c871) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23746689d)) (.fork (leaf 0xf61dc39863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a626c49883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12789e)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae354698c3)) (.fork (leaf 0xe61ac31823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x85)) (.fork (leaf 0x17a2844e895) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbf57723a)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021c43786d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16224447889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdc5b1360)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c698c7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xce595242)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1d239c728e3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe7dc8250)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742a84d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x115197) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac738e3)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21b43584d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2b452825) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19623c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x122814)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae35469853)) (.fork (leaf 0xde1a433827) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x4e01c)) (.fork (leaf 0x13a2544681d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13c848))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc0d7a2f2)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021c436851) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16224446889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021842f851) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1dc33837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb7d68236)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da3945686d)) (.fork (leaf 0x10f18d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xda1ac3182b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x14620c11803)) (.fork (leaf 0x1822844e821) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x12622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x102151) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61dc39863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1de2fc5782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe2dbe37a)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0xc217c2781f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722844c889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d42a835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11a804)) (leaf 0x3603c0600b115c2a048030)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1da1b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15a2744888d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea15422815) (leaf 0x123816)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0xee1bc33847) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2102202402803004)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d877) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc4581300)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x101147) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c45782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16625449883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xdfdb836e)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e234466891)) (.fork (leaf 0xd619c31843) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023e460881)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e43a839) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbcd722e2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d22e454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x11018f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12589a)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ec3786b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcbd9031e)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe65c5250)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b63346588b)) (.fork (leaf 0x1ba1742a81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1d439835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb1d5c2b6)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1422741081d)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2444688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xd1d9c244)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x6604c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021f43d875) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc2d7e23c)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61dc3a873) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c45788f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a22c448889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xdedb624c)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021842c821) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ea394628a5)) (.fork (leaf 0x1021e43b875) (leaf 0x125643274))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb9d6c236)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x133836))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xba15426845)) (.fork (leaf 0x1722a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd8daa248)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ea3646a855)) (.fork (leaf 0x1d61b43584b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a473869)) (.fork (leaf 0x18624c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc9d8c240)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ba354668c5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1be17c2d81f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1762744d893) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfe1dc39867) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5d64234)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc2782f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2744680d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0xee19c23827) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422744c821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61d439833) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x15e29c4782f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16626c49883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe0dba372)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe61ac31843) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x5)) (.fork (leaf 0x1422744a88d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11d88a)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x10c16f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2b45288d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224447889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xdc5b124a)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ac3182b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x7a0d40e815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215429815) (leaf 0xcdd94242)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe75c738c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d6334658c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1b43584d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433847) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x5702e)) (.fork (leaf 0x1ba2744681d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11e80c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c428831) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16228448889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x12681c)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021842e851) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x106a0b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8d6a236)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd7da8248)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235462895)) (.fork (leaf 0xf61b43582b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12222408809)) (.fork (leaf 0x16629451883) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x18622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x120810)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61dc39833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe3dc024e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x10f1cb)) (.fork (leaf 0xbe16c2781f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x139842))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb4d62234)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21bc3582f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd45a1246)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce1bc33847) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e899) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11f80e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0xea1cc31853) (leaf 0x13583a))) (.fork (.fork (leaf 0x109147) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13625c49883) (leaf 0x146685508))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xe05b9370)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a233448851)) (.fork (leaf 0xe619c31843) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023c460881)) (.fork (leaf 0x13a26c4681d) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021e42c839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbdd742e6)) (leaf 0x1722d459835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6589b)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17a2c45688d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x114a27)) (.fork (leaf 0x11518f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xdbdb024a)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d638c6586b)) (.fork (leaf 0x19226444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x121892)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe6dc6250)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 12 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d63346584b)) (.fork (leaf 0xc217c2d84f) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ea1d439835) (leaf 0x11e635270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb2d5e2ba)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b42682d) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2744688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd259d338)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x6a054)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43a85d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc357f2fc)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1d439853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e634c59873)) (.fork (leaf 0x12e25449883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdf5b736c)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c234466891)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023f470881)) (.fork (leaf 0x10f19b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43b839) (leaf 0x125e44274))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbbd702de)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xde19c2782f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10210418821) (leaf 0xa213c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac738af)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd9dac248)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61bc35863) (leaf 0x130830))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3b47586b)) (.fork (leaf 0x13224444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe618c29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1288a0)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1be17c2781f) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x1762744d88b) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3a4728a5)) (.fork (leaf 0xee1cc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6d66234)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1131a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1ce19c23827) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e891) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x20220438841) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c578a7)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe25bd24e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbfd782ee)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c437869) (leaf 0x10e615428))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a224447889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdcdb224a)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19623445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xced96242)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1da3ac728e3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe7dc838e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x157621885598a3e13da290c8ed11de29721b9c521142a29221b8c37106e60e422abc6531485155634989150cd9154e0878111072d153e5248251152609322a6c36906ca0e422a5c08101d114e617884828a6f0dbc1b683908a6b0cfc1a283968a673b9477a447788ee348a298c4771a4114be23b8d1e8a5b11dc68e452b88ee346a206c40d187113c62068c3689df103461a44e5881a30ca270c40d1861108e2118c2a89bb108c61444d98846309a26bc4231849134e2118c22884b109460644d1884a302a267c425181113362128c068997109460244c780162ff2262c4511759130e2288baa898311445d444bf88a22e9a25ec42b1715110e2218b7a8977110c5bc4447888e2db2229c44716d5109e5ae8453084e2d3a25bc453169512b65208600895729042d54499948216a2168ca3f05a1027651f809c890f281c4e8448387e20f7a23fc0af072111ee69a87ed1a6d11de68b80011a3111d60e48a4688c726bc5238059149911260408078885f245c48c839483430684362442d948a1b0c56686c088532e0c5c280918122293a212cc010782300a211cc1f1842057e34c8a4702be1a6c5244413981e2a3c608440d985a0fb461741e197de2fb45e38a8b1791002e0058bdd17d5002e23181e108a22ebc2258ba108922e442218b810846104c2128429085a10340058ef31de22c42005c00b163d10362068b2c885b10b459b442988522d12212c42516a9104e2098b64884710bc5b941e188a2112c2158443088e2f0c5e28bb117662eb45ce8b9f17262e345bd8b6d08ea109c2118b4d169e2d2459e81e1167511d65ae80ff16ad118e228844b08562f645ed8bc7179211645df8bad173e2e2c5c18a7d170911665e48bc717622a1c5d9445388a62ce41de8b3a88a7108c59e445197460f5c5d2444b885611245c7442b88961144215842708462d7c5b08b59169a2d3c5a48b3d038e2cea228c44716dd112e2218b7c88931124223842f16e111262218b7e888f2d9c0018b6888872dd41df8b76885f104c2158b62882710942098b52884b10a42128b42885310b42148b34885b10b42178ef11dde2c3a217c00b163910b62068b2a8857104c2138b50882710942098b40884b10a42128b32885310a42158eef1dda2c32215c00b163510a62068b28884f104c2118b3e882710942098b30884b10942138eed1dd62c2a213c00b163110962068b268847104c5978423084a3ba47738b06884b002c58a4423881a2c8a209c41308463bac7748b088847002c58b4413964a103651f8b20801728ec589400980122b2c005440180122b2400543fd80122b1c00543fb80122b1400543ef80122afc005400780122aa40054005800a29b400343ed800a29ac00343d7800a29a40034003800a299c00340018002299400143c18002298c00143bf8002298400143bd8002297c00143a5948228f452c4397947e28ec52b4395947a290452a4391947628fc529438f801628e40044389801628d40044387801628c4004437f801628bc004437d944e002a197ca2500150cb650d800a8653200400343198ffe001a18bc7fd000d0c563fd800686271fe400343118fee001a187c7f5000d0c2e3f8800686131fbc00343078f9a000a172c7cb00050b8e3e4800285c31f1c00142df8f8a000a16ec7c100150b6e3df800a85b31acc00342d78d62001a15ec6af000d0ae63568006856f1aac00342b58d52001a159c6a7000d0abe3528006855b199c00142ab8c2e001a154c611000d0a9e3068006854b182c00342a38c12001a150c607000d0a362ed800285131764001427f8baa000a132c5d3000508d62e780028467172c00342318b8e001a115c5c3000d08a62e08006843716fc00342198b7a001a10ac5bb000d084e2dc80068403161400141f38b06000a0f7c57f000507862be8002838f15ec00141c5800e15e400241c3800e15dc00241bf800e15d400241bd800e15cc00241bb800e15c400241b7800e15bc00241b3800615b400041b1800615ac0004193800615a400041858006159c00041838006159400041718006158c000416f80121574005416d8aae00220b5c54b001105a629b800882cf14c400441658a5e00220b1c52d001105862638008829712fc0044149885600220a3c429001104e62138008826f0b8c002413585c20012099c2df000904c616e8004825f0b6c002412d85b2001208ec2b9000103ee15b800081f30ad400040e585660002071c2ad00110386155800881bf0a8c00440dd82e2001206cc16f000903560b6800481a305ac00240cf82d20012066c1650009032e0b180048167058400240b182720002057c137000102b609a8000815704cc00040a982620002053c12d000102960598004814702c4002408f815e0012046c0ad000901de055800480eb02a40024073814e0012037c0a5000901b6051800480d701cc000406980de0012033c06d00090196035800480c701a4002406180ce001202fc06500090176031800480970174002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x292a3a7c40114451d364118a4a86770cec5264331866229323a5c9d914a11d260048a2a8e8f2744528474593b629422f0c9d714a1167e4e98a5089f313e452844cf877e1782260c0090ab5010e4cf850f125d010602180411496167c5224447899e13045fb8bef17da1d142608bf703c22fe45ee8be1179a111c5d8862517651d1608b8a4289832f7426047439bb218046ed47418f3618220d3c1a714891ce617c830107211cde06280c307211cbe523817f02ae11d20f1ca4702a2078c0e5471d948e05440eb81d28e1f31bc37d8c708b0701a402e85828e1b26bc385c98115e625e2358c6b116b513062608be48d4f1a9c75c47018d4e3ada214c429170d1a863508b968dfb269c4c046f985d2293237ac82114951bc674989b11d291bae6c483471b1507261df836903911ba6660876919851b9e4138825133e1674522804114851b4e525831d02660c7a368c54d07ea0f9235fc70303ea0e9435dc005072d1ae667e829f19f51ade6678cd11982330c65a8aa719591ace3ac8a488c630f7454283e686430c8452545c7948603a454180e6895312a452641d183a2291a2c3c29f0f5e291c257805908e915660ad815914921ebc52344c7949a0ba420b866e89871564528440f87d6103c1f344bd894e05e42404459901a164440f429f853e1ed452344518b8e2942225ca470d2e183a215c1450c2110961d78a4e866f0cdc5264423877a161a0a2c1450d062912209ca490d1e1d943ae440d9b120d5c6c5400b88261acc20684230886307421284c3097a002c215844b08a22ff45ff8459098e2ecc5d88bef17da2e0c5c280c70c62290a263cb8b173e131c5d88bed01ea2e4a263cbad17362eac5e08bd517ba2f9a25ec4bd1776131c0f08bd08987131c0f084c317aa2fa40058bfe8d6730ec622441398b2315c3598c4708263122359c4431832137427884d19876310a221c4d10d6613045f4844309862f5a359cbfb09822f745f244c188862f4c5e88459088f109c5db4443884e12f45de442789821acc35b8443088e1ac421346b788522e22359c6a117311ac65ab805b16b11abe68480071a151ab66a180051a891aae5268d5105fe354a20dce1308363852354c6a91d16268474446a994961aa474489a31d151aa65228e8909263a2a353ceb50a1e3aca352ced508023b5a262cedd00123b7a261c4bd17821314350844b173912f626186a5085212f2352c6a11735091e1238a488d47291c0ed804d0ac909ee660827b19851a865c9809b172915fe5f68bef0cc2196c1d241cd94921a5c3d7857e8393020c03c40cb948e072406581cc8d37164c3624699932225fa342c98f12fd19ee52481550c6909461288a4889fb13f4528466f949a14d41cb866b809e15f2334ca51140e242c4e84667920624141ca465f8d7e291232ec0550661143e4f5850f14a119660fb81f90721195e3cf8287148919463288a428cab29fc112465384aa050c113464f8aa60e5c01d80f28c93144412c82228c8f056c123464583f201e2321c43d08760e4231fca4d066e29dc19d463b905a20dc1d246398a6a0c7a194c8930652222231ac255049d18ce123824d019a18be12b83968c5b022c07446198cba197c52e461792be256c4ac895d074a195c32c8a5c8c2b399c4b08e688c27263c403897a8c23088453d82248c1f1b9c523405b80b62932135ccc104d6330a306c6630cca2972305ca47149a175425385bb0662072409780cb072d182639887828c0f20141ca46058f361e0a300c8a711460e922ffc807122e25ea2f7ca91039d00a64b1896714b9009e2d389d0804b017c0128027005217bc08545f7921e24341ca45f5900e207a19ac335149917ce63a8c8a8be3330412d8cc28bdf105c52645eb84ca0ab41ca45e98fd60e522f2c6770cd9177e349894a8bbb281c2b1894e8bb73a741fd8e9e8b7b19dc1ca4329854a0ca2014c029004e009402f85bd0bb32a04083409d87c22ae41ee4029813616f4031801d003200a40128011001a02722ebcdad1b81174671083ef1c45028675f85d0813b028404e45a3957613fa25cc763149102862d180a105ab12e416a45d5949a129c19a45d390a221641ee43fd87fa3b222e8c3fd1d8d173e4ad895914b917364b48a5c8b97280c4fe8a5c8b93202440f45c78a022a8427b45c594960c24185881c8b0b29143cd82b5948a1afc15a86bc85530aa42c283a48b5f16bc52445c38a1a07ec27e45859496161418b881c8b831c7c33645bf8a1a13f22dec417149916b650785ac8b0b0aa42c245bb948e129c2b245b98dea1be452e45b7948a1b2c35f43fd9d860ff476245b38e661cc41ca45af941216b634b87588b4f215c2d345ab8e5e1cb41ca45a99216281c4a545a790aa0e520e9c1d3148d168e19c857d05a31fb416845a18d7a29122c2c31307490ca619483a484c333041308cc28b07057425081d48ae7290c3cd85728b032174397861d0bc10b9617283948aff29243948a090eb115f65268339155a0cd219cc339149915ee3948a508af3105c526409b813617fc5244577948a1e6c2b7457589f629422b9ca4311a6188c3254571949217fc04e456f948a16644cb86bc85db0bb417383908adb291c0ae84a108e915ae524815104a115a63f588888acf2244578888e8acb07345234563922624541ca4561940e29422afc64f1485) (ReplayFast.packedGroup 6 0x20b60d28a95034d20a60eb81db072d209e01a81810991102e2058a4e860b0c0c1828390904b241c4848394860f0c1c2038a4e860f235452542e385c60c1c4a548238f2a1e223eac6290f010d1e416834714951f1604380ec8f8739ac2cd47c19c8639723dfce431cad14b671a8e090a591ef66ef8df28f6f36d46e747b59b6a37223d3cd8f1b491e9623d8d788f3335946bc46af9aca35fa355c6af0d551e3e6638cda8ef7331c670471589c232c2361cc9b19611afe64d8cb689a7134c64542ed85da319a35ccc4d18cd1ac61768c608d5b313463046a98d4e39b43e28e548d4f17443e28e588ba3174435387c31c6d17462e88e448d4f1a9429687c11c151a9629587bf1be914ae26b87bd1bc1135e26b87b71b95135e26b87b51b6d135e25d87a71b4d12ee25d86b91b2112ee23d86ad1af511ee23d84bb09ae14ac696447b88f6359a25dc6a509761e9467946a58d421e6466e46a18d3e1e3c664469f89c21dec65944e189c21b0c64e44e189a61ac464644d389961aa463b44cb85da13846314449877e004c29b844885db134c2658c4e8063003c00683bd00aa0bb401846038dfe07c435f45c191fe0f0434986790b8117961e089090e6217922dac8f10c0515264db869e8a4f26dc2da4421943e1c521dcc4210771027e293809e86c715241b14427884e1f52229c42717c2114c3528bf489a7109c26986a117c5176e2ed86a68f971f2c35347cf8bb61f3a410c7cb0f9d207e7328e78903b398c73c48179cca39da40ace631ced203e71e8e50900738f472748019bfe14c23ffcdd71bd91ff66ea8dec8ff7375c6f547f99baa37aa3fbcdad1b851fd66c28d9a8fe7361c6ce47f189de35c223bcce708ed1fbe67484768fcb32fc66947e1997a334a3efccbf19a91f6e6498ca68017002c64147d9801632023eacbe109a5109e3ea842717711f565da8bce898b3b3426244f19d96131226ececd1da113467658ed08887110c63544b7888631a2005c443001631b2223c4b718a1110e3ea84d109e21374223844318351f5625b8c548fa312dc62944c59d9e13121fecec107f91a9e75886a68f9f3abc35347019d5a1c023e6ceab0e01176e74385da8f973a142ed469b9d061a6a3e4ce810d35166e73f859a8f8f39f42cd47c59c8217463e18e328a633844298452f9c1e14ba20dce0d0ba2106c70d45d18ba238a23e1c7c10f86381c20d8e168f87174471247c19be21efe6ee87bd9b8e1ede6d987b59b461e9e6c686b99aee1ab623d8d6289df34cc27744e59a62139226ccd2f09b11aae69584d688f714ac35586ad1a5211ec69c46ad8d5a351a355c6ab1aa911de67c8476899b33dc26644bf99ea12fa357ccf1097514ae3d2852b0d5e33bc35c8cfe8d5f1abc68647a599b21e66662878f995e1dee64c86c399121ac663986a998be13862658c4a89a72fcc22944cb8d4a1aa427084d318262fc426546a9987630f2352cbdf0d432ed45e54429969210a2299cb470851131629984c50d4a3b6a262c4c51dc514ce29986a10d4a3b62350c4c51dc1176e2ed8e9b0d523a422edc5db1d491a6e34d8e990d523a3a34dc5db1d45166e2cd8e970d523a322cdc5db1d4114c6298841b1c3d14c62e88e2c8a5f14bc20d8e1c8a5f1744715452d8a5a106c70c452d8ba2389a277c4ef0a5a11ec6a0452d8d5a353a277c6ab1ab9139627284ef08f634fa277c6ad1a9913963558d5a89b31364272847b1a7913963568d4a89b31aac6ac44d789ae136423d8d3a89b31ab46a444d78d56355a23bc47709ae1ae468344d78d5e3452266c531099a1ae468244cd8d5e344a25fc52f097e1ae468144bf8d5e344225dc52d09761ae468044bb8d5e343a25bc4b709de111c60b84d8896f30ec620445388a6139426b84cd1829114e61d8c3e885312fc35084290976114c25b86b0883f166c0208a428317107c52641898312292c0c580d90c7115e6404880f0af20f72319c633149119161df80990c8904ee1e0817f02ae04ea200c401144501e61df807f00f112c64c084b114991a0e52286f70d3519561df80b7013201e231aca4513221a0c361461984aa050c32a86528c2f0f042f245d99492054431a458192b2256c30c86168abb0efc2c0455b853e1eda2aac3c10aa913fe1e085548357157452840098946002420a85450ab506a652281a9151a06aa27dca5109fe2af427d410b8bb2042a05ac3d701691dde27f8a5089ef13dc52845018a0229423b0c76114911d763ae8a488ebf1d7c52446ed8dda291a377c6ef148d1b163628a4487370e6c527477580021f3a3b9c00510051546200855081db03b4521464b8c96290a326c64d148512b604d84ac8d3b057c520869c8577000415d4765904e292a3b1c3c102750e661cc8a4e873b0e74527439f873e293a1d1c3a3149d0e861d08a4e8d6b0fb435a475b877e01e2073c0e7148503c60788a4281d303a452140eb81d6290a077c0ef14850c7618e8a4a89930ef401841cf839e291a18dc31b149505ce1f6817287f70fec26441cb8396291a0d7c1af148919b60d48a4480e3000c03841a5834a29120d6c1ad14890ac61e0866c8497092c524424d849a2922124c2491491001e00382b0849f093c524433386662932192c32514950c8e1918a4a863f0c7c52546c18d8229123acc6c314891d4e40e8a4a8d7b1af45224751903e))) (q (q (ReplayFast.packedGroup 6 0x280c3c48729049729241278a810495073e52381cf14ea0742517c1410506087a516c0590c1521ce525840510e5212640288489457290c01d840501dd28a61a98a5a944f0a2c10f4a25808216823cfc79f0f36039c01d8a4294470a7c14b899d0f01288614b84748ae7290c2cc85728fab1ebc3ea4a1f91f6281c4ee4a1d8c46044452148238f5e208a50dc089073d01be083806f020528662a38538942f0fd41b58884942b294450388510bc12816504874683eb31bc63881f103ea0e5a336c1a7019e19b2068c21f01a2088a08aca4b05860c92089c113022a296a0a7c13f029e1d8a41bca450d02264435e477794a21ddc21e88370c851dde528850d0eee14040ff8536906f14dc41b4a03853e1ebc12749fd8a1a0e6a06fc0e101be15924fdca4702a6075c0e749f987da0e924fbc825109127d646e88e914b927ce3118782888f14cc62e8a47148a3124467844718ca31e2443c6f1110d1f2e37887ca8d4f102c4558429113614cc353480188162002296c8ab081614b23e1c6f10f851f1e37887c68ba314cc455840b0852226c2e88e5c8837102c20d47d18a661f42355c89b0d5511ee299889b085211ec6bf44d991361362350c53308521a8467044e5913613923f8c89b0fe112de29984b693e314cc22342ed885214cc17644438a66110a3d2c4290a66226c3d247158a6610a438a469f8a6610a434f44d78852226c29984d6897710a4299889b09763692358c4290a661ac24f7c4290a661a8466d44d38a6610a426944cb8a6610a426541e18a6610a40f044e18a6610a42708cb68fb7002c3ed48218de220822edc6f10bb51f3e37887ce8d371bc434d47c98de21f22407c8ab101d200e45588028a5f102c29745318816380429849ed915638e24f5c8ab1c75148e30d861f07291276474874e8537148c24e84190536151426040f19486044401c80f093cf186c30f842e93cb056c3b149e1834e01840d649d994860fe446849d782ba093a4e2c5f1199d1a0e4c3898d14b9112e52286830b261bdc4e242e38e4a1c9c52387af0d2e0b8c1ca81f3089503b60778a6f01d92756250815908e9274e05d810893a304d41cb46c5948a1b144e2cad90cbd26ee0e58a9903a526e652183f9006a03a24dbccc104f2330a4d9ca4b068a00ec19149b1935e26024d2c2ef05e60e424d1ca510e52282c3a3499d8e5229224caca4914121a5c3b04993828a1a04113497f8c2a39ca4b9c7a30d7925b62148533099617cc269870f18b925ae14180e892d30d041a18a5a92cf14d4165833a81d7290c0758a7b01dd25960428257044d0a66521803f080a0a624b1cd75149a365c6cc895b8dd635f44a4cd5f1ad1251e6c98d950dd6357c3cc494587fa1f3405089389287129c25a88090fb3263c4c144598f36022c521400b8a661f644a18c5b11b611640054943896e002a46dc8cf188d22ae71789111c6114ce6078145182110a64558429083e14ca455ca45115610a446d8a430b3a14ca455ca4b0a660114214489b913622ac525440b9c0a380c2058941880e290a49cced30989116622384428623292c2c8845906221bd2492c70f1891247e4e689c7129524365f7811717d90c3e18789528ecf1d9c52448f580aa23d2484c90113b90c261898309112523de5058a150a0123d601984c891e72b443264049804a012426448f189421202475c997130910064c984008ea31bd4188875091cf0b3415d4317862e0c2c4464407949e23ac2038a4a861f0c3c4a548e5869a0e5a04ac09500f5238e37983a491c3396c73748df98de07ac638445399821dac66144278e1e317435641e1884e078422948db8a66010421448d99b2623566b48d7c8e1331bc3848c7091a303b402f80e8919f31bc0ef8c70919b0ef41c848a99c8e396a44fc8a9148d1bbe26884f08d17291c2258697113d12e664b8c9e857b291c524868b0dde0af425c476f948e29243458761057a1bba359ccc10ede330a157c75f055e1aca465c99712f5231e17e82f7072122d604b80b4916331bc37f8c70915734943f18d268817380c2058e04854b224c152888891531a5c4d7844b113f086437743fb85620e520f4c1e907f522766e88de680f701ec3ad489b9a4a0b14693483b80ae20ea167c2cf057522661fa83de84571af41158758912f392c44ace5f1ce518c620b8630912310941cb488790421f241fe87cd09a20284278488587c62acc1ef4883993e32d23b3c7670bf61d7a2cbc5e7099d08ce2cb86f50466197a2c5c58b08450ace16c82b30ec122064c788f9047921ee28684f890f3292c2cc899f0ea121363cd878c847b211c4264237846e08f423a4877817a02fc1c842c5858a293a43ac8c911ae173a439ca4b091600fc18e487184962a44126486f88460e52433c8670b6521b610181ff060921ae2c7842290d305ec1c848678b22108a432c0330531218e1c8865910bd21860a081590ec5217e0a081750ec5213649b89350fba19fc1d2484b91fa23fc1ca48498fae1dd2423c95d12be0e92422c1790c0a2912421ca4503b600f40d445ef948e17bc2b248418a1a143c2cf483f93222612316c2f1017e209a14cca43050618b2148c2910532296a41ec2c1057520ee01980bf02ee132241cca510a1a170c27e872b149120de528850d040613f22e1c5c314a120ce1038205072120be21c84370721) (ReplayFast.packedGroup 6 0x11da3d2c9eb0f4912ee4f584ba9343143c3a244939342124c5254b7b880a293a5bcc0c500a61322284c5050a122cd25bbc5090aa128ce0a9815514652b566c189628edf294442887468973333c35b86e909710af652482bd15aa1dba5bacc6f0e2231c25b9c5f119952dc62858550891b12344d08a4a95fb252c57e894c90471c5c4114b6f93d6394c35f8ccb19be12fc6b48d7d1b2636a46dc8dcd1bc62b244f68e5f103e1b0c3c786ab0f321e9c3da87bd1c92396c73a87c90bb60ff437780a10e021f1c5b6c6151cdd2dae6c48d8b081a23925b4c7910f3a29725b3c00507492d9604280f296c7089411082870122192a5a1c72916852ae60428ab896c3211c3f4895496bf060c0c986770d222d2a12cc25904a6296a49cc09712712d762f5864a96b7292412a815504952d6624f89b094ef293419d8a77066d2d5e4c489a913092d566c4863b1b152d4e52684af00b20cc25a8c69505611186145846113012d3e52888590e8d124e24989911489034e20b80550992034c08349eb99da0a1c675444393d6110c54e8c648887110c63e4a9d98de31c462e8a9d18b50a2e1458a4c969b187c4354b4b904a0fea5a4c36711312796287839e886b07dc21a89e4968f022c1418b45843e2a7e54f821c895312a424f895296871ebc3c04b41826a0e6a2a5ca43072221dc2a542c985920aea2c5c80b0b152cfe40488f9135e263c4c24b3d82fa239a59dca43080a00fc2e3493192622bb449a4b39948e05e423a4b37949a016420b8330966b07740ec8a5a96670e5c31780891663023c55f806d01692cbe62486b9148a31e463d88cf18b61ab2596c417118e0272591c2e9164515a642a8568964b29142c98b2496571a5c4d7894a954f108c4358aa69653118c23a4b278116087a592c2190d892c8e1f883e695eb0a9c57a4b219cde1a6a58fc22514fe089a58eccc104ea330a58dca4f074229fc1d14aa7808a292a547c9af13091f964c8897a8fbf1f943ef8cc1198632e46568aa7195529f64f4892e946f204c4bd42a78c9a0a9c325480f81821e0a401cd891b161bac41a8a4a9003200440745318a62203a26cc531100512fe25f84d8896f12dc63e49eb888631fa407c9eb101d27b64f58e4c8d4b106c6ef8df889df14b444d84290a661a92272c4e5113613bc6b947a989ca35ba297c4e51ad9106e20d89ec896b37f429741a1883e0682145c9af096a291a143c287148a0a2c3d48a42942b15f451b460b947e182a4fbc813151d22d601088b493ab06c44fb48eb935e242c47548f58a3e2852473c0b911e921860bf89d4904f05d443042f585ea209a373c6e714951126006844885f30be44734907886e29f242dc85b120d26ee4dd8a468d731f4435c455d8bfa15723e2c7c51485042604b81089633204c4088394962f281c3a24751932e1d4258aca0b0bc12c4e219843507212c46391859e961f294432184f8961b188c3d787291099239e21988e6961737ec2974b0989221542583c42f0e8d2bde2cc841f06392bd63a883a495df29142c6883695d719e41584ae992162942573c95d0fd2253a56fc5890845189620b83e8818303043128a4295bb20044014ad98c5e092a569c7af10262b12568c4cb09a617cc4678c5a959b122c4b48a6a95632ac45274939821229dc086406d80da01cc11147c19c7e1f0473a87cf07fa24e405087cd0d3618547374acb9bc62b264f68df708352b1e3cd8aaa958b2aec3c0487180420064524862f012e21c20f6cc6f03da31c255fc08d014a088a047c075011e088a471ca430abe2b3432846f78dee238a55dc7270e4a0e5255cc021003e006431788b4956337641da8dda955b2fbc08d8bec92ff38fc7238e61103e20841fe893901421f344bf87c88caf195c555c78515ce1e0a554cd89154a362a1a8cd8b1b120d44526435586a20d5452d4aa586aa29323dec7bd0a592a663d78788952f204440983950e4a1e0a40dcd611036357a303c80b0c0d2a4e3d587930f0d06be52281af14e606b2548c3f1149d196e3c08ad70f11045e08b865b14851c6e3af8add0eb9165e38d85fd0b2d187630e85e70e36161a076c0ed14852a3e4d7897895171a044c8892e85ff0bfc5264a87826e0e5a542ca4919561ba4541ccb5199525ce522859912e5225e3e489eb112d09ae037882884c309ac1308a5a916b154c45a462f84aa18ba073ca43007e0a0c0734a8186ce1434281486594860fd452180bf10c913ee528851f03f613ea2d6c5ad1491214e42788530729161e42985fd099d15662ac858694fb0db416082e711cd1ade66886b7195632d253dc84712a529d62c6842294e3114c35983a494db290c46985990c9929ae525832115560c7a534c06300ce039a533c0b701720e42532c9eb1c95069e522817b034d298e253847494c3022c5274a5f95560e7a52cc6290c4e0e5252bc10315060412496c145125929563948a0b13b91f8e254849f140e2552162c2c50fc6292a51dc7230e5228ea529c0590ba929064aa8adf129d28b65238a2d147f29345238051094e0cd403485ba947b013c0854a3b9462292251cc79b028229120d3ca450916069a51bc335067212a43f6894a946b1ca450489dc834f00fc0d34a33839a291a31cca4b05d618e2518c13f04aa1842515c7eb0ee928764f489dc8c57188c3158a1d1455241e48388489407)) (q (ReplayFast.packedGroup 6 0xcac1924351852e040a130c3510d5609843c74b7396e62922647c9ed1cbd317e61f878e98331c6460c47c1978e312462f85f3000a1f02646cd61149629346ba86eb182108a6114864a99170ba45264c89989229145238c5d119e314a643cd7d18a9321654285f11995320e14589010e1532064068aba98ff0fb41cb4c7d84ea05ca63ccce3099931de73389611cd131d638b87970f0d29ce29e83f714e531ce41784fa98db1ebc55d865a981f292c01f8c0e98d720444618ad298d3199c4c04c6798f22fea57fc97d15fe25e2631c6671301318624989011301317e5e38a43189229142f9852d116215fa62cc33f0229315e3018c7098ab364c5ff435986b20962629c6ad0be531460ff82030721313e6dc8dcc989b1ca432d4c4b905206ba622c221151a088a621c5f3194131063f6894a987f17cc36148039b12362c401883114b91bbe3778c3d8f8e30ee38080a0987326dc5b54bb5976a1e9a61bcd6b1af930d63618bb29867364c5ff8db8869b36241a68d8a928f251c5ff4c31954600145384c2f828614d2616cc6f18e207d41eb86fe950b32845424c2b83fa07ec5248c298f5e196a613c0050afd308e5328ea918452f7e25f8ca119be2a166558a85196a2f7a612cdcd15951d6e66f84be80fb01f43ad4c239cbe39cc3e489449843124c4c041238246296a192c3251495307e52281db00c606a23ecc8f90fb12dc63f6833894e70a145b848d9878e0c7244ac8d917fd0c961928a7306451a9e40a8a65112a1a9a60ec16712d1306e2ca86f498331a545754c1780a602e417a46718ce21a241584031806a00c22c5c5a50b15305640685b28f4b1e9425d87a718271bac6af4c118f321e9a607ca4b07f20c72606c8091309302e5c8898484d333041348cc28e931ecc3a44a998e522a62604c097072d301e504897e980b1a441584c03948a16644cb82b498032e3c5c14a01940229725fac3d7108d2f8647c883e97a307f43c14b6f98b62dbc52342298452157a46ccd75149a292c6b086eb11b12dbe3588b6e979f188c5fa4b2194ca2c825d6c69b128925b62ed870112d92e6e0518396938b07fc4e24b6f8be6249429649479aea29346b58d7d128d2c8672f8e470e0739cc72d8b21128904f60a6813c8dff1bfc38183a496db050421a4adf8a6a2b46143879b17c12a8e6608279198527ae56f8394938b05043b1487b94a20d9c43d404782aa05ca012c025008d25fe551839486432fb45568321072d25b61fe80a10ddd22ae7298e5b16d91f363e680a09137128c4b44887850e1e0a3e0c9c5175914ce5e88bcf16dd14b64e28b9b15a114ae5e887c088372f3c4e28b9b083513be5e78b9b138a13ba214cbcf173627144f5852d113610a4299852b1be51bc65e8897e8d5327145cd896c8d4f2f44443459b938a2e6c5e789eb0d4d102e5e789c5173627ac37885331156102c44d84290d52166a2e8cbcf138a2e6c4f585d08f4f2f3c3d3447b938a2e6c4f5847a8d432e6c4e286a08fef2f3c3fb45d7979e175a176cb9b05d91e965cd89c50f491c565cd89c50e291a7e5cd89c50d3d135e5e789c5173627ac26b46b197361ac24f7cb9b138a27ba269cb9b138a134a265cb9b099507865cd81e08be727142f944e1938a2e6c27047db938a1f6a005c9c50016324c65443fd97a20ff2050cbd101412ffe5e78da897fb27146484bfb938a323a5fccbcf1b552fde02d810a954717dc34a894a808f011c264450194a2140455184f897eb105c1ee4a8987be2a241f3468d8d1a257c5784bf383fa1e0a5f8c09702092fae5078b2a97d300dc062803097cf00dc5bc4be58e6e0f7225dc9c5179e2e6c6ba84ba928b2f443e7894497c717c46554be1948a050c0d780d904492f7e6668c970d852f6e4c8897a97b3022c5274a7d8cf229f23bdc77b097d2f5e249897a962329444f48b1097ab2abc18d4bd3931e24044bd4a878146019c543413d827a1d8a5e8cebb14223af25e7cd9f149e0dac6d046b799761ada529ca5314992f3614f878697972944485874a978b157c56785568ed3030420b809c84d31da41348a4884f309e413a8396938b32140fe8c868e5729246568cb9138907f639581fd14910d1e6c483471b152f0e01e831e97830fe45d34bbf807a0d145354bbd838606f44234bbb807a18e244bcde7112d2ee65328e5e90d305f44344bb78c322ec25dac79917671e3c3554045883e0114522449585d625a452d849506752ec631783970112089a5d7c14d072d2eb65cd870f148a07d45568ad09757325c2f88c9f15052596141896487c70f9455b83e29753105c05d83e0974f105c05d83e4974b2e6c5ee890d09952be64468af911152e263118b888eeb0e54429877497470dd41ee4a9190b2214454883e49743293425382fb06612e7e469840707cd2e76317825097172e2c5cdcbb101822eca5cccca1196a2dca5cbc52f1b012e563f48a41038606f442348979616225a5c9c3f501760f8a5c8c807101a0e525c7c71f0e420e525c6c53504de25a25c5cbdd03c12e263cd878495e325445788952970f05fc0c083708643017c0338320970b18844354b838f2e1e0a5c0c7230f052dfe25f8ccb19bd2df634b8956811b0e6c04683a2883727ac20d8533113610a42958df8897f27ac25f44ef93d613ba355c9eb0d5513364f584cc8fdf27ac3f7447793d6) (ReplayFast.packedGroup 6 0x319463386ad0be631ec3ad8bfd1ad22c826b9c869091612026b8c51f0ae934b64188d2c9adf1e6c6b6c5990cbd23960838d5d0aa50d5e1ab88e49acb35941c84d5d9aba294a6b3c56316a135966288a6700f932be02c8caf020d358e19a8d5d825e0cc2688c79b1a21356e311884484ef0a7c13b4d2b82a234aa6acc1fd0c09355e2d9859e99bb290c1418cdc9aab11747294d5383fa1e0a206c33f068a10326a8c29d09812c866438c8d1b721ed46e68de3096a1a94590433d85960cfc19e4d4f82a20e5a1a7c62f069e0962677c179145320a40ea427b967a0e42138ccc1198609ec5518271069e28a21efc87707bd2e363ca86810eb110361398b8c846708cc525434d98aa33bc1a6840d15462eca6a6c2970e5d289e1438a269a97057c57e4d498fda2cda6a3c14f19e30b2c1cb4be196322f82598c62f16620e5a08fc11b023d08ee52582b519e108be117823b044935163cd8d3e9a87290c29186049a831cdc0374b1594a21ca458a4d3f8a461e0a4ecc1e5072d0836317820d13b134f60288334953f1cdc1f24a27953e289a69dc87707c9035606a821c9a7332bc0814d3784e6087269ac98b1309097612e89689a670a5c2b6417f830205fa13bc15f0db211d2139c27704e60e5a698c6770d7934be0ff8826884f109c46d8c669a5b20d452e4d2b83ca26ea03cc20300f134a631486271091349e17d86309a4b19f44af8932882b292c3038878826710541f0412d825a04cc19b4b31810a2cc2691c1350c5d34863f6833693af292428f89d69a3f1e545c787829507327c541875a9a3b122c25e44278d72319c2138bbe9a37158c5154939821e24e268cc0e50721345e60b839097cb105c5f2417f82fe0e42157c29f055d34564c788f913092c162f08b050b3d042608781089a271e5c688c6230f05332e66584cc95c3050c1cb495192aa2b844a84d0f993e328464b8c890f5e31d2343c6870ce62d2a08fc11f072d16be5c585ae9a1b2afc1cb4d0b91fe1a544a94d098b2a1932683ca510e5228245e54ba594862f245d24d059b2e1fda374cbb30dd22ff2497c493125d26565fe87150dd22eca2d7c6b918cd0ace58c8afe854729245048a470d2e16bc4ca868b05460aca681cb910af20f0439b47678ece0e92680cb6b07ae2d52643ca4d1aea1bac643468597221a1266fc54d19bd0c3e2918b828567254c18782b3074929c653880031545137626e84c499ff07ec5404c938ef6324c25f4cfd9bc612d2229c4530afd33ee05d862499f31ea46c04c959bca12d2425cc9516a9081e1038654851f0a3c5bb41138a16044a424c84b10920e5267bca0706e616fa67ac7370c492db666b875a8c1b2fbc3068bec82f705ec5b64cf3910e087a678c63b0ea533be6ba8a4d1ad630646be8d5f0dd63152676c66d072d13c633982b089a313442784bb58be62ed201bc0370c852ed63618bb4958321ec56085be99d72b0427c4ce985d21892673c1e10d5933966cb8bc499c737143da4ce186ce337e1f88a8889870dc426145bf86ce16fa66ec03f07f203a266dc50d0116088a089c50702251f1e7248e5b1cea1f242ed84dd098a30ec3e38e711c7e1efa642cd5f183131ee64b8c9f0d7e321262bcdd31bcd30663578bff1aea1e62050ce6f01412ff664b869f17662f8c4f7435d8a1a13ea1acc25906ba0d625fdca490e6e056c1254b8d971a09b44b44633812e18ca5fcc623102620446004b5f98ae31ba37fcc6f0dfe31c2069c0bf05fa034a338c90f0e3e19c23f7c1b30e5a2d7a272c7ef09c911de23b84e48fe31fbc3f84bcf88ee1fc226ec3fd09b913461fe84d08fef2fe43fb4bcd97f236fa5e2cbf91b7912de25b8bfc8887110c5fe44cd99ca13325dfcc7b17f5125624a8a4c970b03045e74ad3977e292a3b4c6230ed129ce4088ad2916b007c45a49d5830a275251dc1fd147510fe488843e892323fc60c40b9892229ca018c0b900612a165e28a4290c3202c5c2478f81822f32230c49308c106860a281a08e4b218452344ab8e4a23fc34a86168933016c255432980b612620b5c16b15090b5e16b83288d571e3c35548979ba2225a5c9c367172528f60888a3c99b302641c84cc980fe19524f5c36707ea22120e4c73703922cb215dc2c705750bce291821513d5091e17982468c8b020c322407d812601f25f8ccc915912f9e0bb8175072127be4f786aa941b0ba41fc8bc1157a2ea2123c17717cd046e08d8bf080e7091c039824e8e9328343a44cd58e662c62669cccb0ef52e661b38c9c82d705ac5cc41c9813207221acc3590c5d33463178c449993378c350cdc51b99120e1b38482897f1a8425f4cc780de14d216cca49141e1a3c57882d90eb91c6652486950e321d7261cc7a50f4e2c7461c45278a4e1ee246cc3d911b1331630c850d166532fe5268535072e0b1c19c4cbd8be61afa3c7c7150be21e3a65bc367164525b63e487c712d932ce3e480a09963124c47c8460888f111c5fd4b2f965e2fea5ffcd9517fd32be14f878899531ebc32d4ca78c4e2c620b5cc931995059e0b5816714b532761f883e48ddf391c3e48e5b0bb639bc1fe86ee993714d4192470197de047c5f640a18bb61f1c1fe870109ba028426241238f2e148c3c141218242048a64cc5f70e1532561f68b6a99271ba46564c5f98be1aaa648c57f0f49312e6258a468657)))) (q (q (q (ReplayFast.packedGroup 6 0x39ec52384a102f21ca432d829f0d4636f402985591499014e73d830502f2387c4788e7b060a128423c83bb05920e440298d5c91e323c42198be51499387e73d8305151211e41648a9f14991b4e5218e7b08d235e4526456f948a1e6c73d8a470942264433b85e5085a15bc35e815f1496107c0e783f10df61b4c7084e1d90a2216452780bb1cf60fd41f184171499154629f855096832d041cf40a3949e0fd40408e1901da0e7c05189d09c37293442c88510e5232a452180bb1cf6293c1fa841707c5386652783f501020e6a567c08904390b2615f82c88e9b2b3c3a64e1783b2079c2164e11872e20a40f5842c9437293c28883b114352d3633b815f1b2a077c0e74a17901a2d32418c2c105f117362458a6a862b214473d831514960bc452783f110b217345448e7b10a20c5452582f1149e2164418872915f639ec2a38bcb0a1e11f423983151496242c5f58a470c3e26743c182870f2e293473d82f1149e0fc45238859082e01645488b37014a182a418ce19148517363948855062a292c4858a4f15f621442d3869516a2293470b894e862b242c5f58a4710a2293c42b8afb10b2215473d8e11142e1ca418a8547156e11cc23e8bcb0a1e38645218b4d0c3e267402d8783050e1e5c5268b37082e182c03783c301490c5642a8a1710ae38444288a4f15f6216418a872912162fac5238e7b0cb62d3430f858f133a1eac3d8805b0f0621143d08a4d17d6291c73d82fb094e105c13b8b23173e252c4a78a530c1625bc4d383d706161bd470988310b990c565218315149938667048a4c942f242c4288a4f15f621542d585a70d2a2934158894f1c2e242c57d85a70d2a253c73d885510ae301c2d582b1057221444b78e1117d6293c42c8a170a8e248c5e54a17949a0bec52383151486196c6bc829f108a016420b8b9f142d385e1f88e7b05f616ac42c8a891cf6151c4918bca942f0c2c70a43158176285a185c30b062a1d9270aca470baa182c1eb8e13874a18ec60d4e119cf620344ba8c069c1f293c28683670735046614a8119000d353e0fd825904492a7e20b8a9e95c717bc0e880511a9d25f63c28ae30f010c6618c897c9c1b09dc705ca95039516563cb864d0abe16542f688468153030431183e4814b0224046839f01ca029455f873701520872704c3f5174d3506523829f0ab2105c02c860b1b8e3502703c15f08e92c5658a8a509c0b07f439487230ca62922701c991131e291401f8a4a9c0303043118298955f29342578059155e2d4a6ffc90117b5109e2138b2e889729143cd844a973b2e745244dfd94a2214458acb151602268a6fdc82514a1081e04082069bf31fb41984df78a6a10346fac089188937ce6e987ff15ba205441084dd0f9a1f247398e5f14ca2c2c6f8c6a11bd113fe33b84fe9bdb143c286874a9bd7155c326809107fe0e6a4cec29f052e267432d4de1931e25ea6efcc670e1e2cba629cc5b148e2914623870f18a5243e337821d01b203344dd45df921e26bc2ef4ddd9142229452e4da391f2368a515c7d71455114e4ca84531765375e52682bb057e293a6e3ca4d093e0b3419847c3885236c23dfc7310aa90ade3df87c284f3109421582b71b8e09e26eacde51591373e526833100aa20f41c84dcb850e116410f432785860c9a50ec72314390b1e53b8335009e01541cb82c7072137263f585b3077a0e4416082ce9b8f000c3004dc3854e1bda025c05f00960412337c0b3019e26ea2e3c60514850d7e5ad866e86b7290c20280350b8d0d6612a825706b20d6c1af83969977022465d8c449777292c245801900362eea1a4c34904b1370622f824a9b7f022c517827a99e705146794b2785062c9a6deca4710520e5c0a981ce9b6f210c1cb407780ee32ea13dc73904f536d60a88cee8127075c0a881d080f7024c03d4db387da180245ac9e91b5d099e45a825f04ce296a6d7c851143d1f8e5038a410fc6253c523815f02f220a40e74d7f948e05e42538d7e81e3188c0608a4305060344078839692d7188c060896b148536b613e82249b571a4c1fd4cb3850618bc59881430c2122ae7298e491cb622ac73a8cb29ae335c45284da9948e129c02c8d4c9b4f0a1c3ca8797167629126d2ca4d0516118c1988aaf955e0cca2e4ca4b131e172218ccb0312f50c2e1858319129d368e4d7898094bf293c52f839c9977293c0528a5f1b45109e3e88a4718ba319421344b9993e1cac65d84b89b47029403b839c8df71bec0f28a469b430a1c0fe87829b3f03041ee4d9d87221cdc02a806e808f0e5c31780469b370bfc17484e197a6292a0b5cb8b0fa231946338ca109c205ac25f49459ce61f244a24d958b32267c3634d9387ea33ea649c99112f52ad634f8c9293b332b44f7435181320d424a0c391060a2de22fcc5f9099d237e5268333156a0ce21ffc3ff128107d66378c7103ea29143878a4711be2762081c09b0205364652483910cb2056c1274a0594a21ca45024d8f8166033c0e74d8d8e521d1a6c4c1fd0e463112188c3110749361e52888510cd132be02c8caf021626726c2ca51140e1dba6bfc1db00a217ba200c7a113c610026bdc367169d35e617d8768986b290c045828316751dee64b8a49195a17c461a44bf97161f446328c670d5a17cc63d8c970d3e12fc5f1877a9aef006400d801d098d2c866b08b8b0fa2) (ReplayFast.packedGroup 6 0x11ac305894b129e0f5c435809712de25d439b810501ca01d454383a107fe0c2c4af8e128b0b24046f64565948a265c2cc85848a4f39ec526885105f6293c42c85271c12290a0b1ce3f02c5149e0038a4b148a265c42b88550b321e6c32f80531492291c14b8e7b149a0bec293847d0aca1cc4407886b00b2105c30545658f36292c4cb8395172235142918a1713961e1410c898505b60df41944527800e014c5258a45132e215c42a85990f36197c73d8a4d05f621645c287830e821e144e585b317220b6c4c28a1706fa0864194c55b0a4e0ca218aca45132e0c522a7c7110cbd085e1f983eb1669083e12a81d702e5082e12b8ace8413151c28f8cfe8383376c558889082c7391c3814115838606f44d78b6081eb1e6c5688db6800f214473d82f110b2293c1f88a890a8e2bec480804d1c7e001a026c72313d21d2a025c6c90d8d001e4808675178e290c42b885510a239ec1788859149e0fc454485471d4e11f4234847900a637bc57d80070cea290c4288e7b05e2216452783f1151211f4239847900a6292457d82870096083c0448083042e08240b18a47052e04ec50c8a9101521cdc3c2883d0fda2ebc60e8afd08c6182a025c04b082e2932025c9010da60a1c33a8a4310ae21544288e7b05e2216452783f1151211f4239853f0a8a014c5248afb152202a440780c501861e146d085b3053e03d42d98731015239ec239846908f22924527805b01ee03fc50b804b149201340e0888b04a1012e478804b00b629241ac805d0a9e09445ca815f135e1bb44a58a4d1b920d041a1814d014e0e5c11083d7016a059c37b827d1489012e18f8045009621bc3178b9d12ea153c0af8c4114ed03d607a86cb038e293419a86c5081a25ca07ac5b3050e39ec19a8359149a0cc43f68973148a29d42c6899112ea1b142d086c9028a2bf46e384350721001e00381fd1bda1d2c07a8053149207dc0fc86751486214473d82f110b2293c1f88a8908fa11cc23c8afb149a105c54f8a910152373c1608dd7106235643f680a50736291410585df189503d64f181fd0cb6240452485f1195a2e2c3e88443192e328c65c8ccf00161f8466b8c7909ca36c45278e7b072a148c6a283bd0f0629146248b2f0cb21e4c5d582c1107a1d6c58d839b011a1fb43d48131041607d46e289e1035e31dc1cb882907da291c62d87b30d5a2f742f9877b1ad62b546c18bc50fe637442eb87ff15ba29344a388311b72394c3f18dcd135e20544ac8bbd123637a46ee857f130a376c4068b20800f19d4521885710aa214473d82f110b2293c1f88a8900a62bec6a08e7b08e611a429f854505e2293c1f88a490796030c003835904aa095c5268335058e016c02783c10c5e0e5450b8114800f0f2c73d847d08e611e429f854505e2292400383cb1cf611f42398479011229fc2d48224800f19241138145149a15940038a4d018639ec178815f014e1cdc6e788310fda26bc57e4007800e0a4c0808ade800f2934524825101ea03fc04b833512d2001c29a4565949a39ec1788a49148e307414b8a5308d601644b487ed08ea15940af8e1712de2bf26a0ca91082e293256fc9690669001e06780068c6b0b0439b45a9818639ec1788a4d1a8216a452680c1053e04043c28adf066916a612885a901fe371c6bb83311a8e1cda2d4ca4d0182094407f8475066a0cc44d785350fda16a40a18ad10c6a1b243c24d41949a029c0598535058d30765248a47052e34cc07f854e975f292414b815f04ee03fc1284a19882e29320b1c287120219d452188511cf60bc442c8a4f07e22a24234847900a6292457d816310aa216452783f114922bec02d8a191522203c07f81010b66153c1288a1702be23c44d7894b149a37240278bae82c7307473d847d08e611e429f8545079639ec1788a4d06620cd43f6853502c6371c21a873682c70a1c4808a4f07e229044d7896115fa057c501876302e61cdc07082c112d2058c58d4c1d9522105c5264a19882e29324b9c27d1b1214444b448f1949e0b0c08a81371635222e5ce835902291b4e4288e7b05e2216452783f1151211f4239853f0a8a014c5248a470da6105c52646d395221b4c02c8a4c8da7291c73d82f1149e0fc46a680df0e6e0b045268a53163630741cd467590a239ec1788859149e3824526405380a61b4c33a47039ca61854381475585820e6a295cde31592391c730852a8da71fb473d872901821e043d7846b148d19d673d88510e52014c3f688590cea32a42358a468ceb39ec5278a4307ea0f8c20b8a4c88d7293417d846a8adf01442b245399852196c14f86a288d7129c59b43158cea25ca029c8550e523874521846b148a35144458e1d14861ca442a846b148a18144f3865b018235140298e1b062a21445278afb10b239ec1f882f11522286429c86d303161d2c23e850f073e15bc1da87550bc9222e52586770aed1d563aa888a90d7105c02c806e88d739ec18a8e1b0e523874521865b148e05e452682fb08d51a1e42b88550d0e169a235cd411499014e394885710aa3874521865b053e39ec18a8e1b148e12844288a4f10b2387c0bc86a311e236f4029846b08d2119424582c91496340c4358be51499387e3948a431cf629143028d450782020c04483050da615bc23e8d79149921ae1e08725072a148c02d886a91e3022452740538106)) (q (ReplayFast.packedGroup 6 0x33fc286887b0172186428e8df7064a26bc16182c1198a08bc6308ad2883f291c52781fb19fe21ec28e890b095a27a45228a4b0172293c17f841e895b277452a837319fe292220fc50d03f6293452588870c3237dc19282c3198a2b4c0288cb106690cae160832b10790e8e2f185f8845f030c143873710d228e411789c487072d6c6bb8a490c66131a184c82d14890ab60488e0e854312d46f28db10f690a465038a5085131d54527426591f62c5a07cc1fd06e6272427b40af9b1a2942015c813102200ac05740bd86120e92057c3db0176290c68881fd0b6621ec527402b9022204c01585b31a2202ec52140ab87da1d0a015ca51122229344048a4b1022204c1e782ff018216845238d1f070629240fd80ab14a203041c185a104ca22cc4c8802b017624440608a4311c6344416e82a1051212b406180c50b6a190c3dd860b130100ae52880c1070629241ea83db00560f6c1ea85a1148e03041c18a510b6e1de452488b9117e02bc2ef83730b86293a057ca510b6e0ab41e080c1070629244888a4d1012099445c83d5116622fc1ed83c705fe03e4114864b083e0e8a015cb19077e00ac1b985c3149d00ae1e789110b42291c52888b9117e22243f6802b1012292c1e788bf117222243f68da4805726040158ba081571e14143879b148602fc05e864313222604145805906620cd407d8345067e0d0c1a088770c5e02bc05580ad044a11d4283850b0521182e4d6855a805700ac32145f3851626022efc91111121fb449e846b1301174e49e8888874729440fd8a4b126a24cc28782c509fa0e8c046832306e614d46d9888e81f321dc07c8a4f0116383a2dbc0c11022204c1c18a491a3e2934404826507aa22fc1e382ff099e1e0c6888b19050e290c1e0887701f226cc029c053149d168652885a11322368a2d0c43d08761cda27fcb6f18a5099613281fd117e03041c18a4903f619a21fdca0711ea2c043a3426587f609941ed8813102216cc43d8a4e87f702ec6888a4284cb09941fd8a4d01220f541ed83c705fe0e6c07c8cf4886714d412443fb9026204448888bf0a1e0b242868a4e87072aac3cd80bb14850b266ab8a5084cb0f0458c82651a2202ec5214249949a0ce453c833a841705140a085a083e32c145284155940e224a03aca5118a221ea029c50d03f60552003c85510b22144003807500a6292c522820b0aee07c433b8d44841739ec5278a4307ea293417d8ba683e329143cd8599132e1cc42d98523142e16dc3c24155949e022c1cd839f01a204d4598405390a201d40038a4b00a62924527885715f6216442a838307f6214473d8859149a293c17d8e09148601d40038a4b138226fc32d8155101a285c36f898f130905566d88d75000e357c73d885910a2293466b8053149e0bec7048bc717161f4422180750416316c6328ddf194a1cac63c852f1b0232b45248a43070603044e08b83192e2eac42a88570c0a2db44b18bc500161f7c3f887f30bae292c5ee8c490d5a1f043618d691afa0d346dc8dd30ffe1dec3cc85f10f061e8432d87b30f5a0a7c4e18ea7137e105c6f78afb0b4e0f0439b89df10061e9c3db8de9161614c41f184331b8e0b2402d8e3f14ca1a4c4d78dab09fe1bb40a28ab1149a29242198dc70592013c07f862f072e05540f88249088a011a1fdc9010182174c73d8a4d05f63824521898f135e26144068c011cf60bec4068b910b661d2c6f6854703f610ec1048a890d26177c1fd82cf071a33ca2e9c73707822e444d78d148b531c8c5c143e3935e160a1c1c075135e39ec4288a4d082e0bec2e9854708fa11cc23c8a4f10b20f8c1ff80071abe014c70480750416316c521885510ae292c5248afb0b5220345c8897112ee16cc1e0874b0cb61eb43d9840113be200c32285830be6215457d885710b2214452685b3082e0bec2e985470e96160c6d88d7519ae293c7048bc717161f442218c651bbe32943958c790a5e36046cb8bc500161f7c3f887f30bae32b452489e917561d6c6b48d7d18aa36e46e987ff0c8a17c45ee83c11d4e0f8c5218def00aa0e446eb82f91c7e0e0c56e8dd91bce2c2c53284fe8be7371c19a839109921674696875312561efa2d4c901130a001c4c78a4a8a570e4402d8dc689ff38fc4f48c9710aa16cc4288def1b62215c57d86930c2a13fc6d58817189219cc49189570fd237142bf8c2d1b9a10a429545838d2636ac49189528a4f105c6ce43059cde3a9c5d6420b8a4e39ec03a80071496014c5248a4f10ae2bec42c88550b0603042d4829f0db21b8450b80c50186169c21785b307f630041e08783028a0e4418282871bda082c2f98433059205742508cef00b229322f9ce7b0be6177a2d4c65b13961cc42d98b91142e1b944c789848b07149c73d817910aa01d40038a4b00a629245278afb0b06149c03a80071496014c5248afb053e1b8450b85a90b4d160e32d81fd0e46272c39885b30a46285c3c2805b0dca1b6c526846b050e0a5c17d84a7082e21ac3f686190baa35744a58583072d17ce3f6846a8b5339ec526846b05f6129c20b805910d61fb46ae8cef02ba177a293c851149e216473d8a4307ea02ec1f1841714990c2e17d8e0880eb240473d8a470a4e05e452684a710a20bec0038a4b00a629245278afb10b20a5c02c8d4d1c12105c69980931672290c0af8d49142a) (ReplayFast.packedGroup 6 0x3032515c2ff05d62bfa496c145125a2c0449949cd8516129c4c041d182a2075c0e8493f9c06124c4e68a4a926b24fc49a47bb8f762942095c79702552866249848b13012856525861909162eec62c8396942729341668b5293f31f743644497892e29124f0c9af17c1276e0a281410d791a3e34789cf92be23e44a749cd97aa271a270c54d05110c0e17f82ef06061382344c5131611130e2618a50857f055c42f42bb857e0aea278c68909e11a363468a468b5b0e5430385ac875737641d58dda93971f741d247bf949a14d42578d3d0f7d09ce17f82e904e5272628e84b38966130205aca4b0286326a03bca4f157e022403b80b49087124c4c88842927b0cfc49e46838d061bf24e3c4931c060c7246bca4f01161434144474f931a1e8446b89e30e9d27164d489871301270e52887311b09270652887331b0d26fe4bc856f051611d24dac93715b624ca4bfc809131e0c624b9c53512630b0c192491f95d61704703482d905a29423e0c28b16511dee6ee8dda8ee30cfc1a28b328c0726bc34645ed826e0922219ca4d05d210ca2b7c9af12f104ae2f68a848193265c064409f813e04aa2aaca4703b615ba283c5f716a1125e2cc86bc88472e44475427794a2242c25642738fb2292a137c813084509a66388c6f1982330c13487710c0509b6139826f04e609b424b426f892e09bc1cb42099496122c1758ad282b3273c42c85471a4e0bec20b8a431b3e2e8c06180c50c8608244228605148a09dc4bb873702b2271213bc8590a8e349c521841705f6367c5d180c3018a190c54482770a8e129c17d8859139e349c52189af0cb61b646a4891e84ef129c17d8547139e2114240848d00b2101c20b89cd138e352452783f10f0226745258277129e247c573895f12ea3852104c2fb0a8e105c5d180c3018a190c42c8d2714862a242038d9f19ae37bc5ee81e10fa2110c00589cd138e273c5238c5b17061e0c6328c97050e1e843cd85071946327c25c8a4518921f7c63c86ad09ca1f0463d875b0f52371442b8855000e293c6d88ca9081e0fc41f98ded0f022924656877b1496357c3d981fb19fe082430c85f11ad6306428e8d8315aa2f346dc87f30fee37446f887ff161614c42aa8aa91aea14cc4d7868d107515560fd8a43138627344e78d4f04b205146228555126202441ca858112e525de02c841705f6371a4b9c58f0ca125c657686f492df20245e941878396061c23a4967903e1f1a4a2ca450916075c0d449419cbe205c4a2493d85860c8a0b1ce5f02c524266dc884b18a923f63cb8b8f0f0523d63d78ac491e300840118a4d05d614d4165849f14ed238e22f8e52912323e4545488f945a2932064c8090631031e06480c70735074652381d114f2074a445c90b135e260241fc667107d20b6480882c90771d0c00181c08d17054c1cb45ad90a6182a15eca49148e16b42fd8a0f0d2e0af434583a5108e1fa44ab48318ac63612416c9e90b3d1f8e1788d72894b187c30d8824892f125c2528a5a823f2fbc08f8bec8f7f259c1cb47bb940e12b457287468f4f2b243b2cce31bc91d562a382fb0e051d365288ceb09f91d2628789088e371ebc3c5411984de0462388c42f11951c0e1b38d928ddb0a1c3c246e5852e01640ea43fb8a3e0fea369c1b3032605145a546cb8bce2a12364ca4b0e9a1d92022c04514951ace02483908d5329442d3866889ff2e2c27f452d8d5214b452245838be21acc52443e38cce0f8a292c1830b0512de25b8c6f088627c46248c47153631c2195ca491426149207ac79701e902960528a4e85cf0b9c19540a38146290a163c2c714990fee1fd8a508d8f384c525467595c6291a108cab5097d0836108820c89a72cbc6874209886208220b5c4d302d519ce0c18d668c9305fc4a04233846629121a6c34d149918ce0d88d1a8127024c523461d85f6366a305c8fd1455100647484008bf31e546e545e39a56291a204c2eb1a390a3e204828e8b7f16fc52845df958229422e1c9b50e910d761ae8a508b47122c63044f794a2168c27b459f94a21d2c57d859e8b6f1c6c52445b593b62942103c36f040d168617f8df880f702dc03d4103853e040a2c3c2fd1075142e0fc8cc886030c0459e41c183823762283cddf084d12b658b8a5088ff151c1788ce0804f06140d98a51140e009a20fc01d003207d21e3c023003e07d21b9ca490cb22e7208ec50f13d22f64517402f823a00bc23f429193f2154a0aac155117e204c4088a510b660a42156c847074a1fa4520429194a223ec1488746845f24045884155845e29245278a4307b60554060881110262aec5498a4d1012292c52788b907aa22fc1ed83c705fe07fc283845106e6107c1e380c10e6e0b041568586883f2a5c3c087a10f621cdc48382c1059e2c6c449841f12fd055643d84ad0c3a0552256c0c1045e29244088813157620245258a4f148600ac52283db10f6055425681410aba293c2868091110e087a283c8091496293c0aa84ad878e1cdc16082ad0ab90556060881110262aec5498a4d1012292c52788b907aa22fc1e382ff16322a5c1e087810f421ec439b890705820b3c58d8c0702aa107e4d38ddc845f293c1ed8813102208bc0fe85b310f508be4048a4f148600ac45f83db079e0f1c060841f149a2024525802b148a0f6c1e382ff01822fe43c1828703f6))) (q (q (ReplayFast.packedGroup 6 0xefc2b486290b3600340098537140e15a41038a490e5221443a482c51c31166e27a859b072915a605180c113d62932051ca07018213b427584d50146187c03d856909d6028c3118547149e37fc17f8e09149915a65228a4f1c3202041fa8207073e292409a8201121612442b4463185fe382452645698b4e2872100cb270506050c1cb8553175d028e2a380a3148a37fc0518a4509d6030403c809b00fe13b41df8013001a281c17f82011186293c368818b0ad20e5432a84ab149117464c586fc8147135427584ed0182028c2a3890b09aa13ac1df8723116a386416285d1141a29322e8ca4b131e29f455a40a380fe0a0c068828300fe293c05183f511a1166e255896f148a38045254597955a1c0435d857e8a6717442cd8e70856f0adc61d4503948e12bc0ae82b9052e016470544f58366169c319413385f6151409944f3948a0b0c2458cec89cf010401f86bc85cb36c43db876484ff09fc17244db9486166415344d3919e291a02ec05d00ce042a260ca47166a05e40e7444790b22942214c50d0a8e10c428143ff97fe35d43cc43dd87f233ea1dacbd5149d0b665278bd518a10aee5bd82888573291c02c84af144109b646b82ff04da292c2768ce1149d09b615c885717ba07843e88443001613d446b82ff09da105c6cf81fd0c62290c3028b2f194a1f7c15c8579018a07ec52484d30d6e335c63c84e515ca1ea43f989410fee29146148a47119e01646448c5d195631245e38a8907fe35d45798def09e6136c1d185fd0b2e23dc2678c97149e36c40488c510d86103c59183f3178a284c6af8e531ad2242c6be834d1b72374c3ff8df1161614c415d8783050e18f43208bef13de1e6461c87b704da0b1407287530662092414582d90c7509b6167839d1b8a22341da87b5114a22844258de5159227b472f881f04da26b41ee426d948e20a46af8091192e233c62e8cab05b2252c154815f00062a8c1cb8429028622ac10e8e7b04da21140e743dd934e2d2a15cca4f0572235c27682ff07ba13b427a8d0287bb338452542b987ba005c27a82ff149e240446b89770e160a2c6ba8b91101a2bcc276801119ae39ec6f784e709e6136c0fe8dc5057213b427a81fd180e290c05d88988573325c0fd87db149232ac47b82b90176226215cca430cb61da43028c4117160a7c1be87ab0f062b942238c8909a6291c62e8a89082e016466f8a13175a1e8436184b707e6130419a85a11abe328c1388d690dfa1a545a887df09722ecc3bd85dd179e31e460c82b917be25045e687f71ba21fec6f38b0b0a621db42998db08edb29245aa88030bf61db43ae4c078ed21e5c3c1497789da338452543dd91ae13b427a83dd148e349c6208a4287bb129c4ba88d709da13d427981fd05fe105c69380591b3e0f7452185a1018a1814522840903f631445258a49000220344bb8c06988307f40fd8ca91491235e4048a4b09da13d42798c4b03f629246358a4709ea13b46208a451012292c1fc858718a2235a625c15519d20fc45274c419012292c46181fd0c0a00ac52183f919d130c65288857162923d60d881710326296447a4ac78fae0e522a8c513050a0fcc2a8448185e2151c240498980b216ea479c1790046007c00d84a11b791dae3118ac68ca70a0c329465191e61942341c0c10f010e864d389891309059e3c986831695026604d8099039905261cd83a10292059a12dc76b04b629224a0cd751281308652289910859307617f8ce0981b382c23a4c03887a10ec39b4bdf9aea29343f987f5182614ba4a0c7a91281258e17f82e91bc2292a4a0cd8112c5191e5328940825f0a2c4d784630bde0cc45238335025e20a20b1ce53102a058a0d2ca490a3e191a0c4c1890349014e52783f506ce014a5eac40511ad0d2e1a5834880a7293c029808b177b04445d7c03901e52eb659b812f06692eae526841714252d960878b649747293423582fb082e016409785d49743291c62d870f15e92e5625c8c788beb263c3eb85f496fb201c3054b739b86197a442c3ff11092b0e27e8ac30ae9298e0bc8a6296df143c2868d0696db00640108b3289ff13fc36141d183a2291a5b0c20914962c245158ad296971e4c3d08a5c967b016c19a4b39935e2612594c7eb0ee902ae05581c08b1b29142c686c48ef71dec6ec4b21887234ba58bc1d7028631f21efc3f507bd1fce3f98d751b011ab65c586ac95bf0d9c56f4ae5962e07ec52481fd15ca30a42234ae5962e2b9459081fb149207f46144b2199122f740f04b1797162cbc5728a4318922f244868bdd0a59295e02c841714ad2c463118c748dcb20a43724a21948e05745104b09935e30824b8c7dd12ba26d2373c9710dcd2c165b9875a8c630bfc4048631149909ae3f68950836b06d41354b03955a1c0463f857e95eb31946334aed99ae31e2572c1fb19ae2f7a4d0c08b0446336c4d04ae391f6361256fc8c71c112b6e17d82e914962b06485870c929b253c581894c8ea3292c2cc87508fcf292c4048a451496265c56047d38fce1f4c3ba4ad59972333a568c9971ad92b3e3808c30958b20246f0493f931e24fa560ca431496234c2cc8c0304662bd2139c2fb04e52ad65c88bd2893b1e8424e4aa98e521d2a54dc50f17b20e6a2e5c5cb14ba277c4ee4a97935e2df2545c8090fb129e64c88980947326444c04a2d931e) (ReplayFast.packedGroup 6 0x32f45bf875b115b17c442748ab8b4e12b2378cc6711b60782320c9ed0de116ae52684170b55171e61f88db0d8516ae4558a07149e242c4cb897b101a0bfc2ff85c7115a290c3208a490b5612ac6a246419216265c4458a470b8e17fc4bd82ff101a293c50388ab115a290c2cc8981149a228445b829710d6118c5d6833500ba0e5c0a881cb09d6190245bca4f132e242c4bd82ff0b8e22ac50385ff101a22b43cd8a42915b0fd41f285b31af522ae527890b132e25ec40682ff0bfe171c52683d10b6603043028e0914852296527879b148611641fa8b4091430a2c25389808f17016430742058f361e2a0d2c20503490d4e5c68a4486930d241a9862e869f31e45ef434986920d3a39cc76d0e55197652687390cba0e4244cc563088638fc6d88cad03c21d94361872b196a1d6c63c8cf91ad233946be8dd118aa1ffc6dc8add1be22c2c53286f115920b9460885f11765223628f81fb085122263568c3e909f32ac61f483f801a1ca43c04831949232b42f88cb5199507860f08c67177e2a74673481f8ac631945df8ba11892339a2d7ca45188e1c3c2d744d38eca310c624870f09a6311a319c7db0c6518f635f876d0fbe1cac31e480591fe247a2e5c8fb0b9514960d9852485db158c17647f79b322f123f9cd9917991f4e6cc87f68fa3365c5e647a98f521fca3e0c7a91b0514be29787f28f4314bc6c144cd999a13323adcccd0eb512de25b8ca28f3312dc652400b896e002a221c44319451db62218ca48d7f110c005452d8a5a1afa361c52d0d851d962968ca08d732e2c35c475197161f420f0c1e10d7116562ca8a4285cf1f4c1ca41b985ce292a0dac1b903691b4e4188a508423060c369416b82d60842275c9af09d518c640486308e930bec4b1473f94c6291a396c989148d0f7617483dc84cb099452846e78dce292a38cc01f16d91bee5718a508ddb263c4e346e9935e1f02026c04d14a104ae0958a428d773164525469f920228e2339c72d0ce508be1178a508893112452840f1818603c227ac18509e917d62fa8a4a8cf323cc52346518ca2290a32acac314a113c647f84f0857f07dc15f464581821bb2305c805109e182a320c6fb0cbd18ce3ef86328c7b31e423b4633972a11da2e3c9970b3720244bd4567949232b42f887e08ac707843e8442799ae2f3c2cd800b0ac6159c3ef8ca3192e2f740f08b2f1046109a2cdc44317161f422b8ca49195a17c456a4569821e021c0794567995a292400585f10fc1158e0058ca50fbd13562d389a28893242c502441d8aa603ca1d0cb1913090c4e02e839683a705d40ab81d2828f02ec06085c681471a7c0514129948a292c52184db0aca1d441d240f186d2191204fc41700f101ae52487190e7e2d42006ca4d001a290c30d861f0c46030420b83130ace0c4c2a3800d1486188c20b861b0c3e158c06083a1072a16cc0358a4f06a2292c224870a80d70c4c0068a4315ae188c30f83a10b661e2414f861b072a151c26a84ed082e158c50380c1083a291c02c8caf1a7221ac081861d0102293c0a3835114961c2c5e98401051626b419a85a101e22eb40338829072e072c0a8815f146603344a78c451b5a16040358129013e15c22b3c5670a8e291452185770e2219dc5c8456794960ba45cc8a4e89d7118c1458a4703962a543e044b3948e0a7c0af8e0c88932bac33c89e9131e24d220ec4170ac62b6c386808114960fc452743a1801a290c31180c107410f863d78c4c8743215420b861d16fa020452583f1149d0d461748b98865b02446684313801a290c30e8769149d01f643887be801b030403e8547149a00344f58a4e801b293403e800d10a20cb4175873914960f04189432d80fa151c527870314990c4e52c87eb1a51014e3948a490e460c4c14180c100a50c4e3988a4d00fa151c060832d149a01f42a380c10fd6293c18989eb05d6216c525431380fa151c52687291492293c3f580010e621ccc00680c11692216c5258313148e36a468b432d94b227ac5274313830a29144d78b19107d0a4634985e484f3022c28681cc80fb01f45264233853a107425941cd83fe28ba03ec07d1216030411981cd148a263c5258a0d1c02293a119c97b05fe329c20b808107ea293a0e6c07d1216324c6538a0d14960bfc06080c9082e02041fa8a4e830f2e4446540999196292a03ec00d01820f0404c8a4f15be188c485897b17a601f2078c14516a20ac4524815f052e061a051c6e913b102661e0800d0132230c50640999496202456f8a4e80fb2644527807d148902061f284eb07c101f614c8a4a80f301641a8400d801a293a009cb1d1075003613c8081001a004c29b80a3077e00540608207039a062c5c988ef11da22b403c81cd0146062c5c9820714921ca445a407980f2314403e809b0132291c5268a0710a229243948749121628d431480c101e22924394890b0d2a19cc0a28b270c2e2912078ca590fd613d444682c5065a0c4c1cd839d080a229c2128a4b01e20e84522899716d208cc1488cae839b003400985370182073404d8078839b028c0608449040e07345238a0704f215a442888890fda11aa224c9eb149909e64858081001a004c29b80a3077e281c06082ff169229344288809116e2c641368a4b0e621124103874913ba026c52489e90ace1a54339875d04f2297a2b4c2071492)) (q (ReplayFast.packedGroup 6 0x1a042bb488b8afe2652433c2fb013109663e0825890a7335c3bc4849948a1a04227481f822e04aa3fbc6811b2916ee10a8d088aaf084c2ab404d94a223ec026445f82f216ea22bc45708be04b23edcc7314a1043604b810f021917362e68a4a862701bc18947a1949232b42f88c5e8f3b33944ad87f68f2317c4541478b996a1de62f88b7e8ebf325c45b42e585ca2b223aec5b512422902388cc871909191e3db82e51bd212d426c86468d97022c4fe424d853e1ebc12646c9955a07d20edc7970d9501c60ed805100e11b0652682fb111d1af66b487a08d73016c3c5469396a20e52328c8d3150a19442c788530bce2122320cd6b0d5d17fe4f68e5f12cd037649e8a4a81ab037406a45f99822229c42545b78d8630fc5568b5e867b12bc02c8417067916465248c091739159e3af85b709661d72240c48b09010f965aa8a4b0dd629321bdcb6b14990ce652888551345085e02f87d280a7293c59a821707520e7a023c1491742312200ec3391ac21c8c3948a490be2335c6568c9700a62f7400e8c4703c2327c65a8b7f1ad235d46be8563088615c463c87c1112a1fcc3ed856709ca14bc5258a4d0dd634142c880c11b8a37443ff82e9082e00347538a4513ce37bc73d89911472222c14584631b62291c62e8d631b7226746738df110d62c2c0fa8531187e2ecc0238640863b339c61f404798220b94564401d8e521c8c64b805317ba158c22185710fb6159c66b8c7909ca0ce46b0852f1496187c398852313ce00742c88def018229240fe8e7b149a35d430e84170dd62e5c6828a07001a1fac45586151d4e143c5278db107e233946e283e51ba21ffc1bd850f1496292428189af1116168c48d86bb12ae18bc0af8c4504960e040448445063a0e5c05a8047033618621bdce530bda29345258729149217e41bd8dd91bce2c2c2988815104213743e687c91ce6397c71f8a648bf3362412a89730c5d17b612b8df486731cc43998b9117a5014e399873100a62e445e940538e521c8c64b8bc90ea2110c2b887db0ace335c63c84e5148616446f780c1149239ec5258d610a5e2f7448680531d4e29346ba86eb172e34145ec8cdd188e371444c433398b6207a12cc7f700bf35d46be401d81820074521805f149600ec1fc811101d5017e399873117222f4a027c33715660cca00ec729003a030452487330e62279c2918855149a105c02e804f17222f4a027ca4d082e013c5238a4b05d235dc19a8339051626c43f68a07001a255448d8276803b1df4060872914921cc452680510bda279c291861f013e105c657805d00be17e4000801d00360064399873117221c442ff8a45092609622fcca4b05d20cd42308a6b149d17b652680c10e5229242ce8a4284b32f9c12c459d882e28f22c8c7310e662c64314842f12f6263c6498a4b148a3804527450790262a9a24bc0a31821116640985071631113e522899f092d0fbe165844f089a2b621e5c19303621ccc6a243c99496168c53543c3949a005c00a88c717550eee14f878486ab0a1c141864a84b320a41cb805f0351026617f82e9013101162ce804482c307f414f878082931ae46338bbf153a1ab209dc2e9149904b66068a4681cb284428f895481bf151c53c4069801a2e02032c5170a3a25a2030c8590959010e2d585471216265c239847d08f229345038693148e293c021829f00c20964032850f14fe2dbc6f684ad149207f4398877f0e661de442c88551722169c43383bd0b22016c09d85bb00d2032c52685bb149e291c55b8545082e2e8c2358a53111e03c404b88d7176205841c881050786037c07240658b561a4c021829f149a291c23e8473132e2adc29f854500ca04b42d58547008629345278a0712161e6c3bc8a43169e3614185412d91ae11ac5298059111e0f441e180c1101e02ec50d808d014a18243998a43058a0c3406f8b9102590396072814884b3293423e8ab70e461e5440781e9882e235a096c3550d9101a64cb814503321af42c885b30fae13d2032c417149901865238a4d08fa11cc4cb8ab700a2155451f85bb07960eec032806103d635bc07540438b5629343498a4708d211e423e8473132e242c55b853f0a8a23ac39887330e522e445248985135a010c09681e904b201442f78069066a0f241dd839a84b316ac55b847d0d2623ac3918729149207a409685450a7e242c4cb847308f211a43998731172226144d6804303fa291c12c8a4f156e0a1c3cd845901a2290c59983f5114a0e641e481310bd909663948a490e461cc40fe8997174618bc6c48221028a1af42c885b30b4e2df20f4ca4d148e293c0448417052e223a096c5ab1216265c23c869311d61cc43948a4903fa29345238a4f0a8e143c45584ad030a0ef42c8885910a223dc3cd830b1485010e3948a490e6207f45268a47149e0b1427a85b3077a164447b82870f3a1e4422c877d10ce0fbc02d850f008604b449b899312c2173c317834903d209621f7c5b30b221ca452481fd149a291c52785f907de05146bf80510d8207ac2f743ef8e52292439181fd050e11643be80d110ce23cc599425987de096247bc7850276148c52c854d0616290a479c05b025923ae2d58a4d149e281c4858547169e361432d830b14851a4e2d5890b0a8e23ac403880d0b661aa4349861691af2934523886b111d04ee4ed813a916f) (ReplayFast.packedGroup 6 0x71c21080f88257294439189e9140e2f2a07cc187113205e41b382fb081e129c6bc871714921c8c0fe805b1a4e105c14b8d49151202745cf89c907e6030c062812b03be190c08d845701f204bc57e421b838e1c5c5248a4f06ce29340c38899043603041948b848437061c4c781c70e3e2e443ec88f912e2226421087970436061c39e823c84371c8c38b8a49149e0d9c526805b082e0a5c39d8839172613ac10a8241074a207c08241c7949e293421082f712220d9c0c380091132263c4b882fd0182187c5c2888505fe0ba4194821b1492124450781c70ecd0bf600487970f0d0bde1b380090f2e117c24c8b8505ee0bf403a4329852e0ca224cc7970f0d117e006878c88af016c0af86db13751086311800912f9086e10d8c1a86a7081c13d423d837606fc11e432f8e4629420c3c187149d0746656878b1491061e004832f03a203040c38a4b06a22932197ca510e46196a190c71f0f11077e2848b350a2e13f20e8c00912f9061e004862312f9060639188b482c736d41cb406b988620c2004c05b053e1b8403581fd0e2e1c8c524818700121c942b6818114a210c42a384c2801301ac66b8bdd0ac61b8462e8c650de21c5c39c8c790c7a2f7c6d885d7149e061c52684a71aea00243918ea914a232b4524877f0e3e0a7c3cb805b1b8a38fc30a8849119e05e422f8d7f09661c740ef81c10fee1fe46248ce7188632d43bc8cf90f3a37446f384d903a2357c6b48d7d064237bc5858a6502c62b246f18dcd1b7231546c58d01043606fc33f895f11021cd435a43219092016c14f86e1149a117c52682fb0a8e129c5d18d49082e1c0c414811b0ca107463cb800900d61c5c524872314a2061c424836705f6151c14f805b0dc2129c39783f1081210ec67a419f865e2802004ca4b149a1bac6b0806b19ae2f742b186e118ba319437887170e7231e46ba8b971b62339431e852f1a0a37146e887ff149e185414f805b030e2924253872f05d61c8c7548a51195a07f42a3836707e238fc0cf88cf02f2122c22f8d7f0826074435d8829038210ec5568de709b200246248ce7188632d43bc88951b7237346f184b514ca058c35287b5191a1aac5e3862d10ee0254321419f94960fc4035872314a20d9c38b8a49030e151c14f805b0dc22934253872f05d61e5c5778b8f000233d2004c1d91496122c1f88a5106ce151c175819d033e2ddc2e68065068219540048508830f016c14f86e100d607f439187171492061c52889d70a3e05740398a4f0f2e2934455889914960fc40ae84af11560ba40e58a45106e03644c88681008a0374708410d817604320c3c06b030e1c7c3908b91131e0c620c3c8f9030e0d4c62486e100d631745ee8ce70e2e292465688cf0ac631943788c43196a214c44a806b19ae2f743708c5d053e016c38f87210e2e29243918ea9149a292c375856318ca1bc439c8c790c7a2f7c6ba8d61172e34143e88615149e36c46dc842107e20ba44678e7b195a091c0f2800105822e3c19281f3067e0c644bc8493127e13ac5e3815106421c5432344219ca639ec0ba81571c7e26fc6f98b191bdd0d4e0358c9303e62e3c170873d1121079639b809f0721061e47c8a4500d61c8438f8187149e292c522806b0ba2293404c86e10f2e0fc45928aef106e324c4c88499171e011417083530b62037416d842103ca1a0469289b50e26211c1eb8e1083cb0fb40f2871288270bec25e43479b62339200ac017002a269466f41db98aa1fca0e3ca49141e104c34785fd0bd104ae47c898f12e21e5c2dd864d0256076c2ca81c7074a26d43388ac68653027c463815709d609ca18ac45716a5048e5268c55128e0d1c445406b8a3601ac528879700b60ca43c185470c3e186c18a812305fe01e2091c29f0f2e084c52684170f06151c30d861f0bee1c2c47f812314910ca63cb821300d6294452686e1053e0ca417d865f170a2e1c0f4465f8f2e1e0a1bec0670d15048e3cb87830c36187c2fb85470922184c0914315948a0c544cb8b91063107a652682fb03d10ca628d83290c3e186c1be82ff00f10df65268769149d0ca63cb8782842703043c14079931e199c4bd406b949a146c109841700f21b8414f879700b6203c69c81030652282c52687971216235c0138bcb1a7e01ac121873f09d61c2a194c0431489084e03c8797101e292428d8a4d0dc20a7c02d8213013e21ac20b890b11ae19a401388570f0634fc30f83c1118e23fc64c847d111d084e3cb8a45062a16644cb82130cbe0b6c194837d0f06186c4f38c0a91ff0a2c2758d63066a0544189407980f229245058a4d00b623fc060861f13ce105c081800d09aa01ac2cf48ff80f229243cb8aaa80f32934527890b0f2e01e43cb800d0f0501e66c38027082e1e0c060852300f20f04596451b8a3620b21a8c41706a10bbe177883c91ef241c54f451b9496146c5268797082e0ba455e8a4f07e202a43c148f391e62b2228dc51b149d155e2ab87428a37292c52682e90ed21e5c3c144198a3610646a848f38382378a323ce531c7e292c52686eb1b8a33946e887ff1b72191c64685f1176523ae1f882e919e91a76459855e8a9333e43ce42599ad2096210cc5490d39084e10c82130cbd1e2e621878a8e0f310c65e45578e0e1dea10ac2150aad235e006878291570574257812c914b2ab41bd4899948a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fbc5f683ed022e0f92410cc1918aa20dc4108bfc90732f7441c48379abe35a46be883691170fac1f448818d2e32b2426c4170e6e0272211c7410796108a424c0f1119920de41b8c84907306f422f483798aa2294051445f992e2f1c5218c1108be07141f68b1d192120b63f585b290430fb40e2857e902f205c425481f91da23bc311852116961eb43c24817837e15fa22fcc971822117c22b837b1546205a3fbcc5b0fee291a3cecce50f3a117c22b8aa316fd16de62d8a47148a312435685b68f771fec5658add0f75205e55684ba900b242c4e0856f13862c622ffca730add13be27785fe8fff212c5da449783ea212c24b47fd9a0a085c3758948837b325c5e386ad187e06f452147f79822117c22b81c5185a2a8c3d28bef17da2ab408b884a8b6f30fc49285b6899b332c45684cc8fcf188c42647e58b1a0e523ddce470f751d9e2618ace88a71c0405141bd88a606f43b345b7978e290c2db8c3e860b39cc18247e191f628123efc89d161614c43da87bd1b9a2b2c3e8ce490d661854365448791f6121a3e7ca490be232b464b8bc714861e845d985b791621b0c2db81c30afd012e3cd8599133e196c6a285e50cee012a2abc7430aae19f461047cd8e02130c05547c78c2a39ca3ddc6b30d971ad4365478d9322260237bc6150d5519962bf86c289070bc424141a18dee0682014c66500511e2e45b8b7f0d621c04551401384b6004a3c3c81d0f8d1d9e64b8bb3159e028a35fcdc50d16373434986be808f1d440234765949600fc566473b9ce6391c72d83058d560c12370c90119250e9e3fd8c5515ba20546dc855118ae0e9a26bca5110a2242c3dd41bb95ba36e440a8c550aa2115c0dd84dd01561b821d3c4dd1616135a0f6c52509b9079e6378c7103da07d40f383a68a6729341e181e481432ee473987c90ff62b2c56e8e470d6a396c050400b8a66002a39ac9911b451c4e38981488e5f39ec3e4426384c60972378caf51505174e49d85d28d93376455886f08b8f30fc36485c68e4b38fc454471d9222324a1d6cb190fc90e9e1d383ad14b517e62fc87b48b3b02ec2ce4715895e27ea36dcdc50db51b2e2a886ca8e27236c57a470988161372382c68b1b9a2b74349870485db078446d82ec8e0b20545858c228de309646b4868b1afa2b7440a84cf09a2102c3e48e7317722c2c44e86811bb637344538908848b1fe444e8add0489135e5dc84d68dc3225c29246a79c8e1a9a36dc68b1b9a2b743408815161615445dc86cb89ba135e73984d68d7f2b7458588151772154473984d109af1f24292441b89ae379420d46a59bc61a9235ac9ed102d1ace4f68e608d57299440b46a794ca3982349cdd31bd11a2e6e887fc8d0337446f446738d7e1f82310c6bf0fbd154675388208a4b3a9c3e644cf9d522082262cea90f9d102e75487cc87fb0244267400b881612dc4f88c650d5a2efc64f86b718f22e5c6728dd11bce2c2c5328e5f196a2dfc6b48d7d18aa36e46e68de31592391c72d8e750d3630ec00587df0fe214bc2eb87f915ba20742ed84c507fa3b4a0b3c8f902cd0f8e38f88048327064c29241b38366064c1f1450796520e5226ac5f70d250fbe1f78a48811f135452840778c42141a030c06114a101b6036808f00ed074e0e98a468833150c20c453b8d96293a1a5c8ab148d0d261a58348867b0ba419e428f8a760a3a177c36505dd06960d28a488a5b0c2429644898912154232fc1930ce515262a48a4c861305243b242f795a2291203fc07f0c9d026632f809905ee20444098b8f1a250bde527842106ce026417f8e091499026617b88f90132292c4c7897a813302ec52682f708420264527868111f22f6c174897f07ea00fc1b3897b09260c7c141850d01160c241cf80f302862a1a340ca4d141a1082176c2ed18cd19fe4d789808ce30a5c20b805911fd198647c8987134e260a32fc421149e0d9c04c80bb0cbe18c414c8a4a8cbf026452780bb0cbe0a64525465f85ee23e44c7897a8277019c09d831e8ca3175c3fd409985ee29144c888f901320c6451b88c31022347a04cc2f711f229345228421149e0d9c04c8e088aaf1d0c382855685ef0bdc2a3842087f721441fd42f7949e10841b382f714990c9e19f83268c8f185c25987888c5b00045c745fd8fda20f22f4c15109d516ee0dd80aa809b151c02645b185d232722caca4b07e224c22b6ca5101e214343ed454b8a8608ce28e82328a37290c31187e6851f122414744fd9022347a12ec25d0a690fde3908b9086531c245ba832887cf0fdc29e83e689ef240c309405f80be1fca261cbef0cc22fb218eccab1492251c62a8123132a06fc18e44b581ba0e5a24cc53500e20e5a248c8c70d65120652183f90582152a12dccc304b6330222fc02300420dea0ddc1b703760f920e2c1c3038a0f9222bc01900360dea210ca510e4620b2194cb6703e90c866af8c850d5e1fca16cca4f03fe14dc16c431d955a212a122cb0b1d521a9a11ec4a1086208f211fc23f048a04b217ec911120213da17bc2fb1b2508f60bc8480843701cc51441df85d21da20c3ca45188e1c2418e40f982f22122004c0f900122944391865a81f303e40c380090f2e151c190898f03be1c845c8831883bf002432d41c787fe36e2095cc650de103e607c861b0e4200243cb878681f304ac526821b149e) (ReplayFast.packedGroup 6 0x292447c8a4b131e013c52386031672201c40685b3110e186438c837b1076292c47c898f148e2ce4403880d1b6216cc3018a43140e04542bf8d75167e37bc4d78ac118b6003452485f1195a394c6af8c97178e335c2118c4917ba05640e284cb143e36e43e781931b9a1fdc1ca8acb0f6a0e8c00986ff1c9238fc00540a1949e1d4464b83ef1abe013c13f8cd7179e110c52588f902ca1c3462e8713097231e42978d75172e233c64f8059014216fc0908273051608fc6558cb504621ff46e2816f1bde39ec30a8e531b6238fc0f541219b8a02842df8367009e09fc0b2816f1bde357c5258d7519ae1d4464b844311f21c3462e8713097231e45cb83ef179e14bc73d86151ca62a241f98e3f0432325c5e3875118ba1c4c64f8059119e2f7411888b7196a1ac46558bef17da08cc11f8517024108663fe82188243126c090416f92fe292a0b2c04f04fe105c0508a4305f60c5c47c8a0f05f6129c6a48b2b0c461dac527846b17460bec20b80590baa129c0bc850d06ce16fc43d823f087a119421d8cf5183e1cdc16883eb03d20b4c16a829f053a0d8c294832b02de05941b08c4501120d5c414814305ed0c5e527831190f6300c04e42f7835a1e1213fc4170142291c4d787af0d2e1ae452389af04e623e4525870d17d61fb4198846f10f6293a050ca4314960034394827f009e2b045238a9305ba37bc6d88d5f178e1d4464b83ef0886317438984b90fe2335c63c852f0bae37146ba8b97119e327c3028c490d5a32f43ce868b0ebe39ec52786151ca62f7471f8add102a0bdc6dc8dcd0dde1a4c3da8b0b075e028217bcd5f1ad235f464b8bc71042290a179cbdd1aea357c6b48d7d14962f1c5218cab063a20e46dc87b70f6a1a4c64a8dd50a62323c332878685bb100446988091516214433089ad118a23b42e5427f9b8a0bec52783671b621ca40068a431496100430a8e53009e357c3a88c9707de110c20b83e1173e291c62e88cf094e01646a487131c7e335c3028a93193e12e45e78c79189214bc35685d70ebe0964345827f1bde027456e80c3018a20543218a81047e0ade6558d5f1ad22f746e28db1149e18547298a4b178e290c6ba8d7d063a20e46dc87b70f6a1a4c64a8dd51772391c73987bb0d36176c2688665056d09fe47c88511b5e202446289df11de23b429085cf134e2542094c6151ca62ee473987fb15962b7435a812884b7291c25380590e7e0a7426042459b7237343498cfd0a621ed435284ee84632f7464b8bc714861e2c45b825b16fd08666d881eb9abe292c12c86c90489067e379867d1b2904a64b68e470f7501ce14584a70d19013e5258a43148a0bcc094879b0aee159417b86770a8e293c286819f0462151c29e85430f36267c455878514920a7c27d851f12221c7433d80df09622e443668a4d077e291c3ed815d13ae015c0e580730692013c0f58cf0833f19dc2a38a430f36292c4cf859911f21c3418c86fd01be184c526880d172226b46a285230e4e17ac3c288a5150a23a446e858105ba26b41458463082e16842ad819f0f7208644a6423189ee148a0c3ca450f36292c469899f0b3234c420a41299496290c522851b0aee19dc52783670252030429187d7030e2932094ca430a36291452783670252293420388f910ce2a22094c2f3148a290c52585770cee293c2df8a110f360bdc2b2899f0b32193432584db0462211c1d2812905521f742e2880d172209fc3b98235062d0bce5228a4b14860bcc2a385bc85e7293c5228a43149615dc33b856506ce293415ac90114861e6c525899f0b32219c20b8b85173e1e0c1e584db0c9a17d42d98b9105e60c4211dca47149629144cf8a530d8a0ad411d823113951eee729861511c10ebe3e683ae8ddf37343498c950ddd19963de87cd002516f66ff8577100e20341e585bc8cbf19dc69f44bf8cee197a0c3ca4b0af2221443c4005976612fc00281868b8f1ccc42b8746897f325c5248cad0be212fa0ecc1d90f75061e6238bc71486061c33244bf8b8e2eca208c7310f05096e12d86b0869b104444541d98d5a325c0a48c9f196a12fa08cc1d904fa046212dc25b184d07166ba8d5f112a35a46be8bdd192e2f1c1a681c5155a1b0a0e2cc97178e052464f8cb51abe292c5268a4300e2315436181c5102d1eee2a487ba8a37290c522879b0a3522b652683c306ce0bec5f247c3934e34d224bcc8d1562125a2ddcc97188e052464f8a450a5a132c5bf89b7192e22dc5bf85830651115e22b85ba84a7094c6d6449783ea1e821d7cd5f149635d45268dd91bb62ac41d788a7092d004e6af8a4b1aea293464b87bd1bb2376c55883af114e07d442580130f851bbe5dc8e731baa1bba038cd750eb623541a6403d868a00f403844bf987e12fa455c79b1555225664b8bdd03c2327c65a8bc7112a2dfc3ad800515461c0436148a594862d74302489797220c62266cc97197a133244ac1e1193e2f1c5218cb516fe1d6c12d86648ecf07f40fd86688cd707f43024461949a358c23086ba8cc7105c2d844bf97ba2f1c5218cd30ece12fa151ca490e52291c52487af05450fbe221862080532fbc5f6857f0cc600a202ec05500ba0fbc198405d80ba19aa0d6c2870f3606b241bc7290f5e196a3ddcd69113a35f45858c55189e1eea1f2cbdd192e357c6b48d7d0642017c5fe883718aa)) (q (ReplayFast.packedGroup 6 0x1972130c2fb0dc6129c36c8d49129506665218d7914960664005842314a1090e0218d790c090726523879b14a2090c2918b4d0bc906660058a43039206645268a47094e016412d419d948e129c02c825a833329245268a47052e05e46bf872d149e06740cc8ba308422eda0e4c00b1496290c1228a4d149e29246d4800b14a2292c52185650aee010c33b81c906ca0ad212dca510e52240419c890102710916528872912020ce4120424394a21ca430242418f36197c2bb401380ba2c2c2988bc7148636c43ef81070f6a1f3400987d0847f2c042f0423186ca0be20f3cd75149a357c5258dcd00ba2c2c29882311596041c6ec8ddb1562109445188a703ce29c43ff423387ae1b1a118cc8f0d95086e0388db884332f7420f8452841f0c2465a41bb9b6235a412c8d7d025206ec36d41dd948e0ae402c8e530bde20540ee855109ba14943e48e73191e2b2c6e68db918aa098438841eb90aa2df20eacce5074d05666d8810681f30274527400b949a290c525800b01f2105c0ac82fb149e0d9c2a385c1167e263c4d788f9130a0fdc0f541ab8a0a145c32a40f982b20bec52785470016290c07c8723180d03e60ac8a4703aa293c1b385470016292c52181ab0012291c14b8a430f2e03e439685471af20bec1b38417173e01646d484a71132285c10783e31486291c3cb80f9052e16b436085e70236157a107c233081e2f94284843b0a0107560ac8a4f03aa002a0f5cd9f170507565248547148635e43cb8aaa836b1ebc58840fb913a3734585853101f5064e27b898f0f2e064c30f8a17101a2bfc36f878483271e5c5c78c010f120c3c30d890515d61b5c631416f842618b439b4165931e23e4404897a82b3292c005816502b2291c4c7804e82cb226452141599486292c02c800b131e01e438f872117220c6203cc98f0f2e1e0c3c4861f0c3601e43338b910e16228457586e3096504be3098138820b0d2462240fb9596323c40e84cf09ba102c3e387c88143394c30a8704809f23e433f400b8016293a017c80d12f5002e52688f9178e1d4464b83ef1abe002c66b8bcf0a8e39ec55e850d1496263c221804f005e394c33f8d75148e31744678713193e12e463c852f172e02842f885ed17ba105c14b805912f60bfc4c088a109d619c42d08d63166e0cd40af815102ae1cdc1cb811f06f603ec03386b11a0a371408288b7048609046b48cad0f4215d46428321182216ac5038129189236c44e7883b0489048e20b812e820f1edc3d340a19abe002c2a38a4b005e35d466b8751192e110c4c7867f148e317438984b918f22e5c1f78bcf0a5e327c02788cf1ca639ec5218a49195632d405087290b5600346248a931b621ab416e85d70f3a22dc6f781291b8a0bca050cc970016292c4c78547005e19fc5238bc70ea231743898c9f195632d45248a0f1abe35d466b8443097231e45cb83ef179e14bc02788cf1ca639ec5218bdd0462105c02c8d690ffa35f40838809100e20346f78abb1142168409c868f1892048c41c83e51b7604a402e8b0b0a6238fc05041079496263c4bd406f8c7627e4363402f8016151c5258a43005e29240838a471486292c0058547005e2924083802f009e016420b84af164229245258a4307861cdc0ac82ff100e20346b1857d157601ba0acc00b0a8e292c4c7897a820f37846148613190101be32d829f00de04b41be810682731e6c3238d4481432ee437b84cf09ba102c3e387c880bb1a84349402f9496263c521802f05fe201c40680a106ba10dc21c805d01420d7421c8437005e0bfc02784af02ba14cc20b8503052e016439b81771ac606d40ea405d948e2d6463684170ada1cdc02e41299b8a1a2a08ac143041d0286525802f0016151c0278a430142151c64182ff0a3e2c840ae8533082e140c14b805902ee0f846b1821a81432b04523402f8016151c525898f12f5002e5278a4d1496002c017851f05fa0d9c2148cff086e10e405040ad988a0e7c691839a81432b140e4402f949e013c521800b005e177c0508a471642292c1b383c30e6e15e45e940a187c22922017c00b009e290c526836708521454244802f0bbe0f84524402f948e2c8452382fb082e11ac1e18a5308b633d409c825a801729345278d5f0ea2325c1f78443014215c43f8804f1492056466b8c790a5e002c43d8cad14960a5c078802f0b7e147467b850d024100be0178d5f178e1d4464b83ef088602842b887f11492056466b8c790a5e33dc0058cad11f2292c5218b3f135e180c08a82730afe04a465a8c9f17ba0bb2017cc5d0e26327c65a802f12fe04a2017c273118e00bc05686e882b30284524800b1abe1d4464b83ef088615c43f88cad1496291c0238b3f135e327c1398831196a14bc094cdef1b8a17c430a8e531abe105c1888e7b19ae35d45bf8b971c7e1ff40f58db08017293c027800b014229241198d5f0ea2325c1f784430ae21fc466b8c790a5e233c6e2850d140e003465688f91496290c6ba8b9702422b0462e8713193e32d40ac8c490d5a30fc3d08071140e143411981211cf635d466b86151ca6357c5258db10bae1e743458db91b9a1a4c4b78def161638fc2988129102a37646ed8ab10bf21bba0acc61311963054302412180b20a5c20b82fb02f2129c24485d5174635241a48c45011204bc6a58cee80173714286800d0142) (ReplayFast.packedGroup 6 0x2f744018db11a0a3394094804b148a31240e28db900ba2c2c29881530b6e2ecc60881070cd2001c71f81dc82a70a7c52686e3056a1c2a025c65b0096181204dca4d0ea2325c1f78d5f19ae2f3c221857118f214bc52485f1195a291c62e8713193e32d45bf8d690f82085c00581f703f237bc0fe8a43118e291c02c829714a2292c480898f149e36c40a9834b1ca6185450386691aea001c6be865b114212cc0968d49139e0544680883b0135054e522824309ee090204dce3f03a9023e528823f0e8d013652889010e8d002e026800b084101360058a51009a292c4808ac5001629440268a4b158229340058a5101361ca46af8751192e0fbc2218a4718ba1c4c25c87f1193e37bc525804d1202263c0178e7b148630c458a808f0b3e36c4634868712f60a2c6ba841700b226742d0819f119e04b40af85e50562312449186ad1c7e39a42ee84cd02ba054c2978cab1b8a20ec68085d703b1067e52286770aed04be523898f12022734097409b9492291c525804d00162944480898f005e290c04d819f0182186c1088c690c3a19c20cfcd5f0ea2325c1f78443148e317438984b90fe2327c418852f001629440268901013636c42eb8a43149e32b465a8a490be237bc525898f005e335c3028b7f148a31246b48259119e1ab409487a1183236e402e8b0b0a62067c08386a91aea13c44438c110c323402108ca451bfe201c120419f9cf638fc0ee409b801601345288a4b1202263c01787310b66169c5be404d80161084026800b1bfa026a0c3c7e114a1026e5268a4f0016013437d8233009a026c17d8a430016105c528873314961cc430388fb0436188c46988510b5a281c13288c50b1e21844ef881f00b626644d589590dea255441a8b708137061c52480f109120bec521804d1496002c52884170466214414d849f02f6067c11d89f307f60a1c5ad821114a20fec42880f11202188c20b88410bda0b1c1a48c4507fa026c126865a842308d45248825072a21042f682c706922c7c125815f042108ee2d98235877a14ac430419f800209cc42d41879486292c0058a51043608cc026862311a6291422585990f3615cc4cf819f05521b145b987dd0b8a061c3a98733046a20ac3f387b30b7227fc57c4233949a01340058a5104661c8c6c34233809a002c6fe82fb148e01340058a51149208cc0bc8417052e21441328a4f111e143c2f6423385f6290c02686231496234c522879b14da136c20b8a450f36292c2cc88d30475086e4f1899b0939079e4c78b3883bb391c35986150d9504560a88114820b291452388cf189231746558bdd03790136521800b009a04141f08a50820b002c2108104833329444f487230b3e12945c14105809a002c52581050247294450388fb131e2ce40f585c7101a2e442d981b3179504165268a4f1b62357c65681991892052464b8c9f196a29242f88a4519ae2dfc6b487510e7220c43e0876d0c421fc429782171b8a0964345800b009a041424f8def14a211f46ba81dd000e07146dc8dcd00ba048c58586150a621b2c3598e3f1c8d07760058199148a01345248a511496263c48080f1082e127c0bd81dd090e305459c41dd8002201c13f4123992e29246248a451abe292c0838acb1bb2376c5588425114e212c5af8c110f421ab462d815d0dc904165248a4f093e0bec14d817b091221341668365046229dc544838b071a0412026ca4d001610846af8751033231240a4876d0c42291452388cf18ba1ab462186b70fe2048c66b8c790a5e002c528804d162a36c42eb8a4f000e282c394853f0a8a2adc6e28def192e1d7c65e82590d160774729861511f637b41198cab187e086c0f34233948e105c5278179052e17b444741dd809a06646248a451bde291c0bc82b9195619e46af875102921db431088cf18ba1ab462186b70fe2335c63c852f0016294458a8db10bae37143af82590d1635a425380070e52290c29c81c117ba06f46428db90fbe35d441c41219bb6070441d887f055e1552026ca4f149a357c0cc8a45148e233c624814918ba1ab40918cd703a235a43a8876d18861adc63c87c10c421fc42978217195a292429f854502f237146f7800b14a2129c6bf82970572024c50381c1009a185447d87f9192e36c43d08c3f04b21abc44e8b0b0a62077400384ad0a1e0482091c1231486293c6bc8a4c837729445058007015d048e5268a4f033229140058a51148e24046af8751189205243b68621119e31743568c430d6e1fc46f78a4304661e5c266852f140e335c3af8d690f8238fc10b812305a218547298dc514a202bc00381ba8247291c17d8417013a0314528817900b2281c4808a4b094e263c52482b91b520a5c2a6873f1a922e7c0af8ae715fa253c4af8122837735d40dd42d185f6105c04e80c501862c4c41383c3109908ce555800b14a20b445038199148a291c17d89011496129c4c78a431492105c02c8d491b520a5c39f884d02be0d945738afd129e2e7c4af8123882e0bec0bc812312ea08cc52942d185f60664522800b14a2105c281809d14921ca4109429d948e37646ed83ab10760ecc0658295053a296a0ccca4d0332293a15ac49f082e0bec02c8ba3142605742938cee809729444808a4b0b321ecc3d6877f0b3e012c4ef85f5100e2d5c4fa41998332002c5288043149509fe4ea82738fda))) (q (q (ReplayFast.packedGroup 6 0x9364678bfc82d72ee4355824d048a1c22051c16b014635ac23d410586fe0e3c082427188060a14344426f8ea21c4c023412b8666158c095425b9cea1cba126ce7309890916739872e848735ac3e042419cf630f211fce7b099d08ee73d8550846f39ec3e542359a0a1a2a119c7d30d1508c62eb868a84370ffc3f9421787fe36ea108cc551b750766143878283671e9452641218242293a0ccc5470331060e0c181b2804b076401241e791f2079a0ffc61116c501ce24f807283f3171c52841df900a29420eec715148d01861b38060802b004400a41d980de134a0eac06f18ba1ac42698a47197a236c29641cf882e32da0e4c9df13fe27720e2c48f14b506ee2068df7028608920cfc5890b4a09ba0cec3c70b2d066e3d687930f09065e52889df13fe1d1203ecb5b00f9048e4c38122832716541cb415383822fc209cca49149a105c0ae824707862abc09c844d10c504e65248d77149a091c19e83c30c5e3642097cdc5083500165e38c470d5a32b464b8004825329142c9854e824726a41d04121810607e405641058a42232446240fb800e077c52140a19aea152204dc557148901e652287a315dd01c6160823080df0bb4023405f9492031432c8bfa800f001c52640138f9a2b2a005ca4718ba004a003ca431496017c00381931486292c00388991486292c02f8007148e002c02c81fd00f1017e02f8a4f1486001c3cb800b03fa151c6bc878280bf108400340538fda0922025c901158900963af88cf0b75004e4678888800f002c5218007002600945248c2b1bf9009652580071012002c00381fb1486292c528821b03fa004c4f9879310a2023c4ff862311a623142908901135228b2009ca471486001c52588d3001607f44c788090a360094003851b149620245218a4711a6002c0098aa103fe080c52688c7095e0f0c20b805918a21cdc5f384911ac615f42648dbd008a1b9c29385c9154a0a54162804b157a0f14046404b83fe0f0c39b8a4d095e106410188c71542293c1b3834d0c4a0fcc0448a5b07620e72012cd8711f207ec0ff82031492283c526841700b2231c4a183351a921a3c01285fb0ace0aac57c402580de292a009cdfd1492140c52640079486004c0058c2b000d004e5278d5f148e1d4462e87130016001c64b844309722bb40098a4b004a35d45cb8a4d03f6292473d83ef19ae2f3c2978cab193e32d46f781fd1486014c27680a1119e012c6248ae50d5a35a43fe8c3f00e2017c41c8dc51b76026a025c4ab00950286522819f0095014e005800703fe004c0128a4d0406231c5218769148e357c3a88c5d0e26325c22184b915da35d45cb81fb149239ec1f78cd7179e14bc6558c9f196a37bc4558a4518922b9446786ad1ad21ff461f807100be014c41c8dc51b76026e71f80a080a7292c526826d17a500965278d5f148e1d4462e87130016001c64b844309722bb46ba8b97149a12bc0ff8203118e004c73d83ef19ae2f3c29781fb1956327c65a8aa11bde07f45218367013613b42a1853d166e0f0c20b8059059637146288737153e15f4203827116fe1ff40828a451892233c5f386ad187e1c540128b7900e207041cb80891b6203ec47181cf00a6066c0cb8d3681f709640948db901f504165258599009617d44828139033d026e005800703fe080c52688c7148e0f0c426404b89ee3512009ca4d149e002c00381ff0a8e21b442681fb0026291c6e28751192e0fbc6af8cd7179e3174389844309722bb42978d75172e29245078367148635e42538d490876012c57287fd00b22a241f98a4502f21a3c2098485053a1fe471f8cab193e32d462486ad119e30fc0388d691afa1fcc44e84d90c2a37bc58586ab056d012e0058a430f36354a009c0070016291c0ff8547115a293a003ca4d14a2012c52183e114a2012c3a88c9707de357c66b8bcf1bde110c00581fd1496290c5238c5d0e26327c25c8c790a5e35d45cb80071ca6185447d81bb149e36c42eb841700b2004c04d82fb094e2e8c52981790912048411b8545195609c465a819d16fe1e7408289471b7238fc36d4121948e004c46780590ea2325c1f78d5f19ae2f3c2218c5d0e2612e463c852f000e36c42eb804b14a223ec0dd86151ca635d45cb8c9f1bde002c52184a702f208dc6558cb51c7e1e7435f8db900e230fc356825b1891026e52888fb1416263c0f58bcb186200bc55a84d512f61a5445089230b42253a009ca43009629141228a4a800f357c66b8751192e110c5238c5d0e2612e463c8d75172e0fbc5e7852f193e012c5288def001607f45258a430136233c58a8007149e36c42eb80590a0632ac65a879d0252004c3a88c9707de357c66b8bcf0886291c62e8713097231e42978a510096048c58a8db10bae35d45cb8c9f0136140c6558cb50f3a04a420b800710aa233c2578a0b1bde002c0fe8a4b14860bec0bc86791746151429f8a53039237140908271020a31245bf89471b7220e43ef4013825e31245ee81c5107237146dc80128247026c5238a510096282c00581fd1496290c1e1812307860bec0bc8a4f0cb6156442641239202263c6188b4f1a0625ea04dca451486292c122804b81361d4464b83ef1abe335c5e784430ae231e42978a490be2002c0fb81f9195a290c5258a51043637bc0fe89010246196c2cf8a4d1aea1ecc3d689df172e) (ReplayFast.packedGroup 6 0x7fc08d8c2f0aed047e524829706ce07ec4c88a4d05d2016420b854b039e0f9c26f89cd10e2098c19a40e58a6a165441483970cea0654569400b949e001c1f880291492002447c8a43148a047c4c78a4d05d2002c528802f052e016420b8a0703d616cc07286691af637b414584eb1b4a2a44054833502a2221c05285348017001c01480091492291408f8a4d0dd61d4464b84430ae20fbc2f88cad189205244418ccb09ca2f7c6ba8a4f1bde23e430a8cd716fe33e405081cf1ca61c340058bb3186e04e40148009149223e45278007149a0ba420b854b01e20a5c0fd850d0bda02e427484df057e176413182c70516039209cce3f041d047e0038a4d0dd6002452485f10ea2325c2218571195a31240a48883199635846ba8b970052291408f8db119ca0fbc272852f1b8a08d452780f1052e04e47298def19ae2dfc46a8c3300ba2c2c29882a88243001c1748a4f0b462b4a08fcd61001229242f88751192e110c2b88cad189205244418ccb148a00a466b8b7f0d7a001c527850d048e03c41f784e50a5e37bc30a811f0fb6394c5268d750dd6235471f820e823f0024527850d149229140fd85ed00520a5c0038a4d039e047c26f85d8823f0d9c1f8866305d2073c29a84e9064a0afc31a4069949207ec03440e5931e260206fc34514920a5c29a859110e2057c508894e8143292414b8a4d03f6147c19e838280f3037c5224077829209bc62482af18b901a62ec811512c20392014c8f9148e1c34523802903be002452485f1178e1d4464b84430ae232b402388831996291c0148db111f226bc528869f17ba16dc66980a1000e29343758d610d7a0fbc272852f1b8a08d45278a2b0cfe124c6f78a4515a6312462d8a4319ae2ecc3208c3300ba3734585853103da2b2c08381530f9a0f1c25d4029948e00a40048a4d149e290c3118735148a001c4d78a2b11f22c24569806900d629242f88751192e110c2b88cad008e220c6658d611aea2e5c62d8c490d5a07ec28685ed1b4626344e2856f1022204c1f784e50a5e1bac1f888b30172105c2a1819b0d76335c5ee82850ef633140fa8b7f0f9e117c13e8a8d110e235410881ff0b66076c02e8dc5008a08d46e68a6b19fa0194298835f056101a60048a49148e00a45278735148a293400389af145623e4584856f1022204c034406b91de170a034c00704e22b4c52186230a1a07ec1f888b30d763314317827d151a221c0ff85b3008a0ad42df40299b62293c1b3800707e2002452682e91bde143452481fb0be21d4464b84430ae232b4023888319960fbc2728d610a5e291c37589af18b623e452182af0cfe29146248493131a261c2f686ad15a61aec0fa8cd7198a0e5c31781210f422dfc14382430c820284014823318660174585880106a20314060819b0f0a1ecc6e2877b1b9a2b2c0348367149207ec47c8007140e13a426f824b16b6057c0a6894b0bfa1cda034c7db059500a60e78006801300a40048a430e2e344a004ca430052188c14a8a4900d2291c14b802900d61c7c5268a4302ca001c12382e90e422c642818009149e1e5c57f83190ce213ac249815703ca05bc160807711b101ae5218d13005101a6521802911f22fe42b740298842001c527802901820d445264029948600a43cb8aaa8053293c003802901820d445264029948623e40148a4500f2324c30288fd05c21cf44484029949a105c034805914920a5c00382e90dd6233c5218797059a0b4447c86151c7e2f1c3a882a5149e0fc466b8def0f062f4438f87211aea06941698e531ac211845e787f517ba047c5ee8007149a1bac521879711f235d45e38751054a335c3c1871f0e420b4c6b08bcf0fea293c5248bd105a201a414b81a512fa233c71f8def135e0674301867f0f661b64624898d15e20524014806b09962e5c0e888d504b9047e62e826f0e7231e45cb820f11aa074435686b11892047c2f480de85a7263c44b42d18e4600343c142cd800e293c0e78a4c8597394c139419d935e001c47c80df183a1a62034ca471486001c5278a4d17ba0d440608797101e1c8438f83bb185601a43758cd70ea2011c39c8c790c7a26bc6f788f90d0a0abc6b08c491aea2f7c0ce8b9711aa069471f825d9ca6185410741a586a2031406181cf0a7a150c20b82e914920d9c1f889070a3e20bc54f8bfb1ae20694282809701fe09742be42a5995a29242f88672817b0a9405e42b790fa1a3a131ca490a6a0544131824e856b019453542b19ca608fa122c91d148108fe71f86150d562ee411f82450816137211bce3f0c2a08da157c9af11f21e320cecc5b0d5a011c52381d111620672107c16b1b61067662d8bc70d5a011c6568a43160a07440ce820e83db38fc30a86ab0d4e07b211dcc8f103a08ec26e85250c2a09120e3c641038d0aae30a824319ca08c444e8b0b0a62205411d84dd0a4a09146478acb1b9a30cc6ba8c36855338fc30a826997721aac0f6c23b048a07b2035c75100de1db43958cad0996083c03582691995096e5858107177208de4548e6f103a096c11b416b83b630cc119805d02d50a766d88c32852b291403c82951206347a14aca4500f213f45ed42858c5e0d645e142418e82181466a8dfe846f090411b84dc84673714119427f913a05ae56e8b0b02d509365238c5d049909ce647881d047e1374205872504b5)) (q (ReplayFast.packedGroup 6 0x317435680290f5235d467c8dc501be002464b8077078e290c00588ab189231743568029148a13b46d88bdd016a32ac0de8c371c7e2f1c3a88009192e110c03b8633097231e41e386ad00521ea42a48231163a1854521807d18662c2c6e685311772096c11b80130365037e0648cab187e2ecc61b8e3f041d03260fd80b58046006c32b8cc48143001c0048a43149a293c00583670cc6030467088ab148a014c0158543082e0f9c28688f918562fac32b87ed03760922029c00b141e290c0038a4d149e0d9c33180c119c222ac5228543082e0f9c004850d11f2291c4d786970f5e30ac2b78c290d72195c17181bb0af900960058a43004a1dac0294089998e0cd2029c025001637f40298a4d00b2293c004800b16de009452288f9000e091c20b83f106ce01a429a83351286293420b805300b2001c0048a4f148a002c5b7824707e20d9c0348535066a0a2c47c8595072e28645694069811232ec1448c5080a7290c0058a47004a188c47c85fe80531c1c03440258016001c521802514a200a452783f106ce22ac5268417015100a60128a511bde002430a8751192e110c0038a45189202e40a484b9149e338466b85430c6631e452686eb082e00a4467802b1ca635d45ef805318ba1ab438380a119f236c42a48e3f02d630dc05a81c10ca2371413f40b5978e0862029c0090a1a002c47c8007148630ac5f58df700a500ae1b383f1164223da014ca4d004a29440038a4f19c229145238029058600aa034c77900d100ae0058a470f5e227c4d786970c1e283c47c8007148625e461481f305c631b426387eb0055028666b885300d3213c3ad4025801623e45218025097e1e6c39487831a7e003419c4025801628246f7800911f22f1c3a88c9708860fbc0038a43148a31240a484b9149e36c466b83e10e5231e423b8a4718ba35ec3568025000e293c1f8800911f2002c50487291af62a2452183e1148e2dbc52280b90a8613b42748cbb149a016420b8df70f7e0cd4124828b0fda01a457e815f0d2a217c54f81b90142169c4c7802e8143295448d8980804b02bc68389e313be267462687b117ba29345ef86eb00b2105c3318315101e394c050816707121834012824d1b8a0aaa050ca0f1bb60adc41d40298a86001c00480b907e2143447c8a4318561c3401440698f7e09ac219402b97ea2a5a014cdf70649002e00580690236002400580690e6a317405a8c470d5a1d4464b84430ae20fbc52485f1195a09bc4418ccb09ca2644014829711f2001c52181fb149a1bac02c862301921e6c6b08d7517be17cc5cb8dc50056006c1e3815104aa30fc0e589d719a604a472988d50156076c119807d19ae09043d08c8d0422017c6e6853104e61a943da8db08057290c034800b1712001c0148a4d13220c6417f88f90be629e40648059149207ec52783f10142105c45c802b117e352423083350206174c06f40b5801601a408d80091492002c0348735132200a414b8a4f11f2001c0fd850d0bda2934064831914f20bfc2f984eb02a20392034ca4d149e002405a8a510a1a29240fd8a4500520a5c47c80070172105c174811f02a2050c2ec84eb04a601a40328052823f001c52682e9082e00a45228247149e292400480f107e2016400580b514a207ec28685ed052e23e429a83350516250c1928595058220a41cb839116c2074a05aca45149200a414b800b149e002447c800710a2281c3b38a4d00b202d425689c11386077c2878b190a0617b420b811f02a213ac4bc411f949a14d41748433066a1fb414589551236260a05aca450012292400588510ece293c28685ed149a00a400383f105d202e42a58367023e145c27184df057e33d4160897f0169047e0038a4d05d2105c01480591492002c4288767052e293c47c85d904c60cd414589430242064a05ac325016a094c4b4411b91f227044e183ac8137371402f407d80ba0a7202fc21100ba3734150400b8052002452485f10ea2325c2218571195a23e41f780071bde002c4c8811b14a2371452686eb05d2016420b8d75130227344d78d6300ee36c462e8883199613945ef809b008635845cb8ce5046a335c5bf88d5186601746e68b0b0a62017c004811b1b62001c52686eb149217c43a88c97088615c46568a5100ee220c665800b05d235d404d80431ac22e5c6728029052e23e44c8898100b2105c4e68335068a335c5bf88d5186601746e283ef09ca2f7c11a8def161614c46e684eb03da0544479405f988e1ab408f8a490052293402c8417000e002c08d8a5105d2264447c89cd1ac60cd41a2862f130236947298d550786017c03e8a910ecd047e11d8107092e2b2a04dcbc70ea2002464b84430ae20fbc52485f1195a046c52880771106332c2728a4f000e002c52682e917be00a402c8417132223e44e68d63066a0d143178981135e31746d88da5135a1744521879b0dd6371414b8def002a2c8c07d884d06d6018466b866b02ae065c4f18b7f0b2213ac0e5824f0c1a0f1c62381291aaa2f745fe809b0555046e52783670012143452481fb001626446f780290be21d4464b84430ae232b447c861507de001c52180771106332c2728297023e29346ba8bdf01421bac1748cd700b2105c2a583511ca62dfc1f380c119f21e6c5ed85f3066a103471f820f11aa358440d802f09ee20641868deb114a) (ReplayFast.packedGroup 6 0x1e3c0eb848b0359053600387551c122164047414988fe0bec20b80bb1522023a09cc8fb1bd9036606780d88257124c4c789911c060312094ca4b1ac21bac21387f4805307845238c5b0e1e00a2090c2870f11047e3d7878081b3036410e4111880a0444315879f0f05040e5228a5b166a123c0d440c59496291418f8535028619b40c4822680eb293c1fa853a80cb01941b38a4e80cb01d400480651486031452383e11492223452740c580ea00340328009000e290c11e8a45115629244468a4e80eb293c00480650862001c17883670bbe01d42288203148a115422e883d0fc501d6521879b00ea002403284310256177c1ae81fd0e36292203ac07506ce293a03ac00900ca10c40038a47047a291452184510a3e29243b58a4f001211fc00340658012001c032847f149d0196527836700ca01d40068a430252291c0cf80ef167e001c004844b0916000c47d89af054630ac5038a4d05e20fc407886bb0c4a33140628287110e190c20887330b6605541d087eb048a13d2032c07511f604a452389af0546290c6158a070c062934156811f00ca04845274065800e03bc05c800909160f5c4d782f1167e293c10483f106ce03c450a86250d7609f406283970c8633fc032832507920b040c8813d0205047e00480071486291414883cb13c211fc52740c3908e290c522879b023d01d603a8367149d01d65278129149a002400382f1148e0fc42868625018a030c321877700ea140450882c1059e292434b89af15f904a6004800705e2290c52783f106ce1434095812911f611fc52684170c4a016452980c50186190c0aa8409148a26743cd860513221dac5478a491b52079400082c10b66023409c858c828f178c36241398bc614d2094ca4f06ce001c1f8800905e2290c23f813914921dac522848b048e29343128129097904e600380090a1a0d9c280843b087a23ac526412b8012001c52180c10c46120a077c0ef149904a6061864281df293c00480ef025211fc003412981de00242a38a4f1486188c00480ef0f2e2fcc2d4800705d60d9c1f88625018a030c321887a8243002423f8006823f291452182ad14821bcc3f587e482070d9c47540ef949e29443918a430f2e281c003890b09ae2d3c109866281db35d42a440e5810e026459f8a46812f076c609821a810f021c0728a4d1496283404c8a47135e025c52488f50e2e1f542fb87af05790396528872310b219a204bca4b149a283404b8a4f0132291c4d78a4d010e292c20285c111f2368c5158aff13ee1bb44088ca707022e3c6d38782812f021c5268097149e0c041b7836d051e190c41980e5094603b204bc099148e29145268a4b012e2832076c30114960bac1b7836d051e35cc419854101cb0c04525848b007e0bac1b7840506da21cc29b85cd10d20e041bc83410686099c09e8638810f292c526808707f20ba45d34087810e02645248a4710461c5c6898a4b0f5e29143418299149d03262a383dc814f030431180ec810f292c0438a4d05d22f02043c099148e021c5258a4f014e26bc57f8bf91869029e04c8a47012e2912043ca4d149e021c18540978b82040a043ca4b149e293417580ef148a21cc160803f0b9a10140c08a51051e2eec04c8a47040e0c041a988691066032407285410eca0a4c14084f3034e021c04b825f014e2cec0da825081cb0b045288a45060220cc06482070c8621a41a18341051e00fc1758d73161e128c44d838507260392081c9e102e206c43138d1e81df026452380ef0b821c844f040ef8f2a17043c1862713c10396133828109e5037e61b81c7182630ca05ac0b5149d03260d58a50816b15346c940a1810e1f140778287144901de6e281c1184900a6673802880bf311c4f88a45113a01f46ec8ddb1562235445383290de1014e5c881e6806f294447d82a28057394c012cc8f1c7e185439d40138012001c5228179081200dc4a2400b82561e62004c009000e0ba452640098016004c6fe800b0026294401283c700122f1c3a88c970886001c5218def149e00ac66b83e10892341c3948c5d1b620dac4f189df00ee2f7425c86330cb626745268c790f561ec4375841700b2198c5ef8147042629146248167062a1ab41c48e5300521dec306824d1b8a0aaa015c01314a2002c52183e1148d004e0048025163a0f1c00588f90ea2325c22180071486004c527862300ee12e466b876b0bfe18cc63c8a451892291c62e86ad00521ea401581fd03f6080c6558c3f1766090c52686eb1aea30dc0ed823300a61e045f3897f15561ec44838c8d1ca6084402e80a11b8a017c298823e814307f4521862311f2214413681c90cc204140b3405391f2002c52186230bfe1dac003801f0046291c5228829028636840d7402b802601dc3a88009192e110c0128a4f19ae18cc25c8c79078e23e40058a430c4617fc62e876b18921ab401487a9148a050c523850d163a001c52686eb00b203246558c3f1766090c6ba8c3703b608cc0158e5312fe195c64680d1163e084404880cd00ba014c6e2805f0a6208fa029c00b141e23e4521885114aa26742ae84eb0566260448d8d0a8057291c286890703ba2f9c041865701a1004e0048025163a0f1c00586150ea2325c2218007148637bc52686eb149e335c1b3866319c2030403b88ab097218cc5228c4918f2014c0158e530142)))) (q (q (q (ReplayFast.packedGroup 6 0x24409181fd0e4625945468b64824702ec01f8123021e27cc0754123850e2d92048c037016a0f1405d80f50122293c5268283011600fc2458a51064e193c70286fa816b03d45288851012200dc52683011b0e07f405980b481eb00dc52787551499033647c80cc81230bec526406b8292352202dc0f514a100de00380ef008a294447d8a0710a200dc6fe86fb0b6a293c52481fd0a1e17b452684a705e2105c5d18a5300b20a5c1a28162806f29340228a51000e37f437d8a490e621ccc527803702f601c402d88490b59016e0778a4d000e0114527803700e237f4524817b0df607f45288a0710a223ec3a2850f07e2122c1788bbb0d7618bc622808310d22fa41c84037808a37f45248a4f01de1bec0fe8a51140e214447d87450a1e17b44f1800707e21ccc3988a430c46291c0358a4d09160bc401b81850c161fac5dd86bb142a1d74520862f012100de0228dfd1492293c07786fb03fa2944503885111f61d1428785ed000e0fc401b8a4d05e2290c2d9805b082e0a1c30c8a150a6a2cf4430405b808a294437d85b301de37f45248a470e66281c42888fb0e8a278c2878007149e0fc40cb873103fa290c3118a4d09160bc409180ef149a0c1c52188d31776001c178848b149e1aec0228dfd14921bec0fe88af04ca143c2f6839707da22cc3118a4714a2281c47d813d148606fc0e1857f01de293418388d31776001c178848b149e1aec1eb839703ea06dc3a180370c46291c20b8c97178e1d442218047097218846b087f10dd635d43fa8aa31b6222cc0358c5b11f6281c0098cad1106335c3c28ccb16fe1eb45ee825911aa21d427f8651186629045d98c570fda3234198809b0f6e016c2988a75189204bc022802a827b0ab42d2815682471e143d681230bda202c0f78bbb0d7628541968354824723140918520808b151c032403781de2934523800705e2290c145849f094601ac311816f0a8e0f6c1e283d3079a14fc238846d11f2294437d803702be059454889c300e6293c50381fd0e660ab42d9826507ae143c4f180f1008a188c0358168808b1e140b387ad02d60ef4003848b148601142c78639037204f20b5c86f054e1b540b5416f9486188c523806b01de2934251849f0516001c178806514a21bec01b88fb140e214452781fd0e621ccc039874509120fc428789e30bda105c0af82ad02ca16cc0b4806514a21bec2d98a470e66214450388fb0e8a278c0cb87311486188c03587850f5a059c0b788c9024629720b7ca5110a2281c47d874513c6065c52388c5024614820b5c87512a504f609e839082d30a1c3c981bb142a234c3038861118a016c47688df0b9e1fb45204167916607bc153416581de293424f828b006e293c37d81fd14a2214450388fb0e8a143c2f689e3000e0fc424487330e62290c3118a4700d6128c24582f1030a182c3f586bb142a0a143ae8a4101230a1c62287750b02024434e415f81de293424f828b006e293c37d81fd14a2214450388fb0e8a143c2f6800707e2122452186230946291c24582f102be294437d87330e62290c311858b0b59057e35d8a15050a0a1c62280910452085445981570fd61d7427a41578e661cc42d9858910dd055652889010195054e5ee890d00dd018e031806701e505365278537076905262538a4c826b279409a8a9a8273293c288822302d20e7a090c1350a75047e4288a5081eb214413240d99ac6154a06ac39f11a22afc4e840cd93222ce2065ca51141602ba04cc09914a102ce528811d04c902665058aa88027004c52387af0e52026432d8a428133004c52387af0e52282c41f8099011e216430e8e0881331ca40098a470132245c48c8a59023d02660098a4714161ca43d7883f0edd004e3948a0b0292008c00980090116161404c828b12160484057874b10ba25e42f9892908b1026639481490046004c065809903b2003407a409980b2052401180130196035450587290b0a002404580d90132072c14f80cd016504864858023001a0764068826d12f103d63138629085e282c07a40b38e52282c3c0883f01e90266059809881eb02bc45e86e081ab1ca43d780cd023e03540a28c05194e37fa06ac7290012008c3d781210116282c08f87d5153223d42178ded043a289c13a87610d221b746538978819b245c48c8a590f01032e01180130012022c0a487291416291414181430132032c3d787810faa23d4700842f149637b438580d5168e1b7458b87608197282c39481490046004c004808b148a0a0c0a1809900b204b414f899d0f022cec3138629149610bc4c7859a8133008c06681390439008e04c80ee8027129c0a480590e52008c00f8a0b0026016404580cb0a1a00340a640cb9bfa0522009ca43000e356c09c86fb0a8e032c52280130916080c07a89f28197188c5868a23019505363948a23029a1ebc3c0414d83b2243a0a4c417029203040a682fb013a151c0a98a0b0e52053420b814901820bec04e8547061621640474153800e2a440c3414d801205240608729141624046bd8e090cc60bfc5e98a4a8293105c3948a0b0292002405d814d141a16c442c808e829b0524525814d05fe2f4a0a6c14900120fd405d84170e52282c704808110b2023a0a4c72914160bec0a6847f082e0bec25380590e52282c0a48a430e5221140c38a91195218146c780cb148a) (ReplayFast.packedGroup 6 0x303c192818d150e293401e8bb6813300241418a4f0116292c20280990a1e0352034ca4f0a9a021c141808b1496101401f850d00220b6403c8069164e21dc1cb818d01e6019c6458a6a80ff0024527854d080a03d4008807900fd01160bb81750012021c5278a4b1c02005c286853705b22c9c0c6818f149600240438a4f01160a0c7008017080a143401f806d149a0ba40624041808a010203cca4f011614341b383f501690116527801707ea022c28683670169010600b8041149a011447c80791496291c02c82970c5e07ec05d8417021a152c085839702a2029c5238da9182e0dc406440a7814e291c0a8829703f632cc09681150296044a053ca45132217cc0f181cb0226033c3084079949a005c4bf819f149d01165268017008226bc47c8b3f149628ac52781fb0a1a011465980788037293c0fb866b137200662708658802f005c5218ae9149a047c0208d871382029c13b80cb03fa2c642878a490032007c141856f148e161c5ec811d149e15341fa80ad016e0284534805114960f3c1ec8943066900660208ae9023e032c524801704ee143c4e080a71632361c0fe8a43149a29144338a4f0116033408d8be10516291c526859d1746105c05d8463027618bc01c866f0441005e5278ae9149a047c0208d871382029c13b81fd1632005c4e080a71632361c0fe8dfd149201045748a4d0032039c1f88105003600645268dfd1492039c29a89c1014e2c645748867019a046c5238051082e1752082c2e9148a007c0048bd9050604ac4bd4017802e007c08283f5001104162878dfd1492047c00f80090ade2f640598a47015a161c2a64017823e27040538b19002e2ba40cb827702d229143cd899117c21f0c4d68a5d020a0b6c5c441058eb21634495850681cf167400340c79ac2323410b8dcd0d022c2c5dc830502b222a205bc03f149e0a6443280e709020f5406340839aaa0e0c729407b840601ec05b80830a1a02d410040218116008452840a181420e6a00bc38707120412008c011002e053203fca6700fd031604380c480d301a4527408981122932002c0ef000906962a3883714a1068667b8560808b1c0c0224013802629420cfc755008901d603a8044824703bc44a40af832202ba053c0a71385009e091802681bf037c5264045808a0022072ca6b01ca0c8a0cec4b90c660d3a032c19d07a202ec0324029988e00a20cec15506ea111a02bc05705e9066e62e8a470046325c25b4087810e03ba0cac0ef192e1d4422140e981d229420c9c01314a106465058a5083132f4c528404b809629420c3cdff14a1010e0218a50830b16ac528401d803a29420c0c3cb14a105e61488a5082e30f84528416f925a29420b5c30314a105a63a78a50801b00343a6411d823a29420b3c99d14a105967028a5082c31874528415f953229420abca9114a105265a18a50827b1fbc528413b9446294209aca3b14a104be4f38a508247244c528412195f62942088c9bd14a1043e3998a50821323ec52840f592022942075c00d09f1029e48a8a5081031cc4528400d814e002400683f5149d00360068a4d01d6105c30e808080ff0e446b2807e81d7029c05d8008801b003452740e5858a24ba06ac2bb007e02f2006c0a701d6029c00480410a1a022c00681cd050629341b380e5016a0aec01f8e0101aa02f2075ca4b10122f4a074c08b00260084524400d949a010405380090a1a0d9c04580e5016a0e7c5228dff1012204c408826d149616cc088800d01a23432006c0a7148a37fc40988110b6600340ec40e5814e0fd400440d99496022c286828301a2073405a82bb197600fc1cb8877027603ca06ac041014e0024045850d002629240fd865301a2291414381d91bfe182466a40bd94ce107205ac121073d029e0228a4f0eaa2932050c0d101a902465038a4311f629143cd8b891a221b8c36786d91296163441640859572043c12b837708560282020c0e501dd00e606c810a8067293401c8a4900661ca45288755149d00e652680390eaa293a01cc04114a200e402d4041948e0a5c019862914a216cc00080c1149e03c40bf81e8807300cc31485b3149e021404587310072143c01980e5003e291404583f511861cc4314828d104a0b9c3be862303fa03043178221085601041cb855307ae068407540858b3a2932020c033137a0a3431485b30e621df446088c31176007c1f6804105be249c11580bc808320943f58774807300cc4de850f149e0fd414688251182230c45d8039084a1fac449403987320b143f58774806f16cc5284033806600dc5038a50806f293c3aa8a4c8067293446086270c5200cc3aa8a4e80672c1c52840218506050c7028841168d007e07a801f1bfa292200fc0f514a2214401981f1006e010401c8a6f006602d41e683d3078a03d405d850f003e27a4528401f8122007c010810f010a2cc405381610211024607a80910c4e18a43694091806e1e0c2878a61026a2b845134041806602d41e983c501ea00dc05d8a6105062d945288851177a03a44b58b8313e607c42878a27028604d41cb40338122292c05a83cd07a60f1407a8a51006e02ec0fe87230e621ccc141850b00660104530803680832ef47028397026a016a019c2830c0e043c4b2808516ca0504053804100660e440008bf710dd024605a83c501ea294401b80bb007e)) (q (ReplayFast.packedGroup 6 0x12e0168108808b00b4040403f805a0cba01ecbdd005a03bc64b8009007a293c0228aad0e0201340168a43008a130c5f78bed022e211c01e8009000e0bc40778c97021215840248883066601ac520804b007e2922026ca45188e16bc38788830e0e32b46738c5b149a2e8c0c983968097001c123800902f614ca024c02d148632b42bd8ca8808b00b401e80ef192e2f1c521852d00de31244418cad0f36057a01fc697135e00fa020cb2300ca027201fc02d1486130c5f78bed022e211c08485610012001c53d895711e21fa4581403d81de325c5e38c5d03aa09bc4418cad195600b45238297001215ec0038a4309862fbc5f68117108e0bc403581090ac2023c19c803d005a042419c857b14861a543ab85230f0100f64a784a102ba00f40168009000e0bc407b80fd02ad00f60968a450c2e351201dcc8d05c9008629786bd004100d66e2807d08ae2272017ca3d0c5d00b60018a4d033e293a014c0291489008e29182048043371411a8346803b007c6f7401b9b6237141184011988e1ab2006ca49195a1e42001c011001a29140c38003149a00245278011001a291417f880907ea06145d44003949e292c00484050022000c223800d148a061c17f802f174e2932001c0090176000a009cdb1020e32343d0841f078e01da001c0110006143c13b4003803a29345258013148e008c00880f5015e00345248a4f0012022c2028a45030e0bfc4c889cd0036000c0098a47149600440068009149e00bc07a80af1492007400d8a4d148a061c17f8991139a0a1c3c2829f004200345228011003a0a1c3c2829f0026291c01180091496293c202802f01ea02bc524801b149a1bac6d88d611aea335c0cd857118f22e5c6728cad192e31742f88dc500be04a41188def161614c40c382ff1322273401a80dd166e31dc0418e3f04d1008652680230042105c51886d0800703443b8800305860e64098863e8007292c0578a49149a008c04580d10ee2087c0a28223148a27342028b31041a000c4d9803b00a200b4302842d01ca0b1419b818b022205bc3f682d6807329341a28d3c803700345228a4f001210140458da100350076008801d0cd100be5228187002e22f400e8561009900b652680631a79008652682e9082e01640444013801a29144c8804e802300440068a451322013a008ca4d001a00240088a45149e0fd41b38991174e0bfc18c401180420034522876b005a202452580111186195a008ca470046293c004840500260044286808b06b631441b380a0805b00345228991063100865238a49001a293c5228a4d06ce23e4433800917b626442f98e091186202445c88bf1496293c1b38075058a0024045850d07ea0e7c0fd88f9149a003452289911a4a01040018051068a180419a8d2111260f340d0401381760022006c013001a002452783670c6200340098a4f0042291c004802304f20d9c03a83f500f600243ec8a4d0516161c4638d19166d0086006898f009d004e0048a4f001a004c31881888027004c0068081021e2e440c44013949e003400980211492111c526804b045e03d44c78009005e03a442087490be62d1c20b81410da200b401c402f845e03d400488410e922d1c20b88e702821b42010c44702a9004e223800d0012293c4c780f502aa00bc5248365017e21dc32c811d0592201c4bd400d949a00245278a4b007e0a0c0068012803325a42888df68027022c525840505d202ec06e841c801b003400480870506293c0458143149a004c52480f5168e0594287859e801b0024043828314960084523800d014e29342c38008801b293c1b38087001a002452582d9040600845238a4f04f2004428680190506022c202803f073e02d443b89a501e601245cd400d810e293c2868009164e05140108a4704f2292c00880190506022c202803f007a14ec1cf80b5027201b416283970006210c02280eb001a244421f89330882257c1dc8601149a126409383b6808b0024527808701160a0c525801104f200fc202850d007a02d403683970042291c09c8b2719b6006405c88770a8603cc09380e30206068c06c403d86ce293a010c087149e143400482830116008406880870012293c1418279149600440458405007e01e405e4021949630ac61a4019949600641748a4c803300240438a4f004209e452580110a1a006452382830116101401f836710ee0e7c14c80f3185603445938a87031a29aa010c019148e00245278a4b007e0114060829902e204bc52486f9007a0082022ca4f0032291c0048a4b007e052452480f50df200f4010c0870506022c5258405007e02ec5de85690c9e18bc0a1802102ca08740908dec807b0024525840501ba293200cca4b02ee021c0048283149e022c00c8143014e03d40b28a4d00262924056859e803300240ba8177149e15341418a4b080a00fc03f801905862c6c09b859506360bfc5eb401994960024141817502ee011403f8069149e153404c8a490032143c28885130b3e07f401e854d0506022c5258405007e0e4443b80f3012a0e5c0938067024a02dc0b08a4c816f0f7c69d8a6b02da071200cc175149605dc0438a4f0a9a0a0c0458405007e0aec5a3801910ee063465980f300ce1be453540ad8a1e2d1a053ca4f0116143416c80d0807b05d45258177010e0024527854d05061014160816b1636) (ReplayFast.packedGroup 6 0x53c0a284e7096900660078001000e105c05d8a471b52027c02c810b149e035c18583650c91005e5a2800e802b001c0cc80f88027001c6f7401180962682007c001000e293c0018a49009e02d4047805f06162932004ca450e1e325c66b80110f41001e00080b90066000a002c001052e09542b5806319b10006521800700120bc40078a47149e0fc40008005003e020c31183db079a291452480650f3629345d181e914a6016400b846706260b0457b8146800b0024077800f148e325c0ca8c5d04de000466b8633097231e400a8c47018a1ea46d88a450086358412c801b00262f7452485f1000a006402e8def161614c423e8a4d191a0ae40ac802a802b0024000847d000e03bc0078a47149e0fc4178804b017a290c00a8a49009e2dbc036807d149a11ac0f484170182223c32b80a4803336c46ba80de802b003c5238007048e0024000847d08f211cc2a2853f149e0fc40788297057e024c35183910a9a0b041778b1b02620e5c50d83a9166a1cb452640138096029c02784ab1a8500060008a450012007c00a8a4c8003290c3cd8a4d000e00240078a47149e0fc4178804b017a290c20b84a700b2004c5248297002a007c03a805b0a1e005c0008365058200dc046858d0072178c65f4017801e291c14b8009149e03c46d4873702fe07a200ac00f0012004c5248da9149e001c17880148027105c0048a4f000e0bc40418040801f290c007804f0f5e196a007c007149e00240098a4d00e2105c24f88f11aee005c1f882f1009602f452480f10c5e00640048007002623c46bb80ef149218bc14d8a4f07e2290c00b82f1149a105c0548071093e003c0bd815b03ee291412580250f36111428c8331067600741a083e90cc614fc1dd805b092a1644287802280332a7c32e807503fa009200bca4f00260024003804b017a290c02f836906ca01e42878a4d1aee23c424f8417003229143cd808f010207f4524862f004a19740138623002d009e004800705e2293400988f11aee03bc524862f0536105c24f800f02b6019c222845d0a320cc419d801d013a14fc4b4829300461642012c45d1b81008e09f817301c2089200ec10101fe0dca00cc0130012290c013854d02f602545244013800e293420b8a4f002600745278a4d002603ec00b8e3f1aea008c0778c970032011c66b804f001a30dc0038a4d0dd606540ce84b918f233e40638db101be152402e84d9008a013472986151bde3714029802c803b021c591805f015d004e02580bd003a0114009401d80f6060c009cd750046335c0148c49018a30dc0038a4d0dd606540778c970032011c0ce84b918f233e40638db101be152402e8009002600745858531009602f40568e53004a014c01d4029949a004c004801d009602f40568cd701de325c0ca8019008e12e463c819d1b62008c00386eb1aea394c521879b013201dc0068c3701be33e42a480c700ba2c2c29880530012007464682e50049009e00480bf000d004e52280991b6235d40118bdd003203bc64b8cd70052037c6238a430f3601dc656870f18b6012c05e80ad0896030c2c18bc7038606fc2bf81b3032a011c25c8c790a9230dc0038a4d0dd6026c0ce8cf9018e0174298803d004e00447298017008600946f78012804f290c291877f004d00f67298a43171237bc1728024803336c466b8023149a105c00386eb1aea394c00482f117ba00f40778c97009602f40ca8bc7148601ac1308ba3094e016401c85d514822a8c4ae896116fe2c0c61b80df00de12e40ce8c7919f21524063805d00e601a400485450a7e01642538a4f01de001c52181a50cb601f452481fd022a058c08c801880d302442258def01562c2c6e285311b9a01a2039ca4f082e002400382f101de290c07d8049148a122c00f8247097a0274591854d012a19140588141176e2922034cacb004901263cd8784804701a44ae8a4312be15fc52684170012001c1788bdd01de325c02580bd178e335c01180ef192e2f745e3806912ba290c4af857f19ae1c3c37f8a450b06233c5d984ff012a32b2011c02318b609845d184a700722a8c5d9804900b200242538a4f17ba03bc64b8bc714861e6c3c280c101f6069403e8a49195a21ac3618163188d012662480490d85008e66b8bdd01de325c0258bc70d62008c05387a080d32934004800705e22f740778c97009602f45e38a410fda1fa43f5806b18b6335c0348023078e1bfc1eb85830a6a2ecc53b84ff110212a2034c7e90fda2934004800705e2012c0398a428047335c5ee80ef192e2f1c52186b117fa1e846248069009e1ebc0114073960615fc19f807314ed031e0ed801a818b00f45bf8be30245005600a884c817f05f45f4402d805a031a05ec02d0ac1005e0168016817300b400b4091805a024452840b7805a064a02dc02d00b500ae016802a816700b405940b5805a0642012c02d004902be0168668811f00b404740ad805a07e2021c02d0085029e0168338814300b40c04099805a05e204ac02d02e102260168264810f00b437d4083805a37f2040c02d019501fe0168b14804f00b4013407d805a059a03dc02d0b3d01e601685b480ef00b40af4075805a1dba036c02d169d01a6016813c80cf00b45018a5080cb00b409d4063805a04d202fc02d088d01460168dfa806f00b401b404f805a15ea026c02d021d))) (q (q (ReplayFast.packedGroup 4 0x16414b8a57094e05fc368847501a608b411c8010802f001c000800f0616017c1b280f1148a0c0413d86590165005600083f505f6010c23486ba8017003c0008dc500122f24486859d17ba00d444e80a3038202dc65640098006001c009800f0002005c66b8bdd052e0ccc62d800b0176105c17d8015192e12e463c8633148e0a7c2ce8019003e293c18583650da2017c32c8dc5078201fc0068023148a112c004879b0142012405582430c3e148c0288021001e29142cc899f089e082c21a8061017a1fac4918a40804318dc5258d610dd600843208097006a2c2c6d88531038e3734565800f005610d44c889da804702cc0004019800e000405d841705f611f404e8a4e802f001c0008a4f00060fd417d8ba908fa001c00780010176105c00182fb149e0c2c02f8365003e1b4432c80b3001e001c0008a45000600643cd80bb082e0bec52780150616017c1fa89390b3a012c03080bd0a1e023c0fe8023000e0004007850f017602f4025808b05f60fd45d4853f0266105c0a289230856005c1a480db01a6274c368822d086a1d8c520846d0fda29da011c44f149600c43688063072e1aec06e848d09cd007e0078001082e02ec02a810b01ae132200ec007001e000417d830b06d20d941fa84170176167452580310da2196458984351322) (ReplayFast.packedGroup 3 0x158c3b68c97097231e431980bb149e02f420b82fb013a0c2c02f83651b6201fc044808f001a143c3d480ed0036002c62d8001001e000c253829700b207f417d84170176010c52588e500ae0012005c0070026003c000800319ae00245e4815317ba158c3b68c97097231e405d830b00be01fc006870f01e20d94044850f017a023c0fe8dbf188e03b4656808b082e0bec04e85f1121a028c0058b0b0a6238fc00a802f04460a1c0038001001e004c64b800319ae02ec185805f00fe1c3c00480f106ca022428780bd011e07f46df8c47174a1e8430a8dc5082e0bec04e8991008611f4042801d1ca600b2008ca471b52)) (q (ReplayFast.packedGroup 1 0x40018a4f0616017c002803f015d0016003800f0002000c05d8a4f017a0c2c02f836501e20bec20b80170022001c000800319ae00245e4815317ba) (ReplayFast.packedGroup 0 0xa4d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a000904000080004004000000000000010084000000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a000904000080004004000000000000010084000000420000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a000904000080004004000000000000010084000000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 86, 91, 100, 158, 170, 187, 206, 212, 215, 229, 231, 235, 250] 0x40008a000904000080004004000000000000010084000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j9.mp hpred)
