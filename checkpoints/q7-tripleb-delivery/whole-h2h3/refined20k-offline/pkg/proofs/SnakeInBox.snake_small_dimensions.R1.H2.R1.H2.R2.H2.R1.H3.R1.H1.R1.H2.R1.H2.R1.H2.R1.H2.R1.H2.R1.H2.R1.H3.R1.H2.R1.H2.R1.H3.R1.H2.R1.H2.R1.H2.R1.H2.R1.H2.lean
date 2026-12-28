import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x136e3278a42898f10c4262c51f09ed130e47688ef14b913062908a151491129644c84a4897f0fe41ef84bd86e20dcc16444b1855221d4252c89d05b512863298a42893b292428f84978132091a23fc6f115be1baa23ec10f02220b6223cc83d10820b4a238ca4904a22a4c12642a990e20aa443a436586d20d94164446d86de0db4164446b867e0d1416c44699dca3bd21cfc39f1a45119e1cf8d2088cb0e7c68f4463873e347222bc39f1a350d3e1a78c38889f0d3c61b4447869e30d2220c34f186510fe1a78c3086c30d84615442d86c230a2215c361184d10a61b08c24884f0d84611436b86d63032212c36b1815108e1b58c0888170dac603440786d630121e9c00b17f90f3e1c78bac87970e3c5d543c9871e2ea21dcc38f174d0ede1bb8b8a87070e0c5bd43b587062de21c2c38516d90e4e1c28b6a86c72d741c98363169d0ece1c98b4a876329042d642d1947e0b420a3ca3b028d027651f809c875f0fc41ef43ab8d1a1bba1d4c7dd12ba24ca1d1c7dd12ba200a1d0cd350fda34da1cfcd17000234621cec82f106629721cdc91712320b4a1c5ca4b063a00bc192437b948a1b0c56686c086f32e0c5c285f486d730041708c0286c3307c610869886a7303c5478c10869f30b41778c2e86972fbc5f68bc715162f22005c00b17ba2faa005c39b06a60e3c5d7838d17420e2c5c8838317020dec1a7836106d60de41a5800b1de63bc4588400b80162c7a1a5c34b16590de61bc8b3686d70dac5a2436186c22d521a7c34f16c90dee1bd8b7286a70e3c1c6837707060e145e18bc517622ecc5d68b9d173e2e4c5c68b7b16da0e741b18353169a2d3c5a48b3d031a2cea1cecb5d01fe2d5a1cdc38f071a0ddc5ec8bdb178e2f241cc8bbf175a2e7c5c58b8314fa2e121cccbc9178e2ec45438bb287270e4c59c82dd16750e4e1a98b3c871f2e8c1718ba4871b0ddc1c58b8e86ef0e341c7837706c60d4c5af8b6116b22d345a78b49167a061c59d438f870a2dba1c6c38316f90e2e1c5838506f62dc21c5c38316fd0e165b3800316d10e0e5ba82df16ed0dee1a7837716c50d3e1b0834f16a50d861b5836116850dae1bc836b16690de61bc837b1de23bbc587437b80162c721bcc34b16550dde1a7836316a10d3e1b0834f16810d861b5836116650dae1b583771dde3bb4586437780162c6a1b5c34b16510d8e1a78353167d0d3e1b0834f16610d861b083631dda3bac585436380162c621b0c34b164d0d4e1a78b2f06a60d847748ee7160d0d860058b1486a70d2c591434f869e0d4c7758ee916110d4e0058b16869f2c941a5ca3f1641002e51d8b1280130024565800a86930024564800a864f0024563800a86270024562800a861b002455f800a800f0024554800a800b0014536800685df0014535800685c70014534800680070014533800680030004532800285c30004531800285bf0004530800285bb000452f800285b7290451e8a5885b328fc51d8a5685a728f45208a54859328ec51f8a52858b002c51c8008857f002c51b8008857b002c51980088573002c5168008856f289400542b59432002a159c801000d0abe3ff8006855b1ff400342ab8ff6001a154c7f9000d0a9e3fa8006854b1fcc00342a38fe2001a14fc7ef000d0a663e6800285231f2c00142658f92000a124c7c70005090e3598006847f1ac4003423d8d5e001a11dc6ad000d08e63548006846f1a9c00342358d46001a118c6a1000d08ae3358002842f19a400142158cce000a109c617000d084630a8006841f184c003420d8c22001a104c60f000d07b6306800683d7182c00341e98c12001a0f3c607000d0796302800683c7177c00141d38bba000a0e8c5db0005073e2e98002839b174400141cb8b96001a0e4c5c9000d07062e38006836b171400341a38b86001a0d0c5c1000d067e2df8006833b16f4003419b8b76001a0ccc5b9000d065e2c28002832b160c00141938b02000a0c7c57f000506362be8002830f15ec0014171800e15e4002416f800e15dc002416d800e15d4002416b800e15cc0024169800e15c40024167800e15bc0024165800615b40004163800615ac0004161800615a4000415f8006159c00041398006159400041378006158c00041358012158400541338012157c005413180121574005412f8ab20022096c555001104ae2a980088253153c00441278a9a0022092c5370011040629a800881fb14cc00440fb8a5e002207cc52b001103de262800881b7130c00440d789820022066c4bd0011032621680088167109c00440b1884a0022057c423001102b616f800481570b7400240a985b60012053c2d900090296159800081470abc004409f855a0022048c2a90011023e1538008810f0a94004407782de001203ac16b000901ce0b4800480df059c002406d82ca0012035c163000901a60b0800480cf04bc000406581660012031c0af00090186056800480bf02a4002405d814e0012026c0a5000901260518004808f01b4002402f80d20012016c065000900ae0318004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x292a35ec6bd14891afe40f8a4a8d770d2451146b79046292a19dc33b14990cc61988a4c8d67276452846b1801228aa357c9d114a11ab64ed8a508bc3275c528459f93a6294227cc4f914a1108e16f85e0879300242ad4043933e143c497404180860104525859f14890e1621183c917ee2fbc5f686ad07922fdc1a58bf917ba2f845e68385176218945d946ad822e290a1e4cbdd0791160e3cd8582834f069c52246ab85f20c04164460194a2282439486008d53031406182c88d4f290c3cb85f309b51a961ff88cb07c11a8e63786fb18e10eae37983aa8d43011c16c469f935e1a764c08af312f1190e3218b5a87930f245f246398c723ae234dc6391d6d0de61bc8b868c4318845cb468f8fc2238c43846899042292a341c3f907fe292c3f088788cf73a4c4d88e948ceb36241a38d8a8c330b7c1b486188ce333043b48cc28cdf376444f8dda815b292c18e80ad063d19ae38181f505b619a600282d88ccf33f43da8cfa8cb7333c6688cc1198632d45538cac8caf1d64524465587ba2a141f343218642292a329ca4301d22a0c07344a989522932328ca4b064a29c4190464f82b629243d7464787c62ac41ee4587949a0ba420b85fe8abb226c44b8a5c898b20fc42183eb898a29421e9ca4301e229c407643cb9492094c12743b787d6103c1f34399894e05e4240438f901a0e362c8881e86ef1574528436b8d2e1b9a1b0c1450b410d4e52581a10392207219bc33714990d3e16e8586828b05143418a4481eb212442282d2818f36241ab8d8a80170d4c323834f06c20e0c60e836b07960edc0058377071a0e3c5fe8bff073203d45d98bb117de2fb45c18b85018e18c452140f597162e7c1e98bb117da03d45c943d3975a2e6c5d58bc117aa2f745f343b7876e2eec1e9834b17a10f2e1e9834b07962f545f4800b17fd191e61d8c4486a7316462b8647188e0d4c624464787063064216844f084b30ec6214383884a191c1e48be907060f2c5eb464797f60f245ee8be487930e0c5e98bd107320e161b18bb687070d8c1db8bbc86c70f24323864f07060e1432183628c9f0de45c446478c422e62321cb5700b62d62320cd09000e342a31fcd43000a351231eca4d1aa20bfc6a9441b9c26106c70a463b8c763a2c4d08e888c77292c31d8e8913463a2a31dca451d12124c74546399d6a143c75946379daa0d2476b43cf9dba002476f43cb876e2f041e78621071a2e721dbc3cb0c6e0de41db46378c422e6a1bccb8306f2290c0468b84848f091c524462b94921a5c3d7876084f7330413d8cc28c432e4c04d8b948c3b2fb45f786610cb60b6a30cc08300f1185e2c6864a8c2b292c40588d30b1e207a309c7df10f118462c986c48c1f1a34376460d932225fa305c98f12fd182627982d28c0b1bac30281cb05b5181e4998aef1269181637382350dd5180e52481550b6d180652889d115ee2762128c251149113f627e8a508bff293423582d9009e14aa2fcca51140e242c4e845f79206241416945e78d7e29122f2c3f91495178e02a83308a1f27ac2878a5083f307dc0fc82c88bbf279c47d89da8bbb1e7c1438a448bb7120c2438a5a8bb3296c14982530499175e1fc83fb0bab194452145d394fe08922e8ca4502f2173e522814303ae06b22e5c2550286089a2e4c0ed01e61e6c01f8a448b8f056c12345c583f201e22e1c25503ee04fc11345c1887a10ec16445bf890a122452d45bd949a0cdc53b833a824b20b441b82da82030014092810105c916ee43a8aef10ed16e6235831e8b6f0954127406d848e093403685b584ae0b622d8c65d0cbe29722d7c95f12b625644ae82db0cae196452e45ad9cce258473445ab915222ac16d45a988d60ce22d3c2db0bca129443b45a3931e201c4bd45a1844229ec112405b80b62932135ccc104d6330a2c2c5e90c9514b642e852c8b071cc43c14581900a0b4a2afc55f12a915de34982d2805b1e6c3c1402992c6259c52e4025805a009401380290aee042a2bfc90f121a0b4a19ac335149915f663a8c8a8af7330412d8cc28af31f6c16d4577882e29322bac1cf042a0b4a2b9c89315aa22422b8c6770cd915be52286d10d7d153e74e83131d3d00a60148027004a00b42a7809c8adb0b6c3ed8878813b2a04083402f87c22ae41ee40298136153c017801d003200a40128011001a02722b5cdad1b81158e710830d1c4512e675f8562813b12e404e4569957613fa299c763149112e629980a105ab12e416a4567949a129c19a456590a221641ee45498a923b222b1c5491d8d15864ad895914b9157e50189fd14b915762808aa109ed0aae52582ab055e207214fca4b053e0a8c40e4559948a1afc11c86bc8a6f14dc52445578cfa0b6a2aac71f0cd9154e28684fc8a9f105c5264535941e14d22a6c6bf0a971bd437c8a5c8a933b0c1938ec48a7f2af41f245398e661cc41694537941214d634b875883a7074c1694533867214ac168c7ed05a114c635e8a4484c333041308cc28a5f1f844f3892e8a5b216c169452b949a0ce4556833486730ce45264529864e14e2293c4171499026e04d85ff14911466522879b0a31149627d8a508a47290c46986230c95148652485ff013914665228599132e1af2176c2ed05ce0b22288ca4902a20942279c6930dcd13b64488af1111d139e503883f11111376489891505a5) (ReplayFast.packedGroup 6 0x200e0d28a95034d20060eb81db05b11ffe52282830282069a3fec03503021b42181c303060a0b223fdc90712120b4a100c2010282087a3fcc8d11196233c5258a43091600fc18f429984ca0a644a547f78f2a1e223fac6290f011dde41683471495184673586108ebb390c72e475b9c86395a231ce351c12118a3accddf1be51d5e22b8dce8eab36d46e7474d9b6a37223a5cd8f1b490e861d08d788e8f35946bc463d9aca35fa1dac3b50c791906320863c8e7f331c66d473b998e33822ecc5d919611cd664d8cb08e5f326c65b443f887e322a176c2ed18cd1a0e6268c668cd70bb46304667989a3182326c5630eba39622b1c5630c9a1d6c71b45638ac63912326c64308c61d6470546438c7e1d5c6fa463f8c761d546f0463b88ae1d346e5445788ae1d2c6db445788521d1c6d344298852199c6c84429874218fc6bd43a187420ed421484571a590e861d08d66876b18ec1da873f19e518ee31c873b19b918e631b8735199118de2ec872f196517662ec86831939176621f864d191916ce550850b1492141c2ec443f880e190c63b440785da10fc63142ed884e101c6274031801e003416e805505da00c22b8c6ff03e219aa2aac8ff05c21a4c33c855488430b8448487310ae10a8651085b2830b0a840c242d788420b5a1b1c3630eed0e4e1b18be1072618ec5fa442786c6109c31b8be28a9f153c31c47638ec618e23b9c54f0ee51fce3b187728fe3399473c47ef9cc639e23f3ce651ced1f8e7318e768fa738f472847d19c7a393a3e7cdff08cd1f366eb8dec8f9737546f647c99bae37aa3e3cdd51bd51f166d68dc28f8736146cd47c19b0e366a3dfcd871b391ef62238d70873f339c1cf47bb99d20e7a3dcccbf19a51ede65e8cd28f6332fc66a47a59926329a3cfcc951951002e0058c828ef7002c640477797c2109a1b1c77706c62ee23bbcbb5179d0f3e76683ce889f3b2c1e7442d9d9a3b42212cecb1da10e0e1c18c6a87670e0c634400b8706002c6364385876631421c1c777084a113c21683850706306a3bbc3b318a91dd61d98c52879f3b3c1e745499d82152231cceb10c711dce75786388d373ab434d47659d561a6a2a7ce870a9d1d8e742854e8c433a0c31047619d021882308ce7f0c211d7e73e86108ebb39042b1c75b1c65119e708846688cb383c232441b9c1a158c20d8e1a8ac7158c714475b8eb21d6c703841b1c2d1d6e2b18e248eb337c43abcddd0eab371c3a6cdb30e97368c3a3cd8d0ccf35dc31fc3a11ac5111e6998446888334c4220442b9a5e10aa31ecd2b08510e8622b863d0c7e34a41d08d388c7f18fc6a3463d8c7a35521cfccf9073d102e67b840a877333d41dc464199e20ed222bc73f08ae1904677866719fd19063208d0c8e7f336439dccc50e6b32bc397cc990d073224326cc730c87317c21fc4071895109e5f98392880f18ec321843f084e304c5f884068c8730ec61e463b97be18de5da8bca86f32d241bc4469968e0de21e7c469079e18dc76d43cf879e3b8a234c4690c7618dc76c463b879e3b822a7c54f1d3618ec748454f8a9e3a92310c6211d3218ec74746218a9e3a8a308c6111d2e18ec74646118a9e3a82233c4670836387a233c5631c591196232841b1c3911962b18e2a88c7118c20d8e1888c7158c7134447888e118c1d08d4088c718fc6a744478c7a3572220c441088e0e8469f44478c7e3532220c63d1ab510ae2158441074234f2220c63f1a9510ae31e8d58885310a421583a11a7510ae31f8d48885318f46ab439f873e10a43338d068853190468a440b88ce102c3338d048817190468943b988ca0ee43338d028773190468843b588c60ed43338d00876b190468743b38766111c1c28c1708550ece61d8c4087270e4c2208429081630521c9cc3b187d0de61dc862106f20ed41c983b30c85166e2cd80411485107e70283fb1c05062e20f8a4c83130624525818b00ee16e2293c809101e149c1ee406d80da29222e2c2df0132171209dc2e102fe055c09d460f87ea1a0a2efc3f513ce1a0a2e9c6f30c1d0d261a48a2280f30b7c03f80788b6f291437b86108b630b7c05b809900f1154612a81430ba6172a146c349051a15422d7c2e10ae116162ef8a508ab729240a885b68a8b25644ad85b10b5d13fe521861b0b090e8e00283a2898f131c52840098946002420a85450ab506ae521864d15a612820d4ca4503522a340d544fb94a213fc55e84fa813b027408540b585c602d2396c4ff14a113de27b8a508a03140452847158ec22922389c75d14911c3e3af8a488e1b1d6c524470b800e1f0a362c6c514891c1e00087ce86270c4c4dd4705864e2872372c00510051b8e1a4855081db03b4521464b8c96290a324c64914851b863268a428577000415d45cd8006173236fc30d11ed1b764138a4a8db7209452546d785c204ea217c30d085d1ad617786b48dab0b7c03c40e781ce290a078c0f1148503a60748a4281d703ac52140ef81de290a18ec31d14951b4616e803086370c6c52542e5800a0b920b9c2ef02e5132618984c8835f06bc52246cf83522912038c00300e106960d28a448d9b06ac52241ad835a2912336c2e10cd9092e1258a48849b093452442b1800e0ac2127c24f14910cce1998a4c864b0c9452543238646292a18fc31f14951b063608a448d871b0c52246cb903a))) (q (ReplayFast.packedGroup 6 0x17bc16d4a838c52189c1694a8182062a0c0824a7f8136223253ec145125929ee37d847e94e31ca450589dc94df01642b349ff831627fa536c95515be253a535c04f013929a623583208beb1e5c2f9864a811b02342fa4a59948a122c52c4a67866a0ce425487ed1295299639189ed13b9298e4988ad9126d29863948a0913b9297e235832494b300fc0d345b994960bac2dc4a57809e042a058c0b114b529563ec89e710f1294e3f58706949f27a44ee4823920e208a523c7630f121ca4125ca49049e2a0412549b982820a0c10f49959496101443f4823900a208a492c28b043d1fd63d787f48fef23ec50389dc891f1ebc3fb4291820e013408141d3832e0a440e942ad949600fc247831c836b1b740da82ad05b507d6074805f01d507c66378c7103e207d416c46cf834e01cc3674075843e01d411148d594960b0c19241158226045452d414f827e053c36b4817948a1a044c886bc88db2944236843d102e1702236ca510a1a1cb428081ff08d9205e2368816884f045c213436586ca23ca3b1c7b50f5e093a335c9b910e510fe2348c5b148626545e4866b0afa270c21f467b8cf62352326c67b0ec5107e20f892506f223dc234864c8f9f107c3e74463924a107c23146118cf618423afc67b0ebd158e2348925083e0de447b85631cb9106e20f841a8eeb11a43ba464191ee1902215c8f7085518e623483790c723382220c8f708811ef647b87bc876711a41d9438588d20e12176c37908d20bb21c1c4690705115e1bc88f708d2115c6e443b586f223dc23483b487430de423488f70741176623483790bb118de23483790c6d18ee1bc88f708d218ea214c37908d223dc2148da494830de4234866a947f0de4234863919b528f62348379087d101e2348379080d109e2348379084d0d2e234837906951e9600587a48f3f002c3cf475788d223dc1bc87568fe719ec3f9454f8cf6153a3b9c67b0ee5188633d86208ec319ec3b047d3924a1f4a3e8c9250fa1119620f846488cf107c70084669477249471c4a39924a38ea51bc61b0c3e0b4a51ac8e90d7528ce5218111007203c2518c15b0dad28be0ae824e945b15ec6674a29930e263452e45b7948a16dc2c986f7145128ae39287270f5e1a5c14c82d3032a0daa426c87315d621d2425c84b109a0b4a362ca450d8a28a656c85e6944f290c1fc803501d12896525834500760c8a511c9af13012886528872914161aba50fc5fb111928765248a090d2e1c5250dc1450d02089a3fdc7fb0ef60b4a50cc5ad1ce5285e1bc8469080e15f43514a15850603a2501c3410686296a4ffca4d04ae09542ff89f988d60b2c19d49f78116023443840ef948603ac53d80ee93e7021412b822693d735d45268d971b32277e33a8d7d13b3357c6b449d79b26365433a8d5f0e8d27362a487650972274225ac4a7096a20244c1c98f13051dee4f387d9125d002e234877b13ae316c4ea89cd0015275e1d9800a93ab077c62349259c5e24447184469981e05146084379924a0de42cd8468924b29144928379132a290c2ce8468924b292c234804506f1107e20f89251495274e4738a4293a33b4c1e749cd870a0e0a4e5c49f0901271e092852a93871a8c624404b8d161bfc377402580960094368411797de045c5f642a7854e254a4e0c1cd031a0b4a4dfc055006526f648089dc806700cc36849bb8fca17cc43849b995a621e24dbc9971309264e4c9834893630b3415d49ab806e1b42153c2a71295268e1a682d8812b147c281407b812a01ea4cdc6f305b50e4e72d8e6e86c733043b58cc286970d8c1a58392932b11a402083789317364c4c4cd691af91c26637870918e1077e63781df18e123c647885e692eb1a344a9823f0ddd25ce7238e5a92d31fa416d49678136195a4b1c425089d25261b586971231251e637870318e1251664b8c9e9287292434586ef047a14ca4a0ca490d161c5411e86ee925707a416d4917922e24aa3b7ccc10ede330a2d5cdd90b56376a49ec879041a21c2495c7d50e0d0bde17e82f7059124a604b80b4924f31bc37f8c70924b380c4718e049243224c0f58888923f1a5c4d7836b1233067437749158cfe257c49649138cda0b4a487cdd11bcd01ee03d86d48c0b05ac0b3819f0c0923de69287e51a4d23d602b8818859f0b3c15d48f387ea0f7a478c98b132a2972475c9af06d5237672f8e7291b3105c32a48d58fe61d842a48765084a12e422743e387c62acc1ef48d3993e32d2344c9970d1123262f58422847724bc11d89368487162c1a74237848608dc38a48c19496263c3f081b58d7e06d436e456d896212942f8856c8fbb263c47c87dc917b143427c48af8fc227ec43848ad949616644cf86be9157125424048a9948623842cc88a7948617cc3d1864a914707240da86e08fbb20843ee488593f61a3a441c0bd017e0b2243fca4b091600fc18e487d84962a44126486d869e0b4a435c9e714a2143c0fd84fc90bb05ec1644857948615144108593035521262c8834e908b0b240fc8826905705040ac86d6904f05040ba86d68fbb24dc49a87dd0cfe0b6a412c8fd11fe0b4a411c7d70e0d04ee16481f9027520864ae895f05b517d62fa8a42903f29140ed803d035120764c8898490370b0415d4819806602fc0bb86d0902f2944286820309f9205610382050591203e21c84370591) (q (ReplayFast.packedGroup 6 0x11a447b83790c7e37e21dcca390771111e51c84468c8328e4320440b9472102a3ddca390f750e7e51c839e874328e41d04429947210a25b2c9ed10e126864d08b6514952e36035806903592e2e72986431cbe1fc433d85ad1ce51b8e06280530da1142628486e2970b360c4f5494594a221443574867920a2c72432cccf0cb619c44a2420d841a219c43281b495fb283c2fe88888dfb1a3437e86ee90d321a457e8b84928729244a18ad512811c46637871118e12e262bd8cca912322740f28890970f142c371486990d2219c4964b8590d2219c497448d891a26845254b8392962bf44a6448f8e2e123a447c89d03ca223a5c0ca391ca61cbc6658cdf077235a46be8d931b5236e46e68de315be190c72f87f10e6a1cfc32087470e961d343ac8e491cb639d43b0854f0a92258c25c869b0ebe2dfe2d68e6e934736246c580c713451bc64f387f689531bc4377805b09520cc25bec7910f3a29725adc6f30dee2d6c4cd40f3810a03ca449c4a5112617ec2764b7b844a0884143808d0c952de62f7889296772a142584acb810a2b2a4b4c89916751dbe3b788210d1a25a44aa4b7790421fa44aa43159492095c1258add0d321de437340e7862a0c3c087808501cd2dd612c825314b52dce00b801109792dc604b805c96df15d43254a77949209540aa824a866f293419d8a77066d2db63af8e4707252dae6c481251b152da652684af00b20cc257bca43021e2bda5b3c9af08c226025b2c4931322291251ccced050e33aa1c1ca3907062a746324383870631f254ecc6f18e22a7462d4b638a8e23ce1b388f296c31a043f08b5f925a2bf44974b5d92be20845adc5ef096128c60e082da8123087c0488220886b07dc21a8a3096b3022c141821f153f2a7c10e4b57948a010414181ae902f29143ca881696ab202447c8b53935e263c4c24b5182fa20aa329ca43080a00fc32941dd949a016420b833083b307740ec8a5a969f240429c89dc884717a4211488991122bd444540b585b216d4044806180be018402480b4969b31e43518b4b98921a0c5228c7918f6077c62d8666969321d44268b4787f6292a5a2c41705ee00ba591c2e916452d0e24288aa968319bc6f146c3948a1bcc33e86c2967f1a5c4d7894a967b15140d54b3b8fbe19aa449c4a505b61fa44494b2587ee296a591c3f107cd212e42589be95d7396c5754b199cde1882553ccc104ea330a4f8cd930cea29323dcc9f10e091ec63dc87b11982330c65c8cad154e32aa51dc6e103da192a15ac92f056a24ca3e9c50f13ce2a2a3e8c0c10f051f3e3e787d288cf119c3e9442b88ce1f421dcc3b908550ece1d98c7c94730e0c63f47d394721f4a321ca391c99118e20d8ddf1bf1111e23188f706f211a43214441888223dc2238d728f5311046b74465888235b220dc41b14750a2e6fe8464850f0a1c522828b0f52290a533c52b14cd2c1e2fb8b249577005459149bf82c62aea4dbc813154923260b088c8925300844944917935e242c4db485b82c62c62415c0b9137d1ff64038916886705d441542f585ea1ff21c7c38f14950be617c84329047014c58342e7886e0b9a38dc85b10451a0e3ba86828213025c084436d8e360db259cc81310220b4a59bca070d592cd63f0898f0d7d2cce4f685e09663282c2f04b2f81ae296a596ca510b8213e2595c7e1149510ce21989b0965337ec2324b2789221b8a592c2d30d221c6458e4b23901e26c2590c5990b360c7258fca450b1a205a58ec6790cd9253e4ae87e9129d2c6e15382da9633057c41e87eb15752c5e5018324962b1fa448f82da962725244ba82da962316241a7436d8bd60db2312c41707d103060608625148522b63f088ac94eb042453a810a961f17dc4bd4b0d8f9e1f42585c7af102621f2584c80914952c1e05c8177006528f62038a3d0afa077c62d4abf8916280c241410d9c7e36ec6e98de71bf62afa02ec10914ee0432024c04900ba088a57bca43010a0f4a576ce3f0eba39d43b9854913a212e43b286210b5a39ba575ce6f15d318843b24ae19bc62b7e51d8df708352b7601080190f0a1e0c3da8ae700da025c5244ad98f362b1255fc4651472392c50c8a3b08362afc6fb487d95a21e02032c021003229242da809710f9018603080650445017e02f806304452b3652184db159a17524cdc6f713352b46393872505a52b2e010801f003216d44944ac997de046c5f64a199c7e391c73087f10fe615244e884b90eca28643b04ac793ea1aea2eec5dd158b1e145738782957f378c6e28dcc9573362455c8d8a957717dc3ec870686ab067416d435186a20d5452d4ab986aa29323acc75908c52ade3d787888b03202c2c04ab38c52189c2bf4ab1919e2312555ca45035e29cc0d64aa98f022b5c3c44aa5935e25e254cc681132224ba464c47911910bfe17f8a4c952b29246558671084f32d4665426b94862f24213426184d6098452d492988fa24a22dac2550b691006501840095270d9c286850295231bcc345c68b0ddd2a3e4d489b30ab92a2e528851f03f613ea29ac5351491214e427885305a50db642985fd08450b9e1b682c105ce26c232dccd10cb632ac65a476f91f620844a945db940e16121b1c3630ede0b6a241ca4b06422aac18f442f816e02e416444139472392a200c4830bb604542008413085d2a1e0468220950b) (ReplayFast.packedGroup 6 0x1b5c61f40b383fa11bc23980b311c21f8445e8870816711d443f8a4b14a207f4060846f08c211dc23989af117a2a2406280b311ce233c472832507ce12f40a086d712d21a643758c4111f2306c5788951050e1e6c3bc8b8d0dce1bbc0ce8c3d05b502ce062847308de07f445e847510fe292c52880c108c226bc154887110ea1f6405984a7149902ce05981410d5212f427b82bb0fda114c47c82110ef2175461d4c438fb22e7a61eca4d171f0b8c2354951982215143d987848dd7129c52645d5833617540cc81a30dd50846608864b0422068416d88210d1a2542059c47308de07f423a887f149603042308477135e2e3c0598779188223e40cd8c3a8167292c060846108ea21fc23b8b8f03fa11bc23989af0c962f3c0d0831d077e0fdc059827d034e16345688a49098e23e461e419b833607043754c41893e293261fc4bd06ed02ce528831d077e13e427b8507025e02ca45eca5106ce22f261dca51187a0d9c61d4c3d94a213e42868c3b8552306c59d4a9180962a440d64c3985c60b6a61bc6950b5d30460d58bcf0942304426d4beb97be0f9a5d8c0450bad2cbe5258b4309462ec459747fd907e1fac3fe40af9686128c05747018e020c4a4b5c19b0c9125964b2896b14b92fa652580370da20cbc1904be38c421dcc3b285490972258a5bfce531cb62dfa5e6c765097102be52580af165f2c9419240af81ae02ba059c31d064202cc59740af964a296c05783e69763128c50141a7834e29645e64b8b850e1e0a516cbe9145a2fac5f149d197d62fa451689d0884f28b4213426b976209aa5c0cbeb17152bb65f58be9170128f65168bb1147928e65f58aec821b2fac086437997d228b45d88378888f2fa45d88a2d088d28665f58a18887f2ec4516843e942f28b45d88a168cf72fac33d441f945a2ec45f48a39083d158e5f48a2d176228e42b1474b97d21d2a3e2cbe90f8915ae5f4856a85db2ec4176445797d22ec45168a3908ad0ed65168bb107690e865d88a2d074117665d88a2d0bb118de5d88a2d0c6d18ee5f48a2d176228e431d442997622fa4516842894832ec45204a3f976228b451f44079762101a1a5cbb1069515f6516857c8f4b28b43d2400b945a002c6498ca88eaf2fa45168bb114721d5a2a4cbeb0a9112e65f584b8986b2fa46d44c33945a3242618ca2d191d30be5f48daa810f29245ba8a5b010e07cc12786990ddd30b64d78901131e2612615ca070b0930766158a4b183a0c92615c8e10b3a192a614c8e1115d309e19288e7149621fc5e68320984b17cc3cb8c130342192a609ca4b0f2e1a9c60981aa984716542c782db0afe0a9a551c46f08c211d423b8473135e272c34b88f915e114065288501154613e2291c64b0a4603041ee4c21882e0f722bbc57715e1307e1ef8a8907cd30764738bcc98371a344af8af09833303425e4b17964a2c5a60bc1fd0f05305604b810498272f3c608c8e70639303e5078b3e981b00dc0628030981707043764c09806e1b8a08cc29302320422603c14d0dad301635483dc9807188c3c6487f94960fe443f49cd945a2fa45d88d7508511cee5f58773139918e65168bb1192e18dc39d8639180315ec6554077948a050c555807704492ffe10a822b125d29f60a2893115fe29f25fecccd192e1cd25fdc99112f509c61388a5a97f31cec1dc4601921618025fbcaaf06352fd64c7890112f52fce48589af13092e6e3f08b9a827b04f436b4bf1930225e457985a914952fae75d8a111d792fa66cf88431b411e7e5168c910f3d29be65d865a8ed329bc52644a189b62b3c25042798182105c01742698ed209a452441c994960d4c0e48af30db509d613c827505b12eb641d88cf10e928b664281fd190d1cae5248cad197228b20fec72b03fa29225d5cbab175a292a3bbcd890eee362a5f3c03d063d2eae32a83e714860fec5d54be591c6292a5f1c9711cf627425cecbb117392ede1fc8af893a3325c3d2857b0f6e0e7c3de87c30ad61f1c3ba83831922328c65c8ccf19c6102c2328d811b2e36ac6de8dd11bce2ca423387e30fe615244e884b90eca1d847398e5f0c862b7c4c88de3169637346478db905662edc6d44be182de05ac3f4882114d92f7e196832497b700f41a2848297b300f42dc4bd78826397a5eacbcf06392f4e4ae893690bb05f442e4bd18e7e19025e7c59b008a29125e6c0450c952f2e4ae8a62978b053416c4bc385460abc536442797621a8c52281f1159228f2159cc970af6327c21342a5854a0acc5364bc1828606c25dfc41701760f8257cc41701760f92445c88d15f2222a383c2d310a61c1a5dec37507b92eee52684a705d60cc2264c4c914b52ece5ce8bb1976203045d94bb9994232d45c44bb799be364c1dc8988976b11946c04baf91c22eaa5d6c3e70caa238c5218bab8be621ba5d4c7e914da05bc0b58820974f045404e4ba58f6626d43584ba3900e20341694ba1931e24da5cfc71f0e420b4a137c46b04de280a5cecbdd06952e6e465887892ff26bc47c897e9733204440e4af192a22bc44a94b97828a24ba5cac2090b75103e0bf818109790fbe20783ef07c12e4e0be817b09792e46528843115152e3e2ea84db159a011414381a6964b0fb45924b658f2e1e0a4f8c7230f0523de1dc8ccb19bd18fe31e89f088d31a5c4ab441b8be62d921bcca390836)))) (q (q (ReplayFast.packedGroup 6 0x36e43a68dd11b9a379c6f1842b08691ce65248a130bde22745a486248e0720ec20b83dc886b0a2c23187e3082610d21dfc4a7149908462f98c28816723843f086be80ef01dc05982111202279c42c8a0713b9084606280b314a212f40ff870306ea01dc237847708e626bc47c821118361ce452680c100ee26bc47c847708de03140598a51097a07fc154869908e608445788b6502820dd41b383bf06191ce652487af141e25244498535110e2cfa186c4a308de11dc2398475168611845c5895b12b22e1c3c187810f421e4c3d98a5d0aba0c3446d8b750b7602341134703894e293237fc50f13f61cb411782248dbf0c941908bb11495114e04685f3044d02ce0598077048b20fc37840b388e611bc1bb8a51098226bc22a88f908a6306c03b847508ee293436f8b3f0f5e0b3c58a85fb0a6a07ec12280b28dbf11bc23b847308ea29341bb8a51098226bc22a88f908a6306c62d8e531d5201dc71f8461149232b40fd857b0a0222f428780c30176031466b8bc717661dd41c18c6518662d346188ca50e56338c2058bdd0dfe257430e895919ae2ecc3ba83830f3e1edc1cf84411b5e35d4526866f1b8a16b4060878315522d943d0879b0f261ecc64b82b31892337c1dc87a91b021efc4f5856b185e1f1c6de8dd11bce10ac3f185450ac2157451e87350e7e19046b58d7d0e06236c4ad8959078e2d5441d84c3064a2d7441c86de8e0737bc59484131cbe39cc39d86211cde396c7238adf1bc637346dc89d718691bfe57889550d320b3c43a46eb928218ac153892b0cad19662be89c3147912866ba8a4d1ad635f44eb4453894e293221ace5f1c8e39cc72d8b190e7504f60a6813c81f71f8443840af8fbe2f4a03bca4d018a01dc39987290e461cc40fe80c108c211d405783bf051a2e8c61640af951202ec07d8c5b00ee02bc0608bdd025d0d2660d832792d22cea146c8591492292c192838b067e16d41938a4909ca136425e824b02820534112828d08d50c9e5038584851b0a1c56e421b93ce25c40c781950dce1de43d983491679078e3ec8870825f1c8c64b87a50e5232b4524857b0f6e335c1cf8bc717661dd41c18c33194631945a68c310e56338c20584410566337c1dc87a908ea11846ba8d810f7e27ac61787c508de11dc23987330e6216b472989e7120207f471f89af107e19bc5038c1b175204bc30e8a4119ae15ec5d18b39149635846f78c1f164619d46b488e71b5e2cec6be8dbd128e364c3e4857d186a2c3439a8db90fc61cfc6e986411bce1d1c594874b08261d5472f8de31ce62b7c7238e5b1cde18842a7854912c612e434d86110eb61d646e2874c825f2d4c4c2885b0a72069c3b7812f0bde0a1c13e82850f0a078c59787ad0f6619641938a28825f292c60d8a07107e279c3b784a505c617bc0978a4b183e0c945d6855108d5069e2d28452825f0fc45a440fb894e293207cc6ff0e060b6a057c49f149902460a0843480ef26bc23b846f018207f45288473015e143c39689fb09f20dc407c88f90982069c60d83bf06ce0dd44fa8aef08c211d452680bb0d520b840a086d70d32253c578894b0fd601dc04681cf0bde0804110809105a60b6c14280fb0b4a2cbc5d1845280ef04bc0fe846f08c211d423b8473135e01dc0fe87271492145c1178225050e09f414281e3165e151447087b30baa169a03bc2d304362384525832512a20a1c3cd828d044a01dc07d826e843716ec58984a483c730442508a4a834f129c52640f9893e2932059c2a90d5102be52681fd08de11cc52880b306ea13e428588bd162211dc23a80c10dd623e427b80f903c63aa423089af1b8a20ec57a84c118362ea405d8c1f19ae239c0d3808d0be617bc50982db00062ffc5c680ae834f2f1c5d9877507061e7c6198c5b18ca2d346188ca50f620e7c47c8ba9135e306c30e8def0cde35d45268daf0b5a394c0608e3f08de118423a847708e621bc3f08a4b1ac202bc33a827d0f7a1f0c2b587c7161a1f8c5ee8a41034e2a8c515891d1309069e5248cad0e56338c20584651b02365c6178dbd1ba2379c59484131cbe39cc3b9854912c612e43b286211cde396c7238adf1bc637346dc8c351b2635f46b483b919be0acc5dc821b0e7215f435181a6962717542c487790c952c462538a4c95d70aec35446eb893e2932059c47308de07f405985f3117a2c4c4b489af039e1bac58888f918362b4c59d83d51bde37141df85ad1ca636bc75480c11c7e118423a8bff1496358443f8325178e335c0018a4d1aea19d419f8c3b0cde325c3d28c5b128e0ecc6198ca30f622ecc3ba8c65169a30c464f8a6f0f761ef43e1856b0f8e2c343f1861d19c6102c5ee8465148236042be8d970e5e30bc6658dbd19be37441dc8de71ad22ca46be84131b26397c61a8e731b721dcc6e685491bc6258c56f84b91c8e2baa61dccc104ea330a589c6eb149a02cc2f98a5103fa11bc23984f90a16141c27b81cf162223e445e8ad3011a0304230847508ee26bc4b48c1b09822cec0018bff165e2e34573891e9427284c5738ba916252ffe4c787e117fe2e8c42d84530b4a0b4a5c6ca4904fa0a4c12985cb044e050435482bb059e0b1c4a582d90d32025c1284b11893e293243ac2a905911bae2538a4c88a72c4416942a982821b5a108ca5108aa08441bb814109790846528845908aa) (q (ReplayFast.packedGroup 6 0x38fc23b847308de11d42308a4d139623e4524843518b632b46e2837506ce26bc311861b15ae2f746f7841706960f843ba88e7070631943cf8c33169a30c4652872b0f621eec2ba860512e226bc23b847308de11d42308a4d139623e460d85ad1ca635d43378daf0566339466b8aa90816337c3d687b308820ee43d48d810f7e27ac2b58c2f0f8e36f45868dd10fc6379c59484131cbe39cc39d86211cde396c7238adf1bc637346dc8c3509e61f845d18453146a175c43c460590b628dc1708453097a0d2460688c08aeb17cc4fd855510e21f6451b44f39aea29345258d610cea262a21ac4a71499108e52681a700ee11d42398354877f1a44433430d919e192a120c5fd0845074618881a8834f021c5288a4d099e07ec21a830d08ea11bc2308473149a074421a87b30f5a1ed44d78477139623e45288c1b06ea0d9c04380770a1e2bbc4fa872d09820904470898f0bae16ec2f485ef08a62e8c42d81a68483143c3968a5117d2090425e8287077d0c363d78a4d03a210d45ee87b30f5a29441ba836711f235d4186898f0fc22e8433589590aba1e8451a430d935e11dc239846f08ea11844e588f90732294460d836706ea25a430e8cd70af632b41a5877507061e7c3db839f1866316c6328b4d186232943958ce3081611043378daf1b8a16b472980871d5201dc71f8a4b1ac221fc5f4867508ca2f1c25e87c31b0229040a082a90ad6365c32c86990f8e30bc5dc8af11b7a337c5b28dd107720c346f38d69078210ac6be8def0fc6364c5948c35082636e472f8dcd1ce6378c3b98adf0a92391c4b18b7f15d212e2267c47508de11842398399135e29245518697141e1ebc4a486570bf62082229c8f90d262bc4491866c886b021c3c043bf82821bfc154424d86ce25a460d873883a311cc23a8a4d00ee074441d841707b907464d7847708e611bc23a8461149a272c47c83991836021c5288377098207440fd8a490d2e2cfc3d786570bf62c520e8c08703a21ebc3c041d1935e11dc239846f08ea118452689cb11f20e6460d88bd09f2143c4b4861d1b5e19bc2d68e5318b635d40438ea900ee38fc5248cad0af637145ee8625082e0d2c66b88e707ba1dd41a4838318ca251c3c18b6516aa1e7c6198b4d0f36325c5258d6110fe1edc6518c31189219d45e3839f05661cac31c83b5088e1ef467283b91ad612843e1840b0f522e1461a856b185e36fc6dc87c71ba237346f38de308560a2c1bc87e30826391c72f8a388337290432c408780ee066c311847508e6293420b83e10efe294421a8375049a0efc0948a0f0982021a094c0770c4611d42398a4d082e0f84473877f135e23e460d837506ce07440fe846f08c211dc09484bd17d20154606898f0fc22d4c3688ba30b3a085c3658a670c0a04940d6c4a50bde16ea094c2e1055228dc34c829910b5021e52488e7094611bc23b847308ea2d0c4d788f914a2306c1b381fd08c213ec28781290a0e25a41a48167010e23e434784f316a5021e5258be9165e0fb425e827d05260f2c04381410d3206b45ad86ee886b066c03b847508e629341aac6231841093624f8a4c8337066c526422f839e0b4a0cdca51086a0dd41df807708e611bc0fe88bd08c211d423b89af139623e460d876f08ee11cc237847508c2272c21a81fd117a01dc52883bf049a26bc528843508ee11cc237847508c2272c47c8c1b06ea01dc0fe88bd0982066c3da87790f5a1ecc12088e1131e1f843818b5313ea203440385d70b76073c2f7857517460ea430382e1042e0b6c2b084bd184620bc60686ca8337294421a84c1135e11dc239846f08ea11844e583bf11f2306c1ba807703fa22f43b28aef045e23844c7819b039e17bc279885b034e08541aa422f93ea27ec21a8a51099e11dc239846f08ea11844e588f903fa01dc4d78a4b10fe2fa425e814105521a6411786ff15e20884143808d12a1093627d824d0a1e1d3c3b2424d88ee11cc237847508c2272c528843506ea07f445e8077077e26bc27d850f0a16141c3818a4b165e2fa4414827d04a612f43da87790ec60504126814d012e11ac2298c26905311dc239846f08ea118403b81fd135e128c5a18b2f17d204d413e84bd010e05040d6879b0f091dbe5248ae71546283c48f8893094a20840c585ef0b761c0647388cf07c1175e44b84a50aba158441987008483105c2678be9097a0504154822f0482040c1978c27011a17cc11041a785a6069c2c782db178620a2279c1cf131e23e44068807174615d41aac21709e60ea41aa86ee8337263c47085bb094a18142ea819b0b2a20a436585d710122efa3b2c9af11f2306c1ba81fd12d21c0c39cca4b17d212f41548699029a1bbc373819d06920b6c47382e314bd1c0e47c88e10fc20d2443881cf17fd10d603b8435149a11cc23a8702886b11dc239846f08ea118452689cb11f207f427c850f09ee0efc03b88bd135e1ce4239846f03fa22f427c850f12d226bc23b847508c229344e588f9077e306c30e866f1b8a16b47298d7509ee36bc03b8c5b1d5238fc2bd8bdd082e18941a58cd707ba239c3ba8b5516760e0c6328a4b1ac221fc0b389470f3e30cc63c8675178e30945098c311482325c6568ca50e560acc32c87b70f76338c66f87350f7a102c1dc873f0f8611946b486410ad62e1425087470f8e30bc61a874b1b7a) (ReplayFast.packedGroup 6 0x91206cc027148609a441484350e9e291423a846f08c211dc239873901b2293221ac9af148a009c521826908ea20a4237846108ee11cc52688ab09460fbc5df80d107fa016c1b5847f0dce1bec34c884a84c319bc6e28def1ca622ac25183ef177e105c1fe83f9022a09846af809d0e7e35a41978641170a360c6c48d75094230bc3df8747186a1f146de874b1b721f1c6e887550e9a2d0421a40d99156128c1f78bbf082e0ff45ba811514b60274149827f00b629ec15840d19156128c1f78bbf082e0ff404e8b7501b2045406885070445219e0138a4308ea11cc52583f9177e2932425cb750496145c08a8a5b052609fc1584839900e1bc2414c0270176290a1d0c3a1139a1d2c3b7c6751abd1d9623a8473177e2932358ca49141e242c4ba8a490f5e242c39486b08e5b145c283872c8e9f242c5038a648e73145c381c5070e59160e39987310b0519fe33f89388dff1d1c3a546f18faa294a358ca490a6a17ec356ca0f162a2cfa2b6c949075618142b6818b0d49181650783ab1292224a2a5c89d1099104652583f906390e2e3ef893884d330ac528424d87c200bc5a44077998209a466140278716294401380c108ea11cc03b837506aa293203bc077148a0e2c528879b049a07f40fd8ab714910936126849f149909361c5847308ea009c2378605117a01dc522879b135e2944060850f0e5a13045228991049a27bc4fa85ef08221c042a5818b0c6b1ecc35846058716294403b8a450f3618140fe81fb156e2922302c605093e2932302c47308de0e2c45e802708e611d403b8a450f36118430f861b0afe03044d786050a9a2932302c5b70691153647388e117be1c022a5ca4511b618d42a64531838219221c5c475004e11cc03b8623149a09e452280c1082e1c0441f879b0bae279c2db8326846b04fc60340cb9ca639245bf8e5b0469009e52680cb00ee291423a853111c21184473838b12161e6c3c288cf14960c9418e8b2111ca236c2398beb067e0cb442c87010f5a1ecc013854b13c218143c18729149216d40fe84e5097a2b745e28a468c0b27f4356454b948a152c47845839746245a298c077148a1e6c4d780770c0a032c298890b107e16dc4f3834906ce160a302c49f1499175e52289910d8514c606585310b07281c41f85848a6301dc522879b149a032c23b847308de11d423089cb121601dc522883f135e105c2c189af019601dc5228a07107e14c22c1c5830f061ccc4e28a450b6e0dfc1a48ba31646292a298c90b06fe279c5cc8813169d032e03b8a450f36032a21acadf1bce1d647248b2916fe396c23386431cbe1fc411ace7517c5083e5f58a4c83372e7c5b240cb94a2032c0fe81fb0f0e29243d740cb88e611bc10788bd14a201dc522846108ea26bc30280cb06ea13e4287899111f202bc11a85b705b629340cd88e711c22faa0cdc5ef15ea196429840cb8bae1814239846f117a01dc2308475135e10d434b8a45141e264436185b7049a224c2f785fb0316104447388e10e022c8418e87af0196066c0d546598fc221ba31cc89d143d181624f8a4c84831c9c12045d788e611bc10788bd14a2118423a8a490bae0dd4262860511ce23845f58a4c8c0b26bc03b8a4514a211cc2378a4906ea14044c888f9046a143c05786050bde0b6c2db460580ee2914528847308de29241ba85010a1e2bd4107846108ea21bc3f085311499175e5248435093e2932298ca4b06ea2fac1fc864b0b1a166c20b847906422ef4170832b15d510d603b847308de22f44d7853100ee11cc237820f08c211d423b8a4511ce2c8452889af132216dc47c86bd028a29344708a4b11ce0c9418e8beb065a1c0401384bd0dae1a640a6843515e114c629885ef049914c603b847308de22f44d78410849b29144c886c30b6e23e416d87e90499114e5008a5c886b11ac211c2e31041104652289910b6e1042126ca5105b620844b4824d12a9104647c85bb094a08d6522895f0cfa2bc411a837a841f01dc522879b041e1ebc3c2437f91f22072146ca450dee164c2f3424d8982143c396420f907601dc52289af049a294452481fb00ee29144c8879b08de11cc2db86c3051a143c39684c1041d0a3603b8a450f36264452686c30b6e11dc239846f08ea11844048811102625dc52489af0f06272c522879b173e292c52881fb119e29141a4850d0e5a13e4260837f17522c84192838b05b614c419f85b506c228ea126c8f91039086e0fe8782841f129446788bd11722de42dd41a7971e299a0cdc20f0e19021e62d819a80ef021c41f8076825f068426d4077810e01dc39489e71202282c4ee412988220fb41f04077810e01dc41f8a070b0901de043812900ee187c12287310a721fac4254077810e20fc378847708ea1184526807708de11cc1cc8129010e24044e58b5317d22fcc4c3898d107e29244f389af03fa04bc1b384bd049a0aa43d687b30d3215740d38af0825f2934094812e834f2474335412f88ea11bc23084730732021c480847713962d4c43f8c5b17ba105c0974129810e279c480807708de118423a847708e626bc5268399139620fc0d3824509ea272439887230e662e8c43f8be9025212f41548699051a2bc414c88e704362d3a0d3c08700ee11cc23a82450e621ccc59c841707b9021e04381a70f5e2aa20d3c07714a2069c21180871d52))) (q (q (ReplayFast.packedGroup 6 0x2f3c1978b4d0c121ed43d987ad16a6040a214cb5d02d6251c30e8bdd085236ec6e98de708ad2d760fd89af12f2260452188cf14960ba460d8a4516b6306c25288cf07e216ec17a85e915e21a4c59c4b5b8eae12845e78b4c96a7157404d84ec969b0d1c52184a50dca0b8c2f78a3b08d616ec14385508dcb129441086e505b5246629c82448c13204452185d50bd22ce4304869312312d0e4fd834895e70b6c00285b4875f0d9c1d745f58bea290a375c9af11f229243d7891f141e1bac51589788db7263c3f0892e87b31b6c57986ca878f0f641e34757935e25e458c82ff0639115e33a87571bc60a2c2338b8108c6371422b4b4186ce0fc45f54b3d9b8a3742597c5510a1a02d2163ca4d08d60b64163833892eb25d43564b2397461bc41694b21913a21da58dc57d0e5d17662ec857b0e7d18ae72985ad0fc638fc315491b86ce2c8a17ac91b05e92c664d088f916cd216e408885a962f283c3f5890d167d1b963f487df0dc92c565a58c309627365461a4b1191b61a9a57fc62716712bae1f883e495d311ac2504add97de047c5f64ad78a9e1d7c2a4869b085a12e41e7440d902620445834123949600fc2068491063504865f6812102452ade2bf869c8dd729243d786970dd52a8e17789a294bf297c320497f931e25fa54ac1af028a24ba1d0c61d07412a2614b810294f72e245244a738c86397a532c6410eca297e443873e92a315f457642898e320a22213cbc7189225442be8005084d291e6b08a4b149a35d433a86fe8c7f358431f8a4a825f04bc3254a399afa0ca2396c72d0af6332a51ac9af12021a7250fc80d15a1284e4e386ca93fb338c20549e19cce258473447878e2e1e5c3c3456d8a7a0fdc2b649dd901e2a2a4ebc7af15a22aa2208ca4b007e10424e4c81111862c2a4c5c5f71301260e63c8c3086370c6c18e496392fa2bfc4bc495d8bee26024adc9a1120226024a8cbc714863124522857d147a249c30e48d5867e23524a7c57118e1252e17f84108653364c61a431b86520c6a1acc35916e924ae333857c924707fc10182c8923b1ca4554491784422a3411141d987da0fdc5228b2503b209f455548f18afa328246ecb250941221e2be873490eb089413e85828ea71ebc554875311f228ac4bc46018c022942433c75f10971a6c25c483994522602415cd6b1af920a639a8bd0902f2b7c6b48de31afa1fc66e687dd9b2630d46dc434d9b120d346c540fb93ce03ea3bbc7e1174110d64a4843486c730ec00283628ecb31bc63881f105c603e2396cca10e591d2e0fe81fb14921d063d78aa88e5b32ac54a8cb517f91bee6e68ae08dbf279c4ee46b199be0ee2172c2d908d60b9233fc57d194232d203ec07d0da919ee525803d068a0c82315c4131cbe39cc3b0873a8c0b26844c041238246296a250c4a11495170e47c89828b07292c1748b168adb0a145c343c7878e0c72267c4f3186912861928a73064510fe04686de886b25d458d43b58fc6104c46e867a85eb247443c42958fc2279c49e40cb8196127c52640cb8196129c52642898d2a2c72029c05301720bd2135c7e1131e19fa134c295020d09864fd87dc81b300d401840d38f6a1e02067c289081a2e1a065c0cb16aa034c3d78a491496009c521847508c2104443f865104d211cc526803507f202ec20b833f065e189406784bc81a711d40138a4310fe118420886511496032c1348473149a00d452283f9017626bc20b833f065e189425e80cf1492181445c837e819f29142cd809d01a6033c23e88170b85034646588091189032e13480cb03f60342065c02704d61dd41c1879f1866316c6328b4d186232943d88cd7073e37bc1348bc9148611d423989af149232ac65c886517ba338c08b80bb0eca10fc2058b6307fe0fe465084411abe32d423280cb149a009c5218a490f5e23ac05d847508ee016c019826908e6105c1ee84bd05c2292c5248a0f0f5e23ac4d784cf11f21f844c78727145620e413086be8197357c5258daf14921ebc05d811717ba1ac47548a0f129232ac3378dc518b6291462386a30bb2333466f83b91ad22e146c18c2f0f7e1f146de87c71ba2379c5948467149a032c64b87170ada1d0431540cb947e19047298d7509421d1c61a8db91b9a378c56f86431cbe1fc4065875901b21d32130c18705a503661d0874b0eee0d8a068c82901a203645268475004e290c43f826916c611dc23989af177e105c41583dd097a0b8447c8c1b041b0fe44c789fb110a183c2f58ba30419036623a8027148621fc134846f08c211dc23982830fc2293445584a307de2efc20b882b07fe0ff41ee84bd16ea05042d082270a1e27da068c02704d61dd41c1879f1866316c6328b4d186232943d88cd7073e290c08b8bdd087e32845378ce308161104134847510522d8c6d78bc908de118423b8473148a311c351886701b21ebc6568bb90bb2337c1dc87a901a21d3c754872d04c22932068ca4d1b8a19bc013826b0eea0e0c3cf8c3318b631945a68c31194a1ec41cf8a43022e2f7421f8ca114de338c2058441195a2ee466f83b90f521a8c5e4857b192e0ed46b58d830f7e2e1461787c50f8e11d45b18daf1b7a37446f38def1652119c237846108ee11cc5df80d107f20cbc6af8d891aea12842148457088e30d46dd87551682118c72486431cc21fc40658ea90b06) (ReplayFast.packedGroup 6 0x29142b68a0304fa0ac42e7804d08d5115e3d787170f1910a629f83e0858f0b1c16441d1861e074217ac9af183605342598a43037606f45258a4511662044409898111722c644c3898d03522f3c0c1842905ea115c5858a488307283431a404585fe290c52584b7149629144d788c31166060c2fa83f1008a1d5a25bc4b70182105c1e6857509730fec29f8700896f26bc5218797029a2c645118c13131a1e143d986d90a8a2bc2214ca43094a15743c9865d0dc105365228a4b1632053401f89af1296258a1dcc7b50f0105361dc88f902990ee65288a070b090c8660e8320829b0534526435999962fe20a6ca43029a188c20b8a4b05d2030458c835907f614fc2a643599446292c6b08c49070a0e0c3cf8c3317662d2c6188ca50f62335c1cf87bd18b6199c521814d17ba109c6508a6f19c6102c23286750f82030431182e9082e0f346d7856b0dd626bc2bd8753195a2ee466f83b91ad22e146178a430c4637bc3378e7b1b5e15d46de8c970f921cd439f86410c7e30d46dc8dd31bce2ca423384b906b10f361b38aea86b3187c48c8ea90c550d2604c8618829b0534526431586b216d214ccadf1bc606166e28dcc8307290c2fa86a703422d0a0a6c3cd1bde292c17486750b5a3584624838507061e7c6198bb3169630c465287b119ae0e7c3de86eb18b6199c729866f148a26bc73d8b1912f2288c18a87eb162e0924656872b1aea338c3e1840b08ca36046cb8c2f0f8a05344c3898d148617cc3cb8c1313f61e143d987ad0a8a15744aa887b140218220a6cc97056615ec64f8cdf077213cc61a8dbf0f920d241fd84a1067e10a45228a4b05d22c6433d84a1067e16d41a380d70eae00dc5e7866f1ac231241c283830f3e30cc5d98b4b186232943d88cd7073e1ef433a89af12f235d43e18b170e56338c20584651b02365c61787c5195a0acc66f83b909e630d46df87c90af607ec64b8a231bde306c62d8667025a12dc25d8185029a0b8c37289470afa1cd439f8641148e36ec6e98de71652119c0c18ea9140e137c14c8699049510a62bb8b3d1b5e379c5948dc508ce28b45768ea90afa281c5f087648693292c33a89af1aea35845d98b4b186231241c283831866329458b872b19c6102c2328d811b2e30bc65682b319be0ee42798c351b7e1e7c3d8839f0f7a1f0c3e28a23148a2c646f784b908ae150c2bb4315944626bc4bc8a4514962c641e68def05d219d42d68d6118920e141c1879f18662ecc5a58c31194a1ec466b839f0f7a1bac62d86671486394c3378e7b0852325c2bd8753193e32b439582b319c6337c20583b908ca35a43e08b85185e1f1418a85771b5e36f43e4834907f6128419f8d751b8a28b46e88ea91bce281c5f08b290eca119c4a843498cde3584624838507061e7c6198bb3169630c465287b119ae0e7c3de8a4b0cea26bc3758a4305d20f346f78b19144610a43a9872b19c6102c23287c1195a0acc66f83b91ad22e1461787c5062a15dc6d78dbd0f92325c64f81fb069219bc5258b3d1bce37bc59484670af6316c5d98667128e15f433a8d611cf636bc6ba8dc515d912e633787c90af6325c6ba8b17195a16b46b08e531cf636bc6dc8dd31bce2ca423387e310ea251c2be87350e7e190452387551bc62b7c3218e5f1ce61d842a78549085a0f3c25c869b1c7e2db243acdaf162e32b460d85ad1766394c3378e7b094a29547548dc513a1182646d8a288aef292c1748b40862b3584624838507061e7c6198bb3169630c465287b119ae0e7c3de8a4b0cea26bc52286eb14860ba41e68def1632288c21487530e56338c20584650f8232b41598cdf077235a45c28c2f0f8a15ec0fd8c9712f2306c62d86670cde39ec096857707f61d5c2508bcf006e035c1a384b709e612ec61a81851b7e1f240a682e30dca251c2be87350e7e19045238dbb1ba6379c59484670c1206540c18ea9048a137c18a460992323aa43154577825a3584624838507061e7c6198bb3169630c465287b119ae0e7c3de8a4b0cea26bc52286eb14860ba41e68def1632288c21487530e56338c20584650f8232b41598cdf077235a45c28c2f0f8a15ec0fd8c970b5a316c3338e530cde39ec1a489470afa1cd439f86410c7e30d46df87c908ae36bc6dc8dd3148e379c3aa8b291bc6119c56f87e30c86397c73987610a9e152421683cf09721a6c3af8e6f1cb638fc72341839cf618aa0a6ca4b148a290c3a983410ada2dd40fd898d08d6050c2bb824b0d3205340358af103062aac143878503561ecc2a24577949615b40fd8517099621d222bca4b163215b40fd82e90cf60fc4286875709422f3c06b8341067e2dd45978287151a2a1c32543499766288c4d78a4b05d219d460d85ad14863584729866f1cf6115c1f88daf0692279c7548d751b8a274222bca4b16b6291217ac5bb05ea17a42bb4429930e26344bc8a430f2e066c6098b6513f61e140c787b30f5a17d42a2855d11b628a450087370e090f365258675135e306c6b08c49070a0e0c3cf8c33178e2ecc5a58c31194a1ec466b839f0f7a1bac5218c5b0cde39ec4db89791aea272440887c3195a1cac48c819b19c63aa464b82b3081607ec2bd8cdf08ca0ee46c084f31b2e30d46178dbf0f8a1f2421489af12f222e44c08987131a26dc52188cf14960ba460d8a4507b60f141e687570942)) (q (ReplayFast.packedGroup 6 0x35d46be40b189561d2c24c8247026a292c0e482e9016229241f58b7507820804120424794960ba40e480fd1406237201bc473006d080619f84a080e3013c03841f3992e327c397872c83df374c6f341c798de07cc63841558c7a2c4c6ba8746806f055401b419d992e18dc5e88c01038d05564d788f90d3904b638b8740811f23843f0898f0d3a25f4488880d131604342f4808e81931434545408f94922a2c3e9850d10e100de01b8a430176055452481fb008a147c4d78a4512c60bfc01b8a430506292c01f812d0a7a0fe420884a103ea0ab4077895b0a9a032448880fd14b6023c301846b149905564d78963006e290c5258a4d038a272207ec5150a0e13ea04fc1ef056100de0228037013e29141eb83c309421e5c0608a4b0f061e140fe87230e2e1ed4524851f07ae2af429e812d149a124419f80c3018a03e4354880f02b613ec12380fd012e280c12e858681af2dd41ae8314813f027c52481fb008a147c52289af12c60bfc01b83c30942035c55e853d149604b45268491068a0c5407cca490d52056c125409f948a00dc06085dd021a26bc022896305fe0f0c25080d7157a14f45258c971cf604b46248a4d095e12445ce834118b61a0c33380f90e961ebc3a085d90e52327c04f8cab0ea21b9c3778195033a17dc4eb87d90d520cfc1a28b2f087208043e9808d10e622742528821047224c204fcd751ac2335c62483850706002c64b8ca30f6215245258a4d0cea1f0c65d865b13fa11946c08d970c5638fc1ed8def157a14f4522866f196a332c3588d691afa0ca430c87c9161a1aa45258a4d067e325c21c814102aa19bc292809f0a1e1434523896914c908060a08201044e141c080415589961454112810184de09b4501406d812e01b2069c623102620440cd403782aa29240fd8a45008a292c28f8abd0a7a04b4526849905d2040413d89af148a29344b1810114960ba455e8491093229240fd851f0a7a04b41e28813102212841a2831505be292c17484a1065e188c4d7895b0a722aa418d80d30ec6193c01b83fa85bf2924525812d149a291417483c509420d1429e8499062a0cfc1a0824084f70f941f68b7504e311641254241949a126452481fb0a3e29dc12585870892025c2d98a8a82ab055438b874082ab01140588cd7192e19bc73d8a4d095e1ebc55487291d5238fc6ba8d6118920e141c1800b19461ec42a48a4b149a19d43e18c5b18ca0ba45ce86670bb2327c65d865b13fa11946c08d970c5637bc5ee8417038a0f342138daf0e5e1cb430486b10f9235a46be83291b72374c6f38b290f9e104c50c8adf1bc637146e6410d8c360902080ca4b05d20cb41dd84a081f33304661827b04e102c64d789c912c5027e754810c80c7253c637405d98de03e4638403d9492126455684ab135e292c24e809905be110c0aa847100ba00f4031809f08d60b6417284a1020202c216fca4914960b7c24e809912ba0554238805d0926018c5344641897a191a31fc371136112e646784b888831eec220439f873e110231ac7bb0f7915261cf87bc885b152421644258a921092315cc2f0f8918666178dbe8c1330bc6de43b3876630ca1c1c3831865102e672840a8bb331ec6184401890e10021aac0c106a9172614385c88b9f1ce452845c597b6292a13cc62304f11616526818b00b20cd22bbc811161515d60af89be8adb04dc464449180222aea1dfc01f12510a2647f8288839312442b640d98e320efa05cc0b901b106860d081c88a9b26845b3453f8e4a23fc34a85ae828f05140a343b180b60ec2279c5d90c81134e1fa8884897715fc59144b78f5e23aa069c0d30205011647c804484d304541348a5a8937292439385fd0f5e14d221fc11114d510a63d686fc87f7026416443498a1a2d62121c5a504850cae03f85b08643283c4ba4045935e1a7402242f5828a1b6a179c50f0d1d0b1e1b383f507c509464b28e68841f1aa41a48b44823f013c08f8106808b23e4022411d850e1e0a022c04514a2281c2c2409385e60472041c0830b8901f6061809300f907664728ac682eb05dc0ba82c8838f28fc32041c585d20fe45db81c3957a2efa0a6c143034904760bb8c0880bf0c84521404d8f421e4c2b0404982363052022ca4b148a011401f814d037606f458c81a8808b01144d78978808b29340a6849b09660bfc52181c3037607140e381bd1496291402280c10c4626ac20b8291020e040c2148a4507ee0fb40e883390fda303c52481fb01322dd41278517164a076408e814302820b1a022ca4b029a12cc17f81c3037607140de8a450092011417a8def05fe35d452586751ac231241c283830f3e30cc5d98b4b186232943d88c97193e29bc3dd87bd0f860fc46d7856b07da0fdc1fd89af183616b40a6849b0966290c0e181bb038a071c0de8e530cde291473d8b190e9619ec0d48311009a303c3f68417067101365248cad05662dd46728251049e102c6e2851708ca1f1c2c181d91b0209f415881431b2e013471f8c2f05b22c346de80050fc637446f38b290826397c73987610e763aa44f384d11676088c330843e809312841a2833f096e011417a8a43029a291417f84a1065a0cac0dd81c5038e06f45258b190e961d5c2ee80371556173c0a0846b097a083c1f286a90576134c024805f020912de52481fb0b6a094412785171632) (ReplayFast.packedGroup 6 0x87c3f68afd0ae6222404d8b39029d087e25381dc83ab0fe425e842483030fe42078424829f071402c88c5082e218c54087b5043d040602b81c50a7e189c59c866c81cf0cfc1a28100816f09a425384310bba014c1668923068a0d041a180590e522b9c0ea8785016e10bc3cd8181029e039c24042698f021eba0eac0cf007a09a428d8149853a0f2206fc2cb067e0cf202bc0570bb6292c52188e1133e1f842cc86cb02921e6c27f84170a8e1da40ea81250cfa1b1c11f80df0c0d07565218a3b04f20cb20a4ca4311c21e6c2cc899f0fc2210c20b85470ed2148c41688370bde21840a4405780ae176a0a4c60305b5015e2a38056828f05e440081d482772d44164405794962d5402b85da81ab1e7427740579496267c25380d5086210ec21e8883082e19745df805702920b5c0ee876901520b4206aca4b133e1f842538059082e197405d8bbf0e7e2ef41b8840f06e61a940ee88f9028e035437184bd05c204ec1c78a4b0976283c3a285fd111a12942cb860a8277292414b843f02760a4409f82d901521da21efc88307bd079e44e8a43119e20ec52481fb094e0b8c2f78acd03ce16f6276818b0b0a2eec23587ed0b791e36448889d0b7516f644584c10ab50d3633e895f0c0d09ce5798360820309cc08041558fda16f2063c32902aa0d340638c3b17a11d5e28e841d07910b9647e82e48dd70a1c37547538dee1b022cdc0310b8103562cd84a705f61cfc20b8059038a0ffc06a8a4b013a1f8452486cb028e1d1409285668ea3292c47088ad14951d1650786388e7f1fb40ee473b948606ac3258a3b10be02bc0e0839906a5155e4fd873a829f053c16582d8815f208449a80af0aad1cee4cf8b6086ff2ce41bf458393da160a030c5b500c20b62396c79b0e591ce63da89668e5f29443948b308e5b28dc3c14497852e125a028c05106691c664c88901125d13be46f84ee8e271aa41f2470394a21c8c59946fd95be1fc46f146eb953e24922edca51107e176a301c67d125a08fc36344ef93ca1aea1c6ca4b10160e32227ca5b16ea09fc111425d84ba280a1b6c723048909de313836c83030604301427384ee09cc16c403d886200f202bc40f06e60dd421e84ef09ae170422780568d7f07fc21946a78f561e2234dc83514b907062c981ab03821b12343c8570a8a17bc566467b8e1a1c4c5738a4880f3080c03c466d907614fc18a465d85f62362243c9fb1375051e33e895f1265038e59c88c481bf0e3c2fb405780ae206436880df01c6051a030c08500c1078613f81e0843f2ce41bf8785118a26b44638486828f01d40a3821e819727ec065465b9492147c51746478f2a2e7c3c144878f3a1e442b0899111f22ce44c28a63134e27bc5be439989160e62067c487019d07860f082b08c7f043c5b84637882e3012305c6cb024a1da2301c17f059117864808a708b071784582859e8afb188c3c145539996102a2a5c80d156d091e521861f048d14de01f83f901d506ce0d981068a672bd45d745099b2e18aa265c48d091612ae59586be846f292450486970a6e28744a481e9046d1276206896289331ebc14387888927268c1718b6a854f0a9c59d4471949a35d433a8a3888b32e8c305442d8f5e1162153c7db0cd508de4a982a7046e0b6a1e7c42d079d11663cb8c0286370c6c410444f93f6134c307874510d111260fd8a92824304845f7444393f617c42a541b5927a06d443c428b9bc60a2a213c99912b224da212c0bb0c490fee3d48d8087af00e40d4432b83f610f42e084bd06550f2e5518b6a840f081c2d8428f851e14221e2cb950e190f0e56a85328777281c260804486bb1aa4312432f904220944a9432d8bde2c8218dc5ef113a21ea048c17b012105566ba8a4d1ad605546be8d5f0cea0ca2065c2d3104a19e44974037819600da18ac6290c4e2a0c41282e58fb2294a16fca4b05e221fa156c50f13ce13e213dc697054d09c6212844e84df1c5c3d7878a84b317a44384247948623842c785f4848322f4560804484032b0427c41f385d218920e3c34b0ccd04d66cb860882470d9c1f88c1e811f12f41f5404586ce154a01bc037135e23e434e4037806e2914525803f07f201140478a4c808b293401b8045024600dc52589af12c627240e2412394960fe452282e9094212ac091849914920cfc1a08b75048102c6286808b0445023e4d7895b063500f628a8702806f0114521808f016224044d78045149a2914525895b093212ac52189e714e2292428f81c90e9604d401b8449049500de5268045148602c452589e7120229c452484ab093226bc522895b039204d43a5851f0496056c01b8045149a290c3a580b113ce24045388a490a3e292c5228a77082e0ba431f81c909561264354803d02522dd4138408f946a26bc047413584b2094c2c1403d935e258c55689011026204429c8aa90f6a00f4164805505222fc2096c9050e4a19cc343866c816302c42258044816329346b08c4917661a0c5218045006e0e141c1800b148a12bc62d86670bb232943d88cd70a9202c40968a490a3e1264255874b048e0a4c22c83ca8163335c5258675093212ac7548d610cde39ec64b874b048e327c6e288bd1976196c6d78e3f13fa11943e0856b0f8e02c46f78b0d038e15f40f986b11ad22e143048dd11bce2ca42098a1915be378c6e68db90652))))) (q (q (q (ReplayFast.packedGroup 6 0x7ae10981eb0e191eee5a487e506391e9e0b3816d094a20fc439474f94960bac5ea43b3876631bc1c183851892311c54d8c708c5b030431641d585d20752153c8e1054d0c5641d8314818f031c526426b93f609aa2cdc2fb0b3514de47e87ba8a4723a4291403d807a2942204c53714850e661758398851f10241474045808a2942120c24114a110b638b842c830726d40c140fd81fa2942179c50d05e503260648a508de3122c4ad46b3907a1bc22b4c83f0e9d13de528856909ed167e52886b315f6167a1b7c9db14a102061b78080878729241e1871481ab269406a41058316041217ec2fd11e901263d3804886030c045a8410d908204323ffcb3714a11de62a382f102451a1e00e801903e115f6011801f03e112c601f87fe87b7208416d87e914d901b653b84bb149201b42c34217900629120e7c57d14a1044e45f88b3039e204c408821707aa0f6c06080bb14861e6c089812f03fa14e445e84f90a1e02dc25842179022204c10b8539022602ec52144c193de27d452e422b935e260210bca5110ea21ea0e7c86914a2073c43a887a839f21a4528886303fa0f6c1ea84f70982073c45c88b30182204c40889c9167208ac524821707d626bc5d28af1132221943438779099921ee4c8860a90eb10f421d86a88f831f840214087810e1f02434c863039e1cc459c46878ef202ec3438a4290cb1e143cd80bb1485218e05d811314852186235885f949a0ce453c833a845f293417f8399161108ae115822e8d0b294449188bc8ce71a143398912906f1c8c5b2425584aa075c0b9483582de05ac4d78b76906305e4522482d85821aa20eeca4d05f6129c0ee4829882e016414846b7959e1ada412c48b090520660fd8b7504491c4e20b871290171e1457187808cb7196c4be47f79322263c522803f14950cce52684af00b20ccc5b447f192022fea397ca450f3616da103ca5110a21cbc5808a208103020410347db88d6039c044c089122d1f5e4c7897a8f8b260c3518b148f83316c5228c470d4624aa0aac15511191ef645088a514b9182e47c860a8f771f5c52947ab949216d416c85a100d2092a308c75b0c2103ae521803b022203aa3cfc723149d17fe14b863e86bf29dc2ff435b8062293202fc65100bd035e12a825701ae0d6c1af82d889ff292c245801900362f621ebc3d705b104ee355813a828f05440a343bf891a13fa133c48f1491097e1df825f04ce296a39dc8510fed1b4e31180c1142a290a34dc7ad0f661572336c27d0449197614185b500c2050c2d0426984d229420ddc2870f2a1e5c3298a44837306ec0dc833086672abc199465b960625ea305c9af1301180e64f872b1976219226dca430be6233c26d45fd81820f722dec8e3168d166e17f82e917ea292a2c2c3f5084914b64c8897a89ff29140ed8039152909460f281eb109906de1288e668133026454441b3836e06ca1ffca4311c213fa116ca4d06662ad419c422987fe274a0fcca510a5a167a0f8c1f1148a1a8a081c22d0452040a0adca49059207e40ad824e8afb1ca4357457583fa1c8c48b457394a221442fc455994a2281c4a245238f42278c4c9451185f609e2277cbc914862f7408b819c89cf325c5248cad0af620a2266c8cd158d12ee00c801b003a161a217c1fd0f01103e5d1857505a510062cb86c486f72174245848080630bec01842d79496267c25542698a3e14920f3c8310d3507864738c1e8383151c32e414f820e11f40a7876883030cd40a7c0a90661044e3cd857c820b1fb41984101897a18da067c7df179500c601885da816f264447c834c80af15ac3e340318a8e00c2029c729048901264ce81d88063033c0298a430f36015c05b8031082e1da41a28347067e044c4c8891114920a5c02c81fb0b6a079c41d8a43119e0d3437285930356229c32586610092023408282d90136156c08084cd030221a2089c0cf14920a5c02b8053148602dc01888cf082e1da419f834500b22eec3f6834710761e6c4c883990382044c177834d0ab211ac2c68049029e20920c0c1450441053e2f48acc8063015c0a7843d087600c20a7c05700a6290c05b80cf149207ec3cd84a713220e640e08059082e0a5c0ee85670fda0d141a3833f0b6a196c0a78417094e07743f68a43073226440fd8375107e0ab41bb83e70982239c3c188f90e76163423c8677042e0dec5c186d2829f044c47c834c822729240fd85b5094a1b9417182d90ab614442608a7e819f151c067403180b218dc20b86a90ace103c25e83e1062200c2067c05700a6290c05b879b019e2b9c3c140cf80a6290c3cd80570f0a02de25380c10c46016420b83550ace0f842078373061e0c442cd848080a7015c06780b700a629240c58059052e2a043b4809703c1014e05b8a4900ae014c1958547016e292414b80590226026c20b8a80822702dc02b8a49038a20ec0a7889f052e07ec02c84a7082e02ec39f8181020e22242738481022613042e780090801033e29d80ce83c3292414b81fb03c1087e33b88ff125d07861a18345067e11ac2da855b0a2e1474501811503c1053e5248297038a016408084ed021e025c0c58104820329240fd84a70b7902de05b8057020201640c58bbb0fda23e460740b780ae0714080814f00b2062c5dd84a70b0a151c05b414f916e19b2080c10100ae071441d8a0f0a7e) (q (ReplayFast.packedGroup 6 0x15ec651861d19ae1edc65c8a4b1ac20bb42a48ccf0cea1f143e189fd056615ac35887c7099e259c2388b0d1b7218247298dcd1ba229dc6f48de316522b7c2098e470fce398473987610a9e09c4425875f1cde1d743ac874d148e139c04381cd80ca01420cbc2450e621ccc52681cd0a8e16c4163819702be00043f5885d05ae1c6c525813b09161b1425842d7939e1cc43998547081e256c525419781820b4c5418197031a071417d84171496263c35284aa858f273c3988733149a07342a380c1148a0b5c4e2877f0efa29340e68547140e03043f5841d0e160b1c175871b14951c2e50381cd0a8e29343be877f138a10743988733018223cc38542d785a62a0c0cb82c7038a0bec20b8a4b0d4a0b5a385c15f148a1b164d78b39103910763f58a4511f600c406787d914c6257c20e86f70d3b1b140cc847e88431a4c2104689911e21da334c5b51149002614d800885731eb415c4657831622ec32b42d794960b5c4e080fa8caf0fe417883e0896705ec5c9892a883b20fc16d84a50f4e079444641cd839a293214ec29d083a12ca18ac1ff1371073632b890b0182073448586570cd225b44c78a4b038a0c520e6c97b05fe074c57f81c5082e292c1f28ba304520fd40e680fa8cd31a744bc8a4b15fe071232bc16502722462275c6950cad0f961f284eb07c112fe17884be8b630054006892300fe19a41b985b085cb20fc17289188133016404c466980a629221ecc3d91495196649f89388ac72b2456e86690c39107e2b1841f1ce11846308884a8c930514046874312490b7e4fd8658847f1f943f082de829704fc0a5843d0dad08e646e8a508343292c2ca81a10c9106d65258ba30d11027611c823f0c0d011e11d81b4805700ac023809c8deb216452845038a1a151c21885028d0f2c4c6ba874686c70fe421242c58d0e1c441b142bf8fca0b3a15ec163026e0584541871485730b1415f82bd05721bd45be870a86272564189442793ce109a154c43d055126b63118ad89357290c31185f4934b267c1a6499d9422281c27b476b81821e0212dc76b04b629224ccc7e50e9d259e6ba89668e07294441f870293270dd441f84f893170bfc0914451887a10ec354444b8896114246ec43111b925d66ba8a4d0f7e1f0c3b7846492cf1ea44b3445188a20cc24b3cd8113d5171e524851f0b8d06260c481a492cb050c452495d966a292a4adc3f905d22efa471ca4d082e238a079c10f01e502a652681dd05f6105c02c80a90acd254e525803f09160fe417880ac92a3316c3518912929f180c4fe430d9486188c186494b900e14da1f1c22907c5251627e8ac30a4902d600c802101691d46043873487ff292c52185990f361d441ff8ba28abf229c5258605074617121a8c9af1309079e2b0855e800f079c00383508c9f1a6432786e68e0f1fac3834943948a163436247bd8f7a376235fc4390d7d24de1fa83de8f7f1efc6ba8d808ccf2ecc33349358a7a150c52d464181261902499c059082e2a023c3c6230f0d18164d78604925b29ec358492b86061952494c83b1561244e63289828ce704e40b081650e6219ca434c8790b7a21a2486c2fb05d2292c485869e861b0c34521440d881a2c3a47eccb9199d23d640487d68f9b263c3e648e991f226bc4a945c385f6170a384c7110e1111a64d7846891cf26444c048df932226021d1c2ff05d6258a152c7e9054a2f0c1d147cd8fee268446f8a4a8d5f1abc52844719aea1ea46c087bf13d615ac3048dd10f9a2c343f18de71652104c72f8e730ec2153c138884b0ebe39bc72d8e4715be378c2388dcc8aa32684245898089ff292c2a8848b09fe235416c48e3949a0b345b441d98f42076235ec6bd14890dfe4d7837e91bf2fdc46b48dd94a2147c27b45138a262c9a047c08f14a1055e0ab88268793128c1e4485385a616044294051949a11ac25780510ffd0bd611182270a1e0bd2059c0b314950f2628e83c88b870bfc17485c2896712cc1e448d99496050c5744323867e0c8a46bc9a10fee0c7235dc98d0f42235c4f186ba919b26a44c389808ab3294439885588ae729443998572919324dc56d893288e335a423848c78d021b1a462c809131e196a45fc2c30941167e2cf8a5088e311c46dc47bd8f7a376a45bc9af183506c603581b090c329341748860915b26bc4bc46bd8b321af2442c80d0ee3163c59a45c38b86292a1a7c813069d15c6218888480ef31c46378cc1198601dc3b88570914f292c24582eb0b890c8e161832290fb1e5c5cf87828e2b1ebc43e44b1896229122f3c02100462934175846b0596127c19b41e98e2a07a432b45e591f22a62146c16b02ce29144cd828d0bce290c2cb85e48d67243435948958bf6227444a48a583f61682384c709187207c2450c90b135e2602448c1fd0e460faa40ec5f71039167e480859e910b122c442485390a614da444ca490a6a17ec50786971286252416d88210fd2255a442c2eb1395167e4f4859e90ff0bc41bd4823860a208a43dc43d097921d652588cb095521a6439866b011a03a23ffc9f905b10e66018839914891abe50387ff15ca1aba432c54705f6161236fca0b0dbd0806528820109f91b7e41f89010dbd218e3d7878a8af306ac51d8a3084a321e412885788b0b0d9c2c246b794961adc36e4803979e292a043cbb3010d084e50b8a3d1489) (ReplayFast.packedGroup 6 0xa5c05d858b149a02a420b80590ed2129c0158829028d162e17d8a4c85bf29140188a4c80bb01742a3819e840f22742f8844305be210c1f1405d949a00c4522823f094e0bec524820713f602ec20b805d141e1cfc387870314961a943b4898f16be245433c81250dca1b2c2c58479115e17ac207470390060e6421e81d4840f2944505870280bb0bec1fa805d0b0a081a3c7c2e915d51c2652583f1117d0cf6183833c8a3b290c46789aa853b150c28e829c87ef1c245e8428f89120a3a12ec25d08d50f9e1fb853d07cd09ee4d7827a8b631e942d8466197de19845f642178286085a353c78f0d4d1ff6150862f0c59096e661825b19811d9e01180210ff505a60b381690ff91d7e0b781710ff9167e00c801b0ff5067e52887230b3d06660cf81990d950ed65948ea9076913363cc898d09990c4e4d3898706251c3e52487170bf61d9c38744f79222240427b43df8ebe0f7a40fc09309792076410846883d307a416d46878d0e36e2362cc650d89125e656849714911ea60a382d888a723c430d408f94a210c42a3808e856f0adc229464b865216c2065c7e10195021e20b808688330b9c38941e186aa07820a4c51b08320522255c3f105d20d721fdc3fb095514de6b4853683c30784325449791e2125a366c8f11635186664f86188d6b0bbc3fd45378a6e1ea2186c03f179e0c3230bc8ff163918264ee8a5082bf209452541398272057c30b429191f61ad20d8c143036100ae148802a89e72924656857b14bd12ae09a89df0c11125e65a84018af623da133ca450d46335c62384f304ce13ba1e9ca45133e1b0c4cd840105b5040e24b8a4881e3290c1e980f102060104255427984f2325c30145119ad21442126cbbd0499171e02d85c689e7290c08b8bc917ba335c52286a3188e13bc279848f19591b06522899b05b6165c36043e184520f8231ecd6b0c7901a603580690d9920162a383de86470c8c525480380620bf452240638426221c564806281bf12bc02c841701bd03ee47080fa8fff29140bc848b103d1ff65b58a4b0cea29323fdc9a31499166e3d2859a86cb02f41b247c589aa136432a47bf88e2254462442578d46071c443408984ae0222299cc5b0a651c2638488868f5318243d2cd751af910fe20b843e8f3f289c525470f8e1e1b6433d46bd948a267c35e472d82c2058c399872c802f292c3788482802b293400b801505ee238a3bfc7b50f09176607a85ba8b3b1674401447188e2260c2ec8a9d0ccd1dd61748a4c8ebf0ba45264747910e0d623a1ca110a3e255239ac54711cd1c6e00489f08e23145c28e8a0287170b6c410838a8e1715ec31546c5930627541a546b593ce20fc53046b393f621ca2e3c0590dcd081610285c68c2f28dc3cd86168d6327f44ba46ab894a222a341c4dd0e55178e52686ab0bc60b22339c51f03f6140a327c667110d18c612d86b48c5732ac443461b949232b42bd8619996a154a1a5c34b1306176454e81c68a6708c463285d912a231240e342118fc227ec2998210858f1e9416342d7801613743d8872b05ad0bb611882ec8c13366430445b19b3218622cdcd990c5515d63d487be8a6f1ea46c1446588ca1efa288c4651b05102e666840a89e3333435843b38766328a273c3b319490e0e1c18ca289bb0e0c652400b8706002a109c2130e69133e1098ca088e32ecc341441f97661dd21a5c34b0d0508361fa820c83431ffc526417f8342290a0a5c17f02950d8e1748362855305ec154415982b2193a05ac01f016910764c788d68837235452543e59202237a041c0c301050f364a28a5083ef2424339415783ee055a1cfc8070d650da64cd88c685cb20144278536858f1ec416342d793fa0e7a163c94f073d08c61a587748443335c2a482c70016088411887b11946325c5ee834b162a123a163c38317661dd2159ca49195a15ec47e4279949232ac33888fc846332b4524800b0af61eda110c00b194a1ec20cbcb391309059628e8b74825300c4418402b80560b62041c3690105040e1e98be501d9017617d8bbe80a706644b54009949a00242a3805d032e290c30f80531231017652289911141014e0cb8a430c46002466b85471cf613542748417178e2ecc3ba83830016186c30f84dd17ba37bc6e280c110aa35d40298c5b121a1a7c45688a118ca0f945258d6104921f1411483f10cea32941968daf08361ec43378c970a92180c3e189fd0ad611943e38d811b2e18246e88de71652119c04c8a49195a15ec15986b1099e36e46e68de315be190c71f85ad1322279c4b48e470fce3124438805d1cc218c47398bef0ec2107c56b40998f5e2472029c05910aa000420b859b12960f94525822907e2024c12289e700a61f644388a49011a026442281030ae9021e17483cc801300244af81971486186c30f84dd140e279c48c82e50fd61f6411d893112da08c44ab40098b5a38fc0cb8a430c46105c5e38bb30eea0e0c005861b0c3e13745ee8def1b8a281c0608087032e290c31184170c3e186c50380c1107e144417d83e506aa279c38084f109ca13645b984f506e625a459d82fb082e1c044f385690bc22d3c1728a4902ca1ff43ec897100121fec5258871028a04a41fb808d04422dd4397849506f5021e73d859b04f215941aa8daf0f3e139427a866f13ce014c48c8c9712d235d45248cad0b46))) (q (ReplayFast.packedGroup 6 0x1f844c78417008e0bfc059837506e20cb40b284310122023c5c987d30d520154368823b138e1b720b2c69f1495011e003802f148600f404e8a4b11c21f844c7820106ea011c2878b9112fd03ee48887650fa6131412c40b38a4e0fac06180c5101d027652588e10fc2240429180fb13ce20fc2f4887911360274403880d174614e45a781f71552281419387ad0b2a0e741ec409d94961f844c78046807b2934525802f000e147c27b83670a06112421b843911ea083a003ca4d14860ffc0178a4902ca0e44003801502e9001e52487af14860ffc01781650722292c0868007148629245258807101a2b443a0400792fe292c4c780b30b1e1f8435b88e111821d9420b843105f600f40bb837517260cb44e580470912143c4f784fb0a3602744fa89b3000e0bec24f84170a560cdc02a845b04ee12f204ec98f0546027434542a3938e0b6c2e382a30d26103a0bbca4b0fc2263c15682ae82eb1afc525898f021a1d940bb80b3040216741b984bd05ee05d43714177821a1aa402c8417149623843f082ff10122e8c0808bbd025a05dc371832d0b3a0e4a100ca4b0fc2263c100850f055f08ec15787768727271c1ec43918e521b7a0b2ca43005e090404c8a48818f22741e5402f949a00bc52588f9131e0b7a017c02f1b5e1dc42288cd702ca00c471f8c491abe107c64b829f07060acc31a89fd08ca15ac3378a490af632b42388c9f196a23dc29b87c9149616b47298b551bde2c346e287e3121e2ca45eb8e730e060e4c7238ae11b9a031c6dc416588a2335c525802f0ee2357c5aa8def1b8a2f742d68e530cde36bc20f8c9707060acc4fe8a490af632b43d28c9f196a23dc29b890f053e18d4232856b0f8e2ca423387e30d6a36e46e68ae114e639cc38183931c7e391a017cd5f178e107c64b829f07061144159863507fe29240b28cd713fa11941dd8771195a23e45258a4316aa26bc45b88350b8618740178cb5193e2f74176416588a229243b88d5f083e325c14f8383056618d465683ff14961e945aa89af193e170c30d8cb508ca00be1b383b71bde3714022850d0af616b47298d5f082e00bc60f8e7b19ae0fcc6ba88f7176a35a471f859b1afa0ed42d883910652245c55c81648ee3292c52188e1073e221448c445191f2292c34f8a0f0ee223e417d84a70e7e2cfa017c8bd08a200ba3b8c4170522290c4d787af0d2e171c3d7891f135e170c47c8a4b0d3e303c45b83210fda0cc423788bd0fc2238425285ef065a21bc28789928dbb167436540fb907e03ea1dac66f07690abe52588e10fc2263c46086dd094a0abc542886e8ecb292c4708903120a0b4c5d187708a3326bc60d43ff9496290c52285190cee0ffa1e5c5ef10dd0e4e72985ad07250f0e03e82c884b71afc40f421394920b4c56886910785031e6ba8d5f04b635a46be8bdd192e2f1c06383cb1592084a1e5cc97178e11c464f8cb51abe292c5268a430eca0ca4109875f079519b617480930201094e129866c8ecb35d42788989018d1c2e3cd8ac484b7325c5ee834b193e32d45e3825b11ee13c40028c3b15ba084a37fca4316de00b2332cba30cb5096e1a58c9f178e290c65a88f709e2096c332466383fa07ec2fc42ab882e1e3a11bca490e5229243d78236853f0e0c2b6402997de2fb430e86630051047e0e1870b02690426084811f05b1046e14f82ab1299042608d81088743325c5e38a430dfe15cc3af82ef154e0e8235acd691aea35f435a43cb879605b430e4573992e1bfc3b3859f0ff630ec2b9464f98b6193a031cc5b148a312433380628d6b325c5e38a430652031c3af87510c3a2b2435a4573959227322acc90b0ae622b42ac8b388e8f15dc456459b8a12166c33a89d88e17325c3b3859f0ebe30ec3b28746835b06b416d4063910e270c03141e9928207a2205c5530e16102a327ca45188e1a8c32742a7894a0a9a031cbc71486018c44347cb949215ec6568c97178e290c2798bd100c7249c109806302de187233cce490cf11efe4c889848f6f26444c047b18b5a104a332c61d04250ebe17883ae8053199401447a5883e1efa3b9ca4b007e2afa3b0c4e70e551abe528885112161aba353cbd71cf61a9a1c5c68113220e2a3adc9910c151c3e73d876084c7098c12e47038c42133c38147078e9a118a21fc0bb087d1c0e1fd827082d337340b487dc85db0d2c4ea82ec876b1f1c4878b0d07691a9e2698e7304e21d841fd46599c8e19621bcc63b1bca0de2231cde308c51a963ad8e708c87190c3f346798c863982209c4130fcd19662098e608c2f374c6f445f19ba21f2a2c5cdd11bd1002e00587b68adb002c3d8454b9d4e1dca29dcea71799134e75487f2899f3aa43b943fb9d522f321b4c70705a50d963ca83688553004c1b2428f8e2e1a9a0a4c5430291037e17480de851314ec14741398272290a102c2051491052e0ff814a84ef07fc15441c387f629320b0c471099d00ae0158289149a05845258277033e0a5c0e2893311862044409809b173e15b459c855482c327ec47c898f073e1f84404880d173e070c0b086790c2e19642a542ed85da260a0e1c1c3033d0b7e4d78980851300ac4b189ae84ef2924144819f05be293413b81c285bf00ac47c88ac84ef09dc59c41c385fe0714525880d174611e42f584d3028f070c57c405d8ad61f22015c2df00ba) (q (ReplayFast.packedGroup 6 0x106c59785b504fa2a345c583cb0a721674293804480df018c00383f100522934174850d149207ec47c850905be29144d080890392171420d8b2f05b216d413e8917072e0e24192834106861c4404389350a5201bc12540878726001a031c17f135e23e403188e71489018e043866f1b5e23e445688131022246471f8bdd000e00a45268675149215ec20f8c9707060acc65687a511a6154c6b08d75176a0a7c220846518b61d6c6248667023e0f7c031835913121f740f7842b0b5a335c3e58a470eaa0a2c12784631b8a1d32043cc5b005223e44d780870e6a31243338cd71bde19bc6b08bdd0f96291c6d780070052293433a8a490af6325c65687a511a6335c47b8d7513121f743aa8ae1083e0e0c15985530a220a7c220846504d60f7c0f78b290f9e0ffc3ac8dc50e99021e0038029149a37bc3378a491b5e15ec20f8c9707060acc65687a511a6154c14f84411ac2119433a85ad1c7e021c71f8def0cde36bc0148a490af6107c64b8383056632b43d288d30aa60a7c2208d6108ca001c5268675135e316c1f28c490cce35d45da811f07be2c3466b88f713121f740f78b291b8a373457083ff0eb21d345238bdd0f95021e66b88f70a2209ac1ef8b0d1b8a243c5948413081e09c41fd844d0cb22b846e687dd1aea2622014ca43005223e406988ac8053067c003818f005203040438a4c8053290c0148797158900a60c78007005203040438a4c8053290c47c8029148a091c296802d10fa092439e85e480532f740038a4d0cea290c3cb88f91aea2f1c20f853119ae1e0c38f872105ce35842a487c3031e292410d82d7040a0a5c04b880b03be38fc6f789af04d222dc16f87b30db231244c68af108e200a42298407176a125c4c480f885cf263c33242d78e4600243c14269935e001c47c873513161832102ca43000e063c5268bdd010e03043cb87d10e421c7c3bf874b0e3619d466b841f0f4a1a0c4fe82d7135e37bc47c84590a1235846248d7512ea0c6c5da8989012e38fc07cce530b5a37142674097810e031406183930a7a150c20b82e914920d9c1f882e70a3e203c38980f904d20814282809701fe097429542b78026030c32041d3948615145888560831f290c3cb81d30c3e1e143c182a30f6626bc521861f0f2e02cc4b18987131a063c2ae85f50356236c2a28a29056e1cdc3dc405380a60bdc3764531995a29242bd800a8197107c3d2868313fa0b5c2ba84650636032c6b041d38aaa293420b800705d211e447c8007148622b416f8987131a14c406084b903a514c62f9879703361e143ec869b0d65134e71f805d09a514662de8c1e83a7290c2f98555146e074c0f1426391f22a92127c4130cb214620a8ca4908d60544131824e8a4f1c4424145239ca6146a269cb0d09a5146e71f85ad08262f5c28cc40f089a144e1fd83ce886738fc2d6843287ff19e471f85ad0f620ffa284c9af11f21eda18dcc5b0cce1e9424b89270635133e32583f3161a1f8c33784ce8637316c5e386670f4a32b4521892d092e0c6c0b043ff889a10dc1ff44dd8c7a1a1a201c6590805134e4878b291c7e16b42694453883e08ec26e872b195a101c0b0807788a601dc2a9443392e639bc21944919136225c547883888671fbc2488508853337bc14c8a7281af16d406b8be687ff0ffc7378433079d142621983ff079d140e737848889ef1b3420541f795a207da269c7e30d4d133e487840f165213161e78bd7080711341fd428588060a1428942a9801a0aa225dc53304621b12257ce750a9512b673a84ce892339d438744899cea188222dce73099d1146739854e889b39cc38744399c92396a21bce470eb910ce73d8866881f39ec26943ff9cf619321f9c5090be10fae2b585f087bf14243e44329865236ea0f0c1e114850f661fc83de84ab213412a418591f206121e5c5a116f50ede24f8518876b15645284149895a05221c9c4171235089642e857081cf039c3ed814304490e4641d8bbc83c727ec0f1431188620e62187ca43119e20ec311812f064d085e52682e9082e01642198015012614ac1648713140601f4188830f04fa085c028434f8b1216941a7436f9026233c59c85e90bb10cf6522879b0b6e1b0c19341f783ee0b4a199c41705d219b460f84af00b21244166833c865b20fc48089e714e10c6e2be856285ef068c2984139948617cc438813918850bb63ec86b2855f2f743a842a38f5a1e4c3c241cd94ee07320cbc987032d057638482d882b72924526841702ba024c00a833302b61134422415b949212ec526809301be00542da815a832f26a40cb426b9aea070a12cc05b0209040e08182c884ab1eec4394247948a1e8c58f423b85da1e92107c7ff05b1080671f85ad0c2107e63f6885e800f290c003874b02fd07de34885ae830b263c1a8402f82a200ba0bfca51140e23ec4f3883f06dd001e0038a511202279c41f8a0706dd05860b08cb482ef294438e89e901b207e2065c8a91891001e5258007048e290c3cb8a4b0fc227ec52188e10be6263c1cf817f11f223240658841063505d64af826a82cb141428b83cc81f71ebc3c340b391f20b7a003c0071496263c47c854705bd0276406897a808f1f5c3a085a3143d00f60c28616805f050c12a4007949a290c525803d11c21f84003802f01f600bc0038a4307fe00f404e8a4b11c2) (ReplayFast.packedGroup 6 0x25d402b8d750a862af452281c9005e293402c8291082e19d46f788f914861d2c34f8d61003e2914003844b01fa085a00fce530139005601e8015148a00bc1488a4d082e007c028403d805e23e452189af0f5e25244758a0f021a011429f860d032a07dc23c8265007901160178a0f002a0bbc4d787af129216ac5268bc7083e00a464b83830f4a180c62d82911b5e001c33a857d11f216b414f8a431892199c366840b088237146ba897500ae335c031806f0052325c5e387a5002a15f462d8c490cce335c0318daf05de26bc01787af129216ac6e2841f0706180c366840b053e11044ba80571aea293434b85c70522105c00386750b5a290c29583470dca05bc30e8bdd008901be41a861d17ba011200fc00704b6307c1f686bf02a605240e480930286007c011880107ba0adc354880f06ee1454222845508ba05cc15d826d062e0c1c2644015802a290c017862311f21d1a031c6cd0111005600a8508807b1d1440e401580de29440038015148a00f40e481230a86293420b80470052143401788f9000e290c3a58c0f0fb607e2023c36707e21afc20c403d949a01bc5288007002a048c522803d0586018a00acdc51b5e19bc20f8029192e0e0c62484710c0629140378a51012e335c4fe82c712ea015c6ba8a4d082e001c33a802f1bde23e42d68a430e96011c6b08bb5026a243c594846701ae2af400a8e530fc6103c71f84c481af29446f7800701ae394c2694051805e23e40038c0f0fda1cfc42f81b9037a074460f8375006e0c2c18481a8802b024c35f80150786014206bc25b0d7e0cca04bca4d082e00bc47c8007135e1a5c3d785c7012e37146d7866f000e293433a806f1aea2f1c6248471083e00a464b838319ae0b1c3e18057005e1ebc48f89af0d2e171c62d8667082e16b4295834708d60b8c56486e5124e1b340448bdd0089025e607809706410226200808880c700bc3d7891f135e1a5c3738a0f11f2001c52189790e82065451589d70b0e1fac031409d8052325c6248471083e0e0c30189fd0b5a2ed409a890f1652119c3f1840f079e0fec2268e3f17ad025e3f682e30b51022631584f080df00bc41f89e70bc1011620f8c97070608ec30189fd1bde01140ce882a808b070c4878b2908ce1f746e68ae1008901963b3859f187500f62a18007005207241f8850d11f2290c3a5869f0079018e2118468807b1f6c250402f805e264447c822a805f2934031802900de29442868a4903f6291401e829711f2001c0e4841705d201940a1855b135e094c017871103f101960038a4d05d2105c01e8a4500c62924014805900ca01bc52881fb0a1a022447c846b066a26bc25a870905b2157a037c065076a29140148a4900ca214433180630a1a0224526803d000e0fc417481c9053a0d9c037851709c6137c0ab835d0582231404b406f800e29341748417007a0164524806510a2198c14b806311f2156c0a88335135e12d4037815c812f128446c825314050196032899111f208aa032c06511f21a7a032c06502fd01be00382e900c61bc42e240659ac200a4524857b083e325c1c182b3195a312423888d30aa6291401e8cd711ee144400380630a1a024c041829f088211946f785ad00ca18247298dc5149a35d433a89891c7e133a032c02900c614345248a4503f6022401e8297000e29341c9806509be156a032c36707e20aac174839308d613a42508157105900be52481fb005d018e0bf8063118a36bc0038029007a018c337841f192e0e0c159829f195a29242bd806f088225d46e2805719ae035c729839f1bde35d44c788f90b5a025c04e891911a623dc0e1890f1652119c3f1840f079e0fec2268e3f17ad018e2ed800700c6293433a8daf005229242bd841f192e0e0c1598cad012e234c2a98d611aea2ed409a8dc50cde243c14f863508ca0fac01e8cd711ee26243ee8dcd0516119c03280d71ca6146a06bca49052e29340fd851f01be01b2032c8f913ce1cec3988733167225e44d7406382fe107c0148c9707060acc14f8d610c6a36bc524857b195a16b4003866f00ca01bc2328cd7149a19d46ba8bb5026a017404b88d311ee371403140a58e6a291204bc47118921422017c55b005e25843a1406f99ae27f2032ca4903f600f4003883f140e0a5c52682e900b2105c14e806f09d2137c29e80650ab6073443081510fda0cd44d783e51706291401b86990126055c052810280df36bc3378d611b8a001c5268675083e00a464b838305660a7c31a8d750f86015c20b8a49007a0a5c6f7857b195a23e44d787b7148a312466b82b702b611c44fe8e5311a62ed447b81351312243c3ee8b291b9a119c5708a730865018e6f78bb5026a243c5948467102e0116321840f079e38fc201403d91f21a7c0bf806f005229340318a430c461d6c5228007135e0e8c47c86050b8a01140438a490af6107c64b8383056632b43d288d30aa635846ba8bb518b6312433381fb0a1a0224305898d119a22b44088813053e1104232867507e222cc0e484170a860a8c20d8cd717ba035c3de8b2f03e223dc3e583a104fa2a345c5898906520f2c29c864b007a37142ce83f31b9a120c145871108ce0d7c29140458052292403780630eb629145268007135e0e8c47c8605115a20444098044810f23bc0c14045800e0a142e28a430c4614340fd83f11166)))) (q (q (ReplayFast.packedGroup 6 0x25cc5708dcd02ba2f445ee875081cf29245078c0f0d2e1ebc3f68435123e171c06583310672307c183802680fb20ec52188cf01960f6c03e8326819720ec52188cf02da05bc0d64093949a005400382f107e2143431280c50186170423686850a02284416082cf14921a5c4d78b82811f07f40fd888880fb28444354077802a001c5c98c1880bf005400382f1149a02a420b8031073204a43b48a45087610f404989230d520b2425e81f300fa20040e8404982ae12f2023c015000e290c0608623075d00de5268a4301f617cc3378daf002a059402f85471bde1e5c00382eb178e16b4108855506da27ec6b0804708ae29246568c17006e05b40b7889d0c3a012466b841702c22f746e2824d18b61e9406580e7148203143b0805700ee24b429b890f1652119c0478049178e059402f80fb000e00541758555148600dc3cb8547008e05840b6816f0c3a115c5ee8cd7195a039c49682111ac236bc33a87dd1aea2622047c08f0cde37bc6e68ae10fc60a6406c8e3f12e5012607d8037113a290c003801505d6059402f85470aaa011c2f98797148a091c0ba82ed033500de5218007002a0bac0b2805f0a8e03ec2aa80470f2e115c52481090f0605ec0af816500be03ec0848a43000e005417585470aaa011c3cb817b006e290c003801505d6059402f854701f61554023879702121e143d98783091623e44fd82110be61a044c8804902ea215c4b4813912720d942de8998806f105c3c287b30f5a305c47c89af13f617cc45b8173025e16f447284b9183e074c06280c306ea0dc45c98af1097a0dec01b86990dae1f9453e415f82be15c20bdc0150a8e10ec21e810082c3105c00a8547000e0e6404982b70b81042647c89fb14861e5c52285d70e5e0e2a023c35506ea105c02340fb802a059402f8779000d01be5eb806e80bf059400a854700be290c311801502ca1e5c60b8837000e0bac1b383f10c4a031406185c11179017e521805f0bda2274467883b0b75023e729857102f6023a02fca43030a03ec52487970c46136c0b080070be60c3428e883b119e005424582eb042227ec243830f00be1d3c3c282ef067e0ef43da83c70211061600a81650a8e290c311879702c200544f8842d149205943a58239135e001c17588f918360d9c1f88625031e030c23d885d133a00040c283da831f290c3118797002a05944f8874b000e0bac1b383f10c4a3034061850d165906161a7819a82c305845224177802a1de40034101800e0054175863702022e4c6064175800e00541758a4306ea11e42c681e082e727ec0b28007002a0bac52182db094a25a43ef8375175505a61b384aa82cb29442b4415f972622420a8c29b079105266ba81c2823f00a45aa411d8a82128c3ab410398b6052204fca97034901be22d8973013d00a60378103149a292c0e2802b135e00a452482bd0e2e1fd42bf87af1111040e528872310b217e2014ca4b149a07145268029020626bc526806f149610142aa88f90c160e8c4b189b7083a204457f8381173e06ec3c1402980de293408e855510b62a0c40587b506020dc44a983d5172610fc25e887b102a18fc014411d948a29345258161038903d647c881c81b3116c04fc503013d034e71f85ad023d01c61458dc51b9901be5258a4d00de0fe41748af880df01bc52487170fea0af40388a51073605da038c06f1492292c2478a45007e1c5c24c87af051e1fd415e87890f32034c03887170f5e1dac06c89fb093a17dc58380f513661f64248886880e301bc52487af10161c5c3c48a4d149610140dd83970f9a01c2069ca4b01022932037ca4b00de0fe452682e915f101be069806f149a040e525811d10161eb40a8803f020505463ad8a448207021c41d89af0c1627ec2aa88f9099a258c1d189a10922040c59c411d9566230c45640d38d5e292c0408a4c813f0fec1e740818a8e0d8a037ca4b080a293403789af013e182c2aa88f912c61f344db88110101027e037875b1489020654180d3072e2e7c08e865280df293452582eb02ca00fc0af8343068226541cb8387072a0b042028301037601bc52880810512205459681510a821dcc08a825f05260a0404f416582c22912037c7230e3601ba0b0c55502c1027e525848b0b72097404f416186fe04dc0b186270c8d057641584dd0ede1f720adc44304c1054e483877a82a305945284149948a311c12b412385b6266c34e411f92e6116c281851280e318a4313840c8077044401d834500e1040e2f5825481fb36bc29b89891b5e243c2c581690b5503e60e3806281af035c52240e78f4a316c5208161138619fa06fc8f902e9035e2cb8752813b130c44940978cde07ba037ca51108e160a032cba3030901462e38330808f17cc0608a370e02078a022c7670ebe01941fb403d91ee0b14031402f8d2e001c00a8a4d05d6069c21a4029827a0b6200fc4bb09cd005600a800705d2293200ac02f0c0200bc47c8a43002a188c3a34015800e00a45218a4d002a00bc1b382ab0182048c3858a45003e011c2a1841707ce143447c874b181e17743f680e710bd007e0178a0f1486001c526801506ce0aac06081230e1629142a1841707ce00a428688f9135e1a5c3d7874b115a1d042e385dd1456039c29540158a1236bc3378dc5005200f40038cd7083e325c1c18c4908e2180c4fe82c7002a) (q (ReplayFast.packedGroup 6 0x291462386a3038e13da005c00b0ada19c464b8382805f10240fa86a0805b044401c8283146603bc11489f6804f01045228283013e2d5a00bc085021e03b2003ca4b148a0c7c23581430d9e06241134001802a001c00080270012005c1b8837309ca13d45268225148a290c04c8015000e1e6c3c285e70f6a01b200bc027001200540008431000e0bc45218a4d01321d2c24f8a490ce60254287883f005e024400b8417005a290c1a78050805b040460f82f9059a0c1c19d4017802a290c013802d01322924000800705e219cc218874b012a143c41f802f012225a4526849f008e091439987311492147c00a8a4d093e26bc00382f10012281c47c8a430d76021c00b8b39032e24a441082db031623b44ff868d0852179c52e824b0aba01b4382845f0f6a08f42544047882e040460f82f9059a0c1c19d402f848a1ccc3988a43148a1cbc05b837f0a320c9a016c001002a001c5268310804f00540008431000e0bc452189af004e00bc1ba837106e600b4526849f044a2914397879b0bae011c3378037002a37146d7841f192e0e0c66b87a5058e180c4fe8a450d46316c623866700c615d402b8a430f36175c4c8872f149a127c4d7800705e223e42d687d31c7e0cf415380af119e35846f78537161a243c5948413009a283c34b87af11261d1412c86e6809b358471f86670cde00dc6e285ad192e13cc26e8dcd15c2196406c84370eb2291c3a640479492283c34b87af11261b9c02d81050e8a03d2017c001002a10c41bb851f14921ebc22e8455000e0bc4526831111d6016c20b8330805b001c00a83111499009e00a80010862001c17883670482009c1bb8203148a115422e881b10fd009e521879b002a00042188047048203240fe88631491000600a800705e2290c02f8a4d005e281c00489af005a1cbc029877902f620fc4f3800106e20dcc03b837b04ee009c34c87e511d22e0c33587eb1102225c48c8183009a16242d28c0b03550006003801500be00b402987791b5e107c01b8c970706335c3d282c70c0627f401788fb135e08dc2bd8a43013232b446988f70aea19bc12287310e6601946b0853700ba29343978def0392105c4a38c5b1ca60bc42d68c1f07ba08a41f680c300021e6c624866709e6137471f8097161a2ca43f18bd7148e1d5457089730a0639bc22883cf04021d646e2874c80030f7460f8007002a1de412287330e62279c41f8a430e5e05ec004874b140e23ec41a88b7013226bc3c288a3025e1eb43d9808d00d2000448c85890b4a15e4370886d0626197c4b881d90d36079c15f866a80d3001c00a817b02a200dc47d8a07148604041bd8277092a009c34c8b75060e299c48b80ff09a216ca029c02d005e0024521834f00a3216c48c402d805e23ec02f89af046e290c3a58a07116e293400a800705e20f6c016848b002e05dc41f89e7094a17bc3358b490fca009c0bd8c1f1726120200bc007006e072400a848b05c626bc1788b550196229c1f88367010613fc312841b04fa031416c85c108921c4425080170582064409e8168805b23ec50388b707b620d40048015000e290c522879b08421cb4016878506fe273c4e287ad0f661de40d688e511b62b4c2b087a711d21f643648943123100be02f802f00a21ebc48f405180be01441b3802f006e2934521872f00ee0b8400a82770d3223e44d78af112b201a44d78a430c46216c467834f05a617a42ea85d900a61e8434d40699bde19843378daf19ae2f1c20f8c9707061e9430189fd058e25d46e280571aea394c2d68a49195a15ec46988f70386243c59484670fc638fc5eb80d912e62b846e6815d055e2f42017c8f900be22dc4d7805106ce0dc41ba8a4d082e005400382f119ae290c01788f9116e0d9c25289af06ea005452188cf01961d2c19385bb10420f6c2878aef0bd22bc4508869309f60dbc1b482dd10f500be03e8a0f181e1a5c13d87af11261fb40d6808f0b8e041425c8339005e11bc2308477004e0304354830b027e1b5c385806880fb37bc01b83670cde36bc5e3841f192e0e0c3d2860313fa0b1c4ba8dc500ae293420b8d751ca6005400382f10b5a2924656857b03f6054446988f70386243c59484670fc601f45e8864f091607240bd8b930b9e22ac0908bdd0ea101f66f7866f1b5e35d472985ad02ba373414c8ae101b238fc4b9405180be293420b8015000e0bc4521809311f226bc073803711f2017c45b80930cde36bc5218a4d002a001c1788355082e335c20f8c9707061e9430189fd058e25d46ba867518b6394c2d6857b03f638fc0288e3f006e15ec47c88b70cde36bc66b8bc7083e325c1c1860313fa0b1c4ba8d751ca616b45218b5510b6233c6b08bb5026a0f7c03e8661128e0d3c4eb8cad11a62f7447b8a41131213cc3ee8a47012e1d54215828b0fc62f5c06984630c7631243cd85930dee264437f86c680a337bc60f83dd045203140618dc50b82015c1bb82ad161a28443f188350c3a031c01b85ad1ca619bc66b841f192e0e0c30189fd058e25d402b8b0d0fc626bc47c8d75000e19d400a8a430fca1f840138d61176a04d44878b2917ae03644b98ae11b9a1f744c488f711a632b460786970f5e1fb402840c7818e03ec3d786ac81f738fc01b866f178e107c64b83830f4a180c4fe8a4d0b5a32b446988f70386243c5948bd701b2) (ReplayFast.packedGroup 6 0xb65228019005900de014820d006d031607480c5095d04de46583e0825f081c014412d82b600a2092c32b0195048e47f8c3682430e442b28a508183030432b411f8b0a032a019c3050065047614d811c821f219406540df81be00a2086c443005100460fd80110b9d04260ae8a4c8203155c01440cb81960052005c00b0a6103fe30182c70d6101a626e80b4800301a41e880bb000103ee47c82f481d303a41e7406981da01a2077c1ff097903b61ba86f4805300a401b40e98a7600441fd40d5802229440408a4c8093004402440d3802203b2037c01100dd033e00880d2818b004425640c380220f32056c0111721028e008850080f700445964075802213ea032c01109f9017e00884f8805f00442924013898e00460088013149624044c7822a8027004c0088015038a2932009c9e700261cea003ca4d05fe00541fc88b313ee001a009c011005e08543998b39002500be017883f018500be008890113ce20fc02f890113ce1b6c5258775005d017e52289910fe20f940a98607102624ec5a7402f9492004401789a1120203144f386db125e1f942508a4b01f20054526807b09b21354212402f8022005405d8a4d00ea279c0088901002a1b6c525803f018a0c743f2892f0e320c7c05680f9050629240fd883f068a01ec2da84d109b213542858507005e279c00a8813102214e402f88cf0c4621c4322878280bf00fc14181f501d211ac4fb8219116206943c0806b0ec500be03283e9082a062c501892901de00bc051805e818b004448089e70db6292c1fc8014816b371433786fa80eb02d403a8a45107e03e40088015011614340a2867701861fc4524881310222bfc37585390f0502d60088075148a26444f3883f1202054c30387f107ca204c49d8b4e80eb03e4008890113ce005441f80c314920d240a286db149610140fd82830a1a02d403a808b018a018452680cf0fca2e5c1748006819f0054525840505d22892062c0f9002224044f38015107e030c5248349028a1b6c52581fb0506143405a82c3149a0054525840505d2236203ac83f01f2004400a808b0a1a01d40fd80c31491004e48588ac802303fc522801100622932008c0ff148a03ec06585470022267c525895b1499004652682fb01fe29144f388fb019e004441f80fb0196151c20b81c5177e07043e28a4b0452177c34784f50fc203542138013052a1a6c32480c481ff2934065801113ce20fc07d854705f6105c0e28bbf03820c043e28a4b0d1e13d425e808d0ad226e2008c0cb10ca2932007c00f00220c1449b40fb8072291407d82450e620dfa07dc13702c6246203dc1fb068a0cfc03d40f9823e00da07ac3010979004e4cf852e801b032c0068013017a12fa078c8f9069903b62e78ba681d7226430940e392420eec3c640d993120112068c6f70de6224a064c11114ad02fe6d7866f0e0d024e31386290bee00e452288c3012501ee2da828312ca0182032c03f07f222d44fb86d28083172c16c40398bb6005e00b8b930081005e03d8017149a27240324017802e01ec41d87af01921e0200bca4d01d620ec03d87250a8e005c5418b170ae2032200bc0d910760c0403d87270e4a02ec1418547007215dc07180d1125223443fc8a4b002e122c01f81d5017e11aa075c8b900ca2d54525406581b20c042a381d500ca039e47c8092817f06c413b403382fa02fc019407b949a010406c811f14920dcc1b88b9303f60a0c21f813b028210f409e89f305b22d544a9404181b229340408b55149500e617d8a4c805b20041418179077e0a0c0bc85d107ad009e41d807b1492036414180bb01ce036441180bb01da29442a3828302f2009c1e084bd10f605044c7822f008203cc52680a9100200c40d7402781da036417280bb00f629245078a51047e29340ee80a905f6105c02c803101021fb44c78567005a050c46580d9047e0a0c0bc82ef03ae06bc01380410d9622e444a8124805b11f4016810d0c2a0b4c568810714ea1a5439c402d931e02a406c823f017603ac41180bb14a2151c141817903b600e4519802d035e01fc287820b165903ae14182d908fa021440480f081cf292c07583f9007e03cc4d680e681d70a0c0bc8a4b12a6122c1fc803f15ee03ac4008bc105b103b603d8a490659039e14181791496039c0a18a5881cf292c4a9820e80f7036452684a7087e02ec0548059052e17fc3d44079817a01ec25e817e809300ac1418a510a8e01e459685c1009101e6528807f06e602f403c822304660f3206cc17f0197151c00040c9941e230c45a895d031a189c52587e1118222ec2fb8893025a0da2063c4a50d120b6a034ca51120201a2061c9e71416030a062ca450d86048a022cc97008902660cc86e903960262020c041007e21d2061c7291379001e4d08006808b1f74022815c815f26441a6409f90420d3413986068013394c2d6800900dd02660d186ca812b20844cd82db0d1a18c2049c99106a1024646583e2811f07ac52483910bf60f12041c6f7033211fa03ec7af11d501de524851f14ed01b6522879b0b6d01a65288a0b039d0136524857b195a325c118838305660132032ca45091612c202fc9a1002a1fc43fb814d148900ae0158036800f26443fb800680a7292c6b0867504421f0a028c34b18b61a8c07c404d86961862023cc9704620e0c299860318b6))) (q (q (ReplayFast.packedGroup 6 0x27343f78060806729243d7842e801b032c0408085038100065268a490196126c0198a45006a00340198a45132e03c4025800d149a292420b8033148a126c011839f0126151c17d8001026e03b424f843100b2024c16e871480b312f407782e10b020b4c424824300b61294198807704a2117402f4035806a0204042404b949200cc522849b00960b7402c839f001901661698ad10245012e52680cb038a151c00682fb1492000420b8137006600845228997004612f4170839f148a126c52486970f5e0b4c2c8804b00b623aa025c0f10fc2023c5094033949a127c01082fb1492032c01c84b700b600cc01a84bd04ee117c20b8330806b29340e080ca801b29342a380cb149600340658a4b0936293452481c50a7e0dfa006ca45007215c40068417096500be0608784804f190c03d4023821e2932010ca4d019600c452282fd004e129c17d80bb00b2070420b801710f603bc413814b037e053a00ecc971956292466b8034802f032c07a81c0800b005c00285470196293417d801d1496012c076836706e60dc43f080bb082e051c09b83fd131e025c0b68167113a043449e85a70b76143c0468209013a2914011805b03021254251846f073e0e3c01081fb01a5008e0548a4d05f6012c00b8def0a8e032c6e280230cde1d9c1b38daf1aea00746af8cd701da025c0868c9718b60ecc52587a50c0627f45da8135121e2ca407f805708ce105c05d81370fc224f4287816d13c2291462386a30cce1b340448989005e190c03e8a49015a394c71f806e813b0c5409d40978196151c52682fb003a012c1b98371015202ec00b83ef028e03b40028097014a1254251803785b6032c1fe85471496105c17d80bb026e1f844c78199096e020c524813b05c200dc04e40a5800a02a400e804b1496151c526841705f6032c05d8137012e0b6c00b814707fa0fbc076818100b6015425e887b05c2263c0418b93090212dc01b84851492047404ec28302822dd440c8065011a0bca041ca4b0fc20d4c52283d31336165c041879d0f2217343d9882f073a20cc260889b0c1d025e0548a4d05f6105c025837106e6293447c89af116e0edc16581810bc6016c0ac85d304ee2912026ca450f2a0f4a025c01701960704526401d802e032c0e28a4c802f26bc065883b007229140498005003a005c5248ac50f3a1e445268031141e1a5c3d7804d0756247c025899a8117325c03180d8810b292c46587e1133e14fc1c6885280ef13b4082888a80db05ac52280d707a60a1c50d4065843a2a84113405d8a6e017202fc50f00e9014e52482d315a213aa022c1fb00fe02f41b986d5122e08cc0324015949a05fc0228a49002a23e434f88ad1496071400a843f118600f2022c601008a292c4c780b2809b1ebc377404b8df202742fd876d0e1901164d78045149a071400a40459392258a01fc591036900860108a488077062c027803b068a044400182e9087e02ec19c83351492041c06481b30fda26bc50787b50136012c355403d802e001a01acc47148a11c4333803c805f124c33786fc80431ebc1094017949a105c00b8a4d008a2024525833f005e00d45268045005e005c3ad8020806b0cec053875b148a0fe425040219012292c19f8a45007e008440483f91495008658c831e802f20ec00b80391489005e2ed80f9192e293400b803118b60ecc35180451012292c19f8d7500a63584017866f1b5e1d9c002857b022622cc4a9854713920fe466b87a5188e38fc65682b313fa27844698bb511ee04d44c4805d0fba025c2158021093e11847298651063e02dc3f18dc5082e1f9401a8dcd07d212f414582e100de2ce405f85a7148e01b427740218042008c0228809149a38fc6ba8053002e36bc33787671ac2176c07c8c970062316c1d989c90566335c4fe8bb5026a01742bd87a5195a234c47b89890fba025c21589e10a8e254c45988b912ee292c19f802f000a07ec6e28dcd0516104c20b81a10676394c45b87ed00de038c05f82db148e01b41334045808a00e452280e6808b258c4d7402f949a00bc1748a4c805f292c17d88c4802f293400b802f14960cfc17483370bb60fd4286808b058602ac1b383a4805f29342ed810f1012263c32d40178bb629341fa850d03f626bc00b85db149a0fd407c808b0a1a0bfc40483230836292c18c80cd0a9a244401783670749005e00b83670bb5005e022801708de11cc02f4045935e01144b1402f811614340fd83a7075a0df402f802f0256049c227404588c211d420d4017931e25f2003ca4d002e176c07c89af11f22d5452583a3000e07ec286811f0cba0292003cdaf19ae35842d68e53192e2f7411883830af607ec6e288b70cde20ec0038a45188e1efc3ad834b1aea03fc4e4803100ae32b40268c5b00a2040c0e3898901fa01145e880711b9a291c23380bf0fc629cc067400796aa292c1fc80bb11f226bc141865d007e154401c84110a1e03cc4b182df0fca001a030c74d0eb201ea00bca4d0bb603e42da81fb002e1ed41dc8785050e02c403080770aee1c9406240178bb602ec0fd863f05b201dc2bb87af057a1e04392801680c320ec14380bb05b2018423e80851596143c44f8b9b0c1e172452540c5857a005e131837f002e291203dc439018a38fc3528488801f151c06582a90a8e032c1b3850d001e01ea01ec8d30079) (ReplayFast.packedGroup 6 0x316c1d980031726311c1c28a450d46244c30189fd058e394c2d682fb000207ec007866f1b5e05146f78dc51c7e004435e866700c615d40a48057121e2c3459487e300de005c05a401b800e0bec0018067028a032c00d80cb028a0fe4006843b0031006e402843b01aa00662a3800103f60ab436d8a4a802f13bc6ba81088023001c2a380cb12b6292a006c547000e032c0018067000205141ec8a4b0fc2003442e80450a1e1b6a006c0030002151c522804308f6028a005c003025100260b8867d0129001e00080cb012610fc01e4003800e10ec21e89110012002c00081fb000a151c065802b00060f645268a4b00621f8452282fd05060124164850f00f201fc01680408017001c21e800b148a00e400b8a4c8017001c21e800b0072005c526400b949a001c0008125000e24440058547015e0bec004800103f610f4065843b1106001416e80250b6a003428780190fc2267c048821f08f2004200cc0b9149500360008005000e10f4065843b11060bec01285b505ba24440058547015e335c0808c9718b60ecc623838512a2180c4fe82c70d4600240fd85ad0862394c71f866f1b5e37140618361142202e45258d5f0fc2267c04882a508ca2d7c30382b501ae027c02b89f512b2199c0318537121e10ac3f18019107620f44208def03ee2ca40064019894a031c2dd818b041207b432a82b90985004643c89f7127a01b4252400d995a35d4037808b0169002600380cb10f600340008005000e10f4065843b110621ec1b98303149a00942da800b0fc20b7426b84e101da07ec488854700122934003887b019604041808a44801319741b08a45134a267c1d480d70d820b8c20b87ab026e283c31c85a70011003652580b9149900263f581f6800f293406582fb0002001421f8009000e051c1fe81c10a8e02ec1f7800d11f2032c0008005087e002400381c51496263c00587e105f6051c11485470176105c0908019092a22ac24280db148a00c408080b7003a129430788770a1e01d404f8a1103ca0552004c417019602ec17d800b0a8e024c2fe83ef028e0ff40048547019602ec17d809307de000408e8011026204cc45585bf02022912008c02b0a8e032c04982fb082e17f41b88373028e071405d83ef00160484000811d025a04bc06f816b006d002600d8481001a032c04981c514961f842d68e3f19ae357c5ee8231192e0e0c2b68549091a0bec0a382291bde151c05d8417024219bc6d78dc50002121407b8a45188e31bc0188051016e316c023857500ba14dc586890f1652104c00e84a50c1e21dc3e98633001213bc034400d8a8e0004008811d082e032c05d8019087e0014006401d94961f84114816702d60664041401b8196000421f80050b6a151c0088019082e02ec251849505f607040a383ef07fa296c0698115023209fc149805505620b6425e807300d61b5a00cc1fb0001003652d80d30232015416c82350979002e0878a4c800700e41ad8a448003292450780010a8e293417d8003148a00e400b89af0282032c0a38229038a292c0e08b93082e02ec141849b14921a5c01180210f5e08fc4c7808f1706026419787e905b607a41b58a911456061c265400394922934010800105f6151c06580bb082e04845ee86971ca61ebc0068a49149a008400082fb0a8e032c05d84170d2e008c3d78137000600e44d78997038a1bbc35c811b011e266a001ca49149a00840008cab17ba08c40058cd718b6007c299827913fa110420b80cb0176045c3518e53004636bc3378dc50f5e00146238003012637bc0e28d5f08ca015c00c877d003900660118021149a032c001809305f6051c2a38417017604dc090849b14921a5c3d780190de61bdc25288eb00b6064c1d882a10c5e18b406e8633021621dc04d87d500a5006623f86ef032625bc146856f076216643fe400d801a19bc6e28d61004636bc66b802118b6007c299827913fa32ac0148c9711a6151c52680cb1496256c01c810309e214dc4878c47038e08c4005844108ca015c0438675022e1a8c52487af000a00bc476803b1aea1e743cd8791036e30ec0458bc91b9a01c41bc844708ce29cc013400d81a226bc377400396aa00cc6238a4d05f6032c5248021000232ac5ee82310016335c62d801f0a6609e44fe84410d461a5c72980231b5e19bc6e287af000a37bc0e281471abe119402b80030f2a1e6c64b8bc909de1e04081805109ba14dc01a8dcd016a243c33d828b14e6119c3f7807b00961d6400d874d1aea15ca001c66f004636bc6e28cab17ba08c40058cd70042316c00f853304f227f42208a4d019607146af846500ae0bec0a38def0066311c2a38417017604dc5248001093600341b8837302421a8c34b87af000a09bc3c58c970e4a040c0288537121e2ca423380350cf6012c0018019009e032429080a105aa0b4425486f3094a223411687eb06ae00fc029404b992e032c08b8bdd1ca619bc6e28cd7187609d45e884dd016a29cc3f7807b0eb21d344e68bc901c2039407d40358cde371466b8c5b17ba007c299827913fa14dc4878cab0462002c220846500ae2ca42338c97082e032c05d81171ca6292404d874919862f4426e80b514e61fbc03d87590e9a27345e480dd0216016c475401d8f2a1e6c29a8c97003a2f24277809b0a6e1374064890f00e202d461d846714e6)) (q (ReplayFast.packedGroup 3 0x143c4fd866880131f841148a450196183c075893d0d1e129402683d3011a00241438064801f001c0e080ca8007000c065800717260702006c145001a00a44fd87e1131e2d7a006c8f900360034143800300ce032c1b88b93097a220c522879b001e051400080ad04321f043cf400f9ca616b400382fb000207ec007866f1b5e371466b8c970016316c1d980031726311c1c28a450d46244c30189fd058e199c031857500ae05244878def1652119c3f18e3f00de005c05a400d800e00040fd8003028a151c065800d002602b45c98a450f82256c525400d828a032c006843b06e2035400c400d801a335c64b80070016) (ReplayFast.packedGroup 1 0x17f002a2934007836701da000c522800d000e002c17d8001000a032c21f8147038a292c4cf801d0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a000a04000080084004000000000000010084000000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a000a04000080084004000000000000010084000000420000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a000a04000080084004000000000000010084000000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 86, 91, 100, 158, 170, 175, 187, 206, 213, 215, 229, 231, 235, 250] 0x40008a000a04000080084004000000000000010084000000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
