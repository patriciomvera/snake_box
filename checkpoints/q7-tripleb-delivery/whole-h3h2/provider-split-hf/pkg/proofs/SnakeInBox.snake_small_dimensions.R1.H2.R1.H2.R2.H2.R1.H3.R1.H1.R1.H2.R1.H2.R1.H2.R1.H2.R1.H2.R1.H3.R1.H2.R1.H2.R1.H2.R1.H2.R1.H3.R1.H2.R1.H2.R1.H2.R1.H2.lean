import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10e1e9)) (.fork (leaf 0x15a2744888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd159b244)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0x105145) (leaf 0xb155b2b4)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762744d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xeadce252)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa34c62895)) (.fork (leaf 0xda1942682d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc5582f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f63dc79873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11e88c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5702e)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12e8ac)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233448851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20230440841)) (.fork (leaf 0x1da2f4568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de33c5786f)) (.fork (leaf 0x12223c46889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd85a9248)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb956b236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x110a1f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf25dd256)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe45c124e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120890)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xffdf825e)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd4da2246)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb5563234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422744a81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xee5d53a8)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2c45782f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de39c71867)) (.fork (leaf 0x18622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x107151) (leaf 0x11f88e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xfcdf23e2)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xe21b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b44682d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdbdb035e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e43a869) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12d82a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ba354668c5)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22644b889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15626c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1025fd3f8)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21c434865) (leaf 0x106605262))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xde19c17827)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x15a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd2d9e33a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb355f2bc)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744d88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xecdd2254)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d239c71867)) (.fork (leaf 0x2022043c841) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x73066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfbdf025c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xee19c2b847)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4748b1)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12581a)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xee19c2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbc5712e0)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf45e1258)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61dc39833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x117197) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10615d) (leaf 0xe65c5250)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xcb58f240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x130830)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac2582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c4568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de39c678af)) (.fork (leaf 0x10d18f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x107147) (leaf 0x11b806)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf05d9256)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x108a0f) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17e2dc578a7)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2644b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc758730c)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xfedf625e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235469895)) (.fork (leaf 0x1da1b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10813d) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1a625c49883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdcdb2362)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x14b866))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf85e925a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722844c889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1298a2)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a473869)) (.fork (leaf 0x15a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcf597242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1035ff3fc)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda19416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd1d9c336)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb255d2b8)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762744d81b) (leaf 0x1478de))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12a824)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3582f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2644a893) (leaf 0x145683504))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239c718c7)) (.fork (leaf 0x2022043f841) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc357f23c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x6a054)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfb5ef25c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xea1942a845)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4778e9)) (.fork (leaf 0x16224447889) (leaf 0x142854))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd95ab248)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba56d236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1141fb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61d439833) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x110197) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1288a0)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba15422815) (leaf 0xca58d240)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x15222414809)) (.fork (leaf 0x16e2bc53827) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1005f925e)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1622b41882d)) (.fork (leaf 0x10f1ab) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc33837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x101147) (leaf 0xb6565234)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13a2544681d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12b826)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2ec4e89b)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce38c63867)) (.fork (leaf 0x18624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12f8ae)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63d479873)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdc5b1360)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846e8a1)) (.fork (leaf 0x102a03) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf75e725a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1378be))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c678c7)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722644a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe7dc838e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432829) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1131ed)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x123896)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4561234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xeddd4254)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685508))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe05b9370)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3a473867)) (.fork (leaf 0x12622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4d82302)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfc5f13e0)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xda1ac2684b)) (.fork (leaf 0x15a2944682d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdb5af24a)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x106a0b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbd5732e4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822844e891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf55e3258)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc5b8b3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba1540e815)) (.fork (leaf 0x1722a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2b4558a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c5786f)) (.fork (leaf 0x11318f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x124898)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746689d)) (.fork (leaf 0xee1cc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb8569236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf15db256)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c436831) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c5b8a7)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc024e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee39c63867)) (.fork (leaf 0x19224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc8589310)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xff5f725e)) (leaf 0x1da374668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ba35469855)) (.fork (leaf 0xda1ac2682d) (leaf 0x110619268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a626c49883) (leaf 0x144681286))) (.fork (.fork (leaf 0x108159) (leaf 0xdd5b3364)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc157b2f4)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x87)) (.fork (leaf 0x1c629451883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf95eb25a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe9dcc252)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122894)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x103e003fe)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0x105603262))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744888d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd1d9c244)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d432855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x107145) (leaf 0xb1d5c2b6)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762744d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xeb5cf252)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc35867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13a2644a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1111e3)) (.fork (leaf 0x2022043f879) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5d03a)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfadee25c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x133836))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xba15426845)) (.fork (leaf 0x1da2b45582d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x114a27)) (.fork (leaf 0x14224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd8daa248)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb9d6c236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1121fb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12c828)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61d439863) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10d197) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128820)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1922a444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc9d8c240)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd55a3246)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33857) (leaf 0x12163b272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb5d64234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xeedd63aa)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2ac5388f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12789e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc658523e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12f82e)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1181d3)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x20238440861)) (.fork (leaf 0x1da2f45682d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63d4798d3)) (.fork (leaf 0x340580a012223846010) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdc5b124a)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12d8aa)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13783e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1be35c678c7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc8250)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x19626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x102dfe260)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x620bc1682b)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10e1ed)) (.fork (leaf 0x19a2744680d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x123816)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x108175) (leaf 0x11f637270))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11a804)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2844e89b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xed5d3254)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1de2fc588af) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe05b924c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x20220438841) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc4581300)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x79072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfbdf03de)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635469893)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12589a)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1422744c821) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf4de2258)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13225c4a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10815d) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1308b0)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b45582d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c6786f)) (.fork (leaf 0x11018f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124818)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb7d68236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x10d1fb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149862))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf0dda256)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c69857)) (.fork (leaf 0x1021c437869) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c578a7)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de39c53867)) (.fork (leaf 0x15224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xfedf63ea)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235469855)) (.fork (leaf 0xfa1b43582d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee1cc33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16626c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdd5b324a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7)) (.fork (leaf 0x16629451883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf8dea25a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe95cb252)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c64869)) (.fork (leaf 0x15a2744688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122814)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x150870))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x103e00260)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x15a29416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd259d338)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d432855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb2d5e2ba)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12a8a4)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdfdb824c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x2022043e841) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc357f2fc)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x72064)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfb5ef3dc)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae35469893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1622b45282d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbbd702de)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822844e899) (leaf 0x14a864))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf3de0258)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be35c69897)) (.fork (leaf 0x1e61dc39863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x114197) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xe5dc4250)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xcad8e240)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c64851)) (.fork (leaf 0xda1ac3184b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b4558a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd5da4346)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x105147) (leaf 0xb6d66234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x17a2744681d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12b8a6)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2d4568a5)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a815) (leaf 0x148689510))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce38c53867)) (.fork (leaf 0x18628c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc758723e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xfe5f525e)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b2354698c5)) (.fork (leaf 0xda1ac3282d) (leaf 0x134838))) (.fork (.fork (leaf 0x10213d) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13625449883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdcdb224a)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a85d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf7de825a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1a233c668cb)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x129822)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13a2444688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xced96242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1035ff260)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21e434865) (leaf 0x132834))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1181ed)) (.fork (leaf 0x19e2444788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd45a1246)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc39857) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb4d62234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ba2844e895) (leaf 0x148860))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d5254)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x144858))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe0dba24c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d239c63867)) (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xfcdf225c)) (leaf 0x1da334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b435865) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdbdb024a)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1181df)) (.fork (leaf 0x1021e43b869) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbdd742e6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf5de4258)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe6dc638a)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1025fd260)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233464851)) (.fork (leaf 0xd618c2582b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc678af)) (.fork (leaf 0x11718f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd7da8248)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8d6a236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x10f1fb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf1ddc256)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3646b897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1622bc568ab)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce31c53867)) (.fork (leaf 0x15226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120810)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xff5f73ec)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1b43282d) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a62cc49883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12681c)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ce38c51863)) (.fork (leaf 0x1021fc3783f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e80c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5602c)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12e82c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1cc32855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x102145) (leaf 0xb0d5a2b2)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xea5cd252)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd0d9a244)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc94190829e897f203c40886cb0da625944b089d70e1612f638484b08973200c53a8806896f22ec45e829c8963204c40682a0895f07ac0b982188917084414e88bf117a272c4e3847f08dd12261c9847688d721ec235447384c2214c235c87f054111762ef88bd0b91116e3368a5b0ccd110607e80ff81fe0a7a213c97112ce11ca20fc4a108d91036411882705390c4e1cf89c684c32714427826110a500c615a8312804b0a940378073053e009401880fa880f390c72942f185e2326a202c2f11931100e1788c9688030bc464a43f585e2324a096c12d175d0fa60968bac87cf04b45d543e5825a2ea21eec12d174d0aee15d8ba087b70aec5cf43d985762e721eac2bb17350f2e15d8b98857b0af45c143bb857a2e021d9c2bd16fd0ec615e8b7c875f0af45bd438d80162dca1c5c2f316490e261798b22870f0bcc590438585e62c7a1b0c12716050b8e1718af2869b0b8c57842ef85de2b92180c2ef15c50b0656a830105822b1a1a1c30115850cf64de87ac867726e43ca429393760a4a027c9bb009d0cde4b385550da90cd64e4897d0f522382199c37706890c4e1ab8346861b19b4525866a8617176433543098ce2174431e4307995a1eac65742f1991e000464842dd970a174c5c342d184a2178c375402181e2008407b42c795f6155c57e42bd96ee0a9c5bc42bb972a2e5c2f242b9970a281c5c342b797622ecc0b1c163137e1812096cba305562e92076cb6516c6280c59f400b80162d4c5b0400b860e03b41798b27059e2c641788b0905c62be409682b905760af416382b7001639447278a888017002c54b42b7856e2a92163c2d1155d0af61638abc85770af456642b985722b72096c2dd15d503b617982cf024e0b8c1778b3b167a2ca45958b25162a2c5c5858b0515e62b9407682c105762b145638ac1156a04b455940ed95aa03b4567430785e60b3c0938b4f16a22cfc1828b37164a2c5c5818afb13de2bf2182cb3f165227f4595430186022ac41518ab286030aec55a42f396360aa458e42cf824e0bc4583412785e60c0416782c105762b5c56c8ad1158a2b1c5608ab5024e2aca180c2ef15cd0bce1718af485e30bc417782dd15d10bc61718af685df2b7c0018ae085c72bb41528aee85bb0ae41678ada85730af415c8aca857b0b1c15e8aba858f0b441638aac85a30b4416e8e4f1c9a2a1a16ec00b15290b4615b8aa2859f0ae41608ac885730af415c8ab8857b0b1c15e8aaa858f0b1c1678e4d1c962a12167c00b15250b1e15b8aa085830ae415d8ab685730af415c8aa8857b0af41608e4b1c922a0a160c00b15210af615b8a9e85770ae455382bb057a391c7228a7e857b002c54642bb856e2a6a15cc2b9057639247238a808577002c54742b9953a0ade4dd8a98801726dc54540098012290c00542b38012290400542b1801228fc00542af801228f400542ad801228cc0054007801228840054005800a279c00342ab800a279400342a9800a278c0034003800a278400340018002277c00142a78002277400142a58002276c00142a38002276400142a1937a26e44e9429f937626dc4e8429d937226f44e7429b936e26ec4e64295801626cc004428b935e002a143c9ad00150a0e4d5800a84f3269c00542739252002a136c927001509ae45b800a84d322cc00542679162002a132c7c3000d098e3de800684c31eec003425f8f72001a12dc7b7000d09663da8006847f1ecc00342178f62001a108c787000508163c1800284071e0400141ff8efe000a0fec77d000507ee3bc800a83f317ec00341f58bf2001a0f9c5f7000d07c62fa800683bf17cc00341d38be2001a0e8c5ef000d073e2f68006839b17ac00341cb8bd2001a0e4c5c30005071e2de8002838b16ec00141c38b72000a0dbc5b7000506d62be8006836715ec00341b18af2001a0d7c577000d06b62ba8006834715cc00341a18ae2001a0cfc56f000d06762b68006832315ac003418f8a7e000a0c1c53d000505fe29d800282f714e400141798a6a000a0bbc531000d05c6297800682db14b400341678a56001a0acc529000d053629380068297149400341498a46001a0a3c521000d05162798002828713c4001414189de000a09bc4eb000504ce2748002825b139c001412789ca000a08ec00709c6001208dc00709c2001208cc00709be001208bc00709ba001208ac00709b60012089c00709b20012087c00309ae0002083c00309aa0002077c00309a60002075c00309a20002071c003099e000206ec003099a0002066c0090986002a065c4bf0011032625e8008814712e400440a1896e002204fc4b10011027625780088137116c0044099871a002204bc38b00110256155800481270aa40024085854e0012036c2a3000901ae150800480d30a7c0024067853a0012032c2670011018e131800880c3097c004405f8296001202ec1450009016e0a1800480b3044c00040578142001202ac09f0009013604e8004808f02640024045812e001201dc095000900de0358000806b019c000403180ca0012017c063000900a60308004804f017c002402580ba0012011c05b0009008602c8004803f009c000401d804a000200dc02300010066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e00080150005003600080130005) (q (ReplayFast.packedGroup 6 0x6244df418b831626fa2e4c2a70b9118ee31d89be8c7b18f44df46378c6e26fa388c2b313511c3e4ab89ca8e1b256c4e54009801226c2385c95313951c264ae89ca8a1b25644e544ed92aa272a237c46f1395130615285408767002426043878df213b201cc0390a1a26fa177c3b3070e2db40768b6f16a62d5c5a182ef16520304595438796a60e1a383c247044517a66a785e91aa106160c289be8e0b272c4bf86b30c450a3e4e484a9139204fc1474703817a02dc14d47018ea615542cf46e784a60124078467997d219e45f546e5873a0a6a370c00909810c2e338830a8dbf223444a89d68d2f1a5c5694387870e2d6a240c4811c2d1b6e2408e14858f0b1c57f46818d022c3a36cc5530daf1bec36742cd99fe0b3468046c7986e1bfc61c46c5886e0e341c884288d871be42e886d28d6b353c4408d508d5f008414f46998d0e0774150864b800a0a7a2c3cc7504a231ca27acc45186e287461c445599fe2054680444f868a27ec1a7438d9236113c4e443898962192c1504361817e088a18fc96512c2275a182c34b14560d12179c87d10f2275a167c22904350af60f681eb05350aee2f18662851f115414742b9854613d2096c5db0df21bb2093c0f513e603ea074c323063e2752005c2b90d3204b415d82e317260af41c483610016049c16782f316e62dd418280e916562d942c38afc81d32c0c58b838d16522d8c0748b0a871b2c945898b2316722d2c5a98b5c86c30d84599838d01da2d1a1c4c38d01da0e245a58b5f00162dd234cc2b717790ae65e88bcf0d322efc15c8bc08d330b8c5c783db07d20eee15b8bba85c70eec34c838716be0b8c1c48b4c8d332dc41c38b5316b50e1e1718b49168e0c14177c2c1165d0b8e160836116690b061c386990d5e0b8c177869705811abe1638b008d331a045884697959e145456846959902001c64146939976001465e469199921f2c665468d9b0a0e0c6c1452d938e379c21c8de88903271c2968e1309023842296c52d13951a2e71982b31c690e2e71d80091c790e261b08b3907161a041678b1486c30e2434582c706c11a2e3408b12860f32bc18389c9052232b2344c9c70722132a341c5e30ed21bc2340cb0b01222c32339cb6316ca16c42d582a08cc333e46868d0f19fe34046798a3119d500f628589b70079196e2f1876909a11966154829e8caf1764334464b8f221fb2324c481125e11d2322c6fb0df212c2321c8fb11d510266e584091b991906415854b0a8118e64b386cc8c57199c3158177054118d6314870b09c918c642689c48c57198c0e686668c531c3c38984b08c47272c4a98a7912b5120624089c688e311c44e54069862201a418b428f851e0faa30fc639137d186e0e581d30cc9186605f8348887707840b9824704310eb61fd83fd053d0eae1d683ab053510c6218843b13a9185e40f88210541185610d8223143e1d22309c84f1389182e23f839908ed181648c86628bf7224c44c82a08bf304a426e45f7938e0ff409483c487e710a451784228173022c05c80f687db272414483fb07e628241f643138626108a2fac5b30b6a275a2f9c54b0b3517c625b88e08a5b3844709852d12d227122f7c4b105421e2c3f545ed9c3212ac70d45eb8bc627222f4c889110e0a8228dc9c90f3e146c2f3c8ef11ea275a2eac5bd09da06440ce85988b9713bc4a9401f89621f9a00ecbef1809006e013801d0036007c1bb80f88b8f15544e245c590ae27122e1c7a91232135a2b3c3930acd17061d2844d084116fe0fe82050fc916f60d881ad0b3116ee20789d48b73239453a88e88b6f11144ea45a9884228d421245978722271a2c9cdfb055e37f22c8ca19043513660d084d88b1f1e9c47043279a9e0c9c6a8458b9b96373447d88fd05411626150879110ad16163b980f48afb27c407a457b92ae29bc4ae401f803a007c4f983448af3348c69b45779b1e0ab46c8456d9c3a15b22bac24b01e915ce1d2846c8ae30e6423744d58fce203427484d48ab327243d281ff0ab115be3cf82a08533116414c45258a4a389a2b6c5251c490be617c89c48ad717fc2ef84c48acf11fc23a455991ce272226fc21109bd07be0f7854484f709ec4e345458df21bca29fc9bf0c72074c31b451b8a36272229ec9c90f3e098c28dc8e314fa239a17dc9870a350be617c8a2505f514ee15084b10f8e1e2c3f445398c021d94339866a8a6f19cc33b89d68a630abc29845359b960ffc6e64531885e0fdc221845e8a5f26fc32486550c7114b670884871c2514ae49084208a53202452588068a4f1f9453b87e28a4b38841588e228a47178c47045218fa61f64401451f896e254a28ec97f0a37178c37444ef905e13ba28cc81112061f9a28bc6b70d6a0a720e2c1c5036e1bca284c183053913ce1ff84dc89e3079410c44ef905a0a72276c6f314da1baa275c907138e0e6421144e98362077c15044e78cc6297c33244e5901e20444eb44e38f562722270c9bf0c6e297c31a44df838e0a7226ec3c5144a0f1a26dc8a7068d136613282a089af200453b87fe89ab26fc31a87e703e612c2239c4731389134e4e484b706690fbe1f78a2907e11346359897f0dd112ce15884b2899f0e641cf8335139513363e3878f0fc9132e4e383c10792017c1fd829e899311342278662898f260437444c5854e1aac2e785c88987) (ReplayFast.packedGroup 6 0x2ac1a845b98b72272211fc7ff100608fc315483d8c12181c14e4007836606d4003480789fe0ae222bc397072a0a6a147c9c9027e12a4147880710060a4422b83ea8a8b176c2a2483b854212c43cf8808907327142a986cf036a1c5241bc435105920d637d88338de6297437748178166205a418c48709d920b62118a1308551b961cd86e48acf159c4e548218252062a40fc1e903ce0a6a13ac27504dd04e609c838e903b06e40de829e903702fc1bb8350903311fc23b4817848a08a40a98222890f121c4e3436586ca228c4e2480185860b1414d47fd8422080c38f47b19aba357c19387af9a86349469747979b5637023c3cdab1b7910066cf8d7b08011e166aa8d668f0734ac6a247819a5634fa3bfcd051a351df666d8cee8d23336c67a45878b0e1a423bdcc3d18a51de661e8c588eef0f7461347759826309a3b9cc1318590f2e1e58c048edf2f145ef42b7856e2f623afcbc517b11a5634987871ad11a4e1fa87851aad0fd61ea87831a810f561ea87811a590f561a6877f1a390d3618386951a0d0c1e183869319e10c1e183834d07aa0fd46524307860e33721a6c699069a1df463546998d321dec62a46998d161de461f468b87ba1ddc61443dd87ba1dcc60a43dd87961dbc60343cb875e0f745f843af856e0f2c5ed42b7875e0adc5e340ad870622b2037c2a5015a01d40f1806e8b2719fc0ea869885671d7c159889f120a25bc4d445698eea15a22b2c923121914b64c688c2896b26843d744ad9342159222cc99d0f2d09764ce890a80fb097403e403f88b200fa14bc4ad052d0a06256828084ff12d413f4237896a08da03dc4b500f50b0616087b086030b045ab83010d162daa1d7c2c1075e164c5ac44818a5a12023cac52d0f291e263c487948ff737246ec47f99b8e37623fbcdc91bad1fce6e38dd68fe336946db47ef9b4a36d23f1cd7308091f866a68d628fbf352c6b147dd9a9a35823eacd4b1ac11f4e6918d388f8b33ec68847c399fa34423e0ccfd1a251efe1f38ce685e3317c17847bd98c20bc23ddcc3518911ee66198c488f6f30d462547b5981a307a1a1c34317f91ece1a18bfa80172fec0058be48f632d5c1d742c18f620b0459847b1965a2d121c5ce2b07151eb6714838a87d338ac71743db9c5238ba171c2e317c50eee1718be086870b8c0058be685df0d0c5e442e38f5a0eec1f483db05de0b8c5c847ad86862f323d5c34317950e2e716838a8a4b387c29244819c1e12023cace0d09011b6e70586da8f1b382436d452d9bca14b23c4cde30a591a5e6f086968d1b377c34b46819bba1a02202cd810809100e6bf84028aef35f42bb868d1b1115de2bb8d948f0f354c3c2cd3d0f0734a43c0cd190eff340c34acced0d270c1c66c43e799560f9a1f2cca907c90f6665383d88d23328c1ea430787ea1a443498ca1060e32c2349c693197d1a463488ccc85e331c417843b198de0ec21c2cc6d0709161e634834c87eb1df41fa869518ce161c63b46958d2a32123becc510ef730ec3bccc250eef30443b9cc030edf2fb41eecbd707970adc5e143af96d20c0215bc68b056e0f741e58b8916ce0eba15bc2b717691a2e5aa8593965a2d02163cac1058d101e55f82c68717101c1c5868b1c710e2e1c58e40880f101c2c9868b1c6d164e1c58e3e8a5b164c6fc852d1bdd164e2c98e028d2f1a5c6fb852d1bd91a5e2c98e008d031a046fa852d1bd51a062c98dfe880b10143468d8c880b15dc6cc440388061a346c544038aee365a200c4010d1a361a200c5771b250f9e1f38401060e32e2200c693198d0f9e3488cd487cb0f941f38307196d0f9e3498cc487cb1a4466943d987b20f941838cb487cb1a4c66143d98d2233421eac3d507b20c1c65943d98d2633021eac691199d0bc617883d50b0e31fa1eac69519190ec620283b10b0e31f21d8c69519150e1620183850b0e31ea1c2c69519110d36200834d0b0e31e21a6c695190d0d0e1a183e705de2e341ec4343856e2ee2180c30107ca0f541d88b8a86030adc5db42c7870a1a04163834d06020d0c34b439f873e271a3aacdf1071a37ca26ac1b109a9085e25882a10fd6085c402446d93961274236464393921e7c321454782c20b3a2a0c2a50a8e150232bc6710cad0df61be834a823f0a9c1cb8125023d029615280a5011201ba302c0490a2a1812320c2a50c811d3e05f81e1048e05cc11145f9938e0ff42fc45f38b0217ca267c391099d07be0f281ee86130c244df42d1848e0b4222ec2a708b903ee18b8a290631008e017802301f50c5618d89f306291d2e2ce8a4f0b450f1610d8a11043d024e3698a510da101b64e3806d01260f122bec57d01f1137626e89c68ad722f42b5474788da272a23ac47513950fae1f589c8800f001c3bd463f8c7e26fa17ac2f513891d1600087888e87238c4e4474191d6272239fc8e513911cf615889908e4f00143e2471f91c2272238ec8e9139112ee15984ba8aff0aa42bf471990aa271238bc851138909be000826e8ac302444de85608e2b214c4e24533800614ca1e0c3c1138d0e3e153811e85ef0bdc4e242fd85fa2712156c2ad071d17f615585fc8e270a94037402b854600aa1e4c3c9138d0efe1df89c688bf0f144e343c38786271a1e3c3c7138d0fc61f889c8829f0aac0a742af855e117a0c6c18d137d061e0c389be8313))) (q (ReplayFast.packedGroup 6 0x34941b289271172241c3f589c7120a1e3c6d48621085208240b5816102c6318c5e98bbf0cf2144433a83bb00160bbc5fb845b0cda199c3da8bdd1816177448f87b917e6306c1788c09185e1efc60b8c450f8a30ac62d857918820ec462b83e5070a338c1ec8cf719be34346798d211a12347c2f68d3b13021c3c28688c1132e14b44d1426793920ddc4bf889706961c3c28689c506ca22e44838519120a19840898429071a14444e284b9127e201414388d3132e1bc4374899f0dfa1bdc25689d704ce1c542a685608cc305ac0b18511109118861c6844d0a2219d433286670bba180c310861d053a15343654595816616541bb834a8b2b26ac05682b506b60d944e2898b070e174437c875d0da1159633885d706190e1e2588922815b02cc05683770695059e68f8d351a8e2362056c9bf045205844d582c3058a1b1c15a82bd057e33ac6118ddb078a3594627835b138a26c405688130a22250c214838d127e200c4028d3b02ce345c6928455138a249c66b8c63181e30045e9884f00161ed43dc82f10f7e1f142bc8bc1137e24a470287551b36271c47482ef07762f745fb8bf31816302460d8c17185e30ac6228c4118b6315c1d8838507ca0f646718cdf0cc233cc6908d091a3e36a42f688dd11aa1c3a0b3c9c912fe178c2868665050e059c34288b904f224244cb8565134902b64df80ad13560d9419f835b02c20f1449289af085216541c389ad138a0e1c48585530956184c38a89c70f262264095831b079e117a4d8c9bf045202cc0b0824b043926be21b89c6815b26ac0b082bf078a045449289a91392224405686c5138d26b64bf89c893570ddc22749a992fe214248dc91b0fd9241e4098906934f127c23b4309937e19c42e88309149218fa4d0c42f13a9238e12288e2933b19c415049999b8a1fec46789919ba6375429a8db91b7d263e4e4813507fa0fba4c6c3f7090612ca4c5c6fb0aa60b02242c4850975261669783019a863562160c6cd14ae1b3a076c2c101da0c02473ccdf19e51a3e5f4868f17d517b64e485ed1a6a351c4734077938a01dc19282f883832fa40e08bea92f3353c1978d5092ef26fc14f881d12eb00cc0c649738a220a824b8c5d90e3a07d433549699b5a36fa486c08f01e1242e4e281ad0aa618e213ec9c50f2626dc13e48af87b61eb20a5c2bb0bc6052a427cbe90d0e2faa30dc5d70cd607cc37945698bae1bc40f9866a870f06b448640ad855604641e2897f139212ac4bd835b138a02cc4b8833f12d21be405686f9121602cc0b5824b043902b62eb83870122213c034844101f2145430d88050c72203c2a680ad0ac215a4457497186ee113a4b4c2ab12fe272405985d7070e02441bb896892d7092c10e41b5836a1bca2cac35d06ca0d6c4e284b105421e4413085950fd517ee6a785fb1aa106d60d081910e2906b60da81ad0e2925a62558069109e1ffc28a844101f1239e3f087b10fc6239a4aec5d7070d256e3c78744924b0f14059892506ee0d2a492c35b138a26044b389251121256611e824f07ed239e3f78d6f125a239c6d8495783c2078c14d4955847a08724a9c1050a65250e48389bf086e271a49fc80314e62012483c505120e22e249bc5cf053924ce1148153043924c637c890a925f2fa433f8bea925b27246dd85350fe6370c6e988ce9257327413d8c9e925335dc1b28d78924f32743c98c9e87ef0fe41fb492586b60d942c4490f845a089c4ea43c59396243c1e289cb03da07ac4008377089d0f163a3849d1392126c24780b3078a0d7415a83468297052c33543c58226045405984b106ee0d2c1aa835f06ca151c4df85050fce241c49283c502d6089c2db8428924b14442f189190cea199246cc7e10f621f8c6b787ef08062362489c091062123ce37b88f2921f02cc487835d056a0d1a487c9cb12261d1c250849d1392262423780b3090e24940598547137e21441ad8365138a243c2f186f10df6248a492c3770695248e15083890f22246e52487ea9227272c0f581ed10020ddc227490f8c8a12c4486c6ef138a154c0d0871490a31be4428490b845e08a436885d1137d24062e4829c91ff07c436848f9849603c2479c6fd13ad23c66a38d5c80e301c438948eb9aba35ba474cb8702562e12473c4031b45239612588e382d60862278c24709e1238604d89d48f3b12c4150879d1011237e1ad834691b7295c30f48d98fe6368c46788d79b6223466e18dd2919f1e2434685250f1a0f6c2b687ac87ef0fdc4ea41ef83ca224452981ee919b1bec1504447888e2722465c24d13a9230e2ff8603053922fe60b8c2a91731f9c53887e8916f153426048b5889a1082459c5d10d95111e1fb844707e122c637d855d0ddd22b62a484c0912f02cc1ad834a912b0864506821e82ef14143f381770c3d22462eb86f90de1223e0fc81d10de116264e2847308d6154c2c4488d88d60a843c8871891130584443c43707e5220e450850710eb15543ae859a884305ac21041ef8bae07ba438c7591099218e05f824701e1121e4b884871389215e36581ad0da10a3e25c828e90ab1d4441e874890a707a40f3880090a3176c378484f852221d4188484d8c021d22418c47f106106364df8187140a0632425c9c504ee0c8417e484992320aea423c4fd05712116307860d0539210630884228c57057414d435186ee) (q (ReplayFast.packedGroup 6 0x8ba13ac395051a09d241bc2b5106d00b6024802c93bf104c4ef49b39366271253fc451049a1b824dbc6a50b9e181c2e447318d46058c3988218867709ec19d40798aae26dc03c476f8f561dba53bc251048e1baa53ac97d0e1129ae1c18a67817e0d2a532c9670a19298e4c0850c94c31aa42764a5f816a1c4a52dc5030fd5295e1d5826e949f173c3654a4d8ed21acc4384a4b9ade100a522c25b054119a633a8668948705b40a4866c8c6f0f0c1e4812b087218da4d3c1e5134d28464b389fd8d4227f21d0c3a107460a6a4f5ca110d951f8e0618712817702d405d829a82ab03dc4f580f8814f1f8c3f7402d814e05540164a41875e0f2c00e81c117a528fe6ac8a3d938635ac2bb4a3b8b3e29142d0499d8cea2672519cb6502122d8a475c8eb080528c629a858b139128b642489c8945714fc2584a2999fe28c468047858f0a1002513c6ef144b29643764a238d3e157c4564a21848e03da0afc15b02be0a6a50fc40d116d284653286c8941f308c3638c2b1881250e4df85071285235e346879311ad28366e9868c8d87176448c866514c619a235bc75d0d85131e2af86b7098d268621989a089eb311c27a8c231855282e250860a941308844fc82188ba702d450345bb9b96373420485ba83b726fc1148186805f12dc01741d783ae076c4ea412b8256174c4df4a0781161c4a4efc3ff0822272414f88fb13bd280e6ae8dd31ade370c20189f78f2636c22a8c55105410fae4e4844d07d50fc64e4844d07e103ce07889f701e527f64c0895e93db271417e89ed05ed1cfe4e4874114b61cfa4f9c75313e315542cd49ef8d52259c4af49e780060cac14f49e592ce1b2a4f1c091011e196a4f0c38f07a20f1a4efc0030541277618889db8122196a4ecc7a70e89274e48c833493a30944378402f92fa257a013c02f004e06224e7c9bf025606223abc7510eae061a098c13102ba0e3a284c0f5007603c2095c12b138d08164cc802100d20a7a0a2c145040a14224e6c97f0e15266607e808701ed12b605984ac83ab2fa45f581d503ba0a7a491c10102062752459c131071d025604a829e8ae3272c23f85708a3f272c4bf851e914b227445289d68eab27144b388b28e2f09ec49487448cc327143308716880f271c3aa899882cf1d5449184071a1e34846848166925b1d5449648cf8eaa233a3f1c9230fc51006203892308011a063aa86808aef248c2bb47ab85ba1eaa2c3c9250b0d0f6649283d887cb24941f247bf924a1efa1ddc2dd07750bbe16e82ee85c70b7417143d5858e249416e83d51a7d0c1e16e8925058e0c1a3bbc2dd058e1dda345c2dd058e1a2a1fac2c7124a0b741fa434d858e0b74492834d1a350ade16382dd056d1a6616e82c70d310f2e16e82c707950ebe16e82c7075d03b616e82c701d90f7616e82c707ba30b23dac3430f691e263aa878889031d5424047958eaa1e5234bc7550d2d1a363aa868c8fe3101c3f847ef880e1fba201c923080510164918d750809270e2038da08f27101c6d144a58b02160c14e427b8f2609ec4e24257894a11241bd82570765270609e838e937b0614014818a9377271414e89b10f1e184a4dcc17302ea0a6a4dac3730689138e4df822902c20612148c29109c5256e3d2895a93671c5c5388714936320a4415829c935f02ac07b42f9938a130c17c49ad86b60d2a4d5c97f0bc61bc24d2c9c51a4e0c9c4c249a382d6091411049438eba18da499c2c705ba0ebc00e8678925710f40b08425884628e421242cd859a33cc66b8cde921714943c6856d12151bae3758a650dd124a63e387c9053923a615a835d068d1ece1c1834486870b743d9892917a6249c474834292530eec1a1492783822efa203cd9b073e367216ec9c7170a2e1c16e812b137d0b1e163850b080d2496493892b1389248e6bc88a71aed242e718838a91d30bbc171488d911a271246fc0a9049624ca46ec161089610b246cc6791781235605988de8acf272c24e856683231bec16081910ddd20860dc8820909701dc425829e91a70a2419083148f371e2c3cd874484b7096c38e402d805a00aa460ca4d0b3922ce4e287930aaa184a330ca4f0b8918863f587ed0a160f140c245ed8f5223b21e2c439138d097e3f3825f0fc908be3b0875d043a054c4df40838d96077c36740718eba22ca005c3c50016259c4e28377112d002e4d582b5001608bc2f680b30a8e26fc15a85051026000c1bb8897069627141b2890711721fac3c789c70c4205ac0b98163083a20042888675109219b42f28071010518860598547137e188421445ed939219842f6422f8166002c2a389bf045e05ac0b1856513560ad41bb8897069627141b2898b070d17b60598547137e0ddc44b89c5120e10a4288838d11ca19d42f1866481070eb41f74071810601c212dc25b0e3d08be4d582b50166002c2a389bf04360ddc1174595891e14b2117c931045e02cc44b834b138a0d9436c83868a5b11e423b400b801607840f1880106ee113a005c3c50016259c4e28377112d12b611481610439116e0b08267886e108a104c2bf015b0dcc227400b878a02cc4d582bf05860b1415a82bd015a1654409850504ce02b44d582b50b2a141415f881305860b1416e86c71252303c15e8e0508aa335c6758c230eaa376c1e280b31b3630046b28d17189e0ddc44b834b138a) (ReplayFast.packedGroup 6 0x2c56095818a960f23ec1504af3847608724aac22512a92ba61938d24958b179c39348af8a4a15b44574aa79b7236fc553478d8f1a15b2554c47908fa2752520c487078124962aa8883165a061230cc3770c31013e28a804e8fe32c1c5794693962a2b122bbcb151a2a2aa2200cb0715d229021f3cd15160e2ba42bb42dd9a2a2ba458383e6858f34545748b070fe2100449282c705ba1a4c6b34407962a101a0b3cd15162a059a499cb0715d224ca496cb151259233e58a88ce8eff34543bf47d39a2a1f4a2bccd150af10f5668a8ae9160e1fc41ea477795d22c1c3bb468b95d22c1c34543f59a2a2c1c57487f107e90ade57482b68d332ba4583869887972ba458383ca875f2ba41d740ed95d203b200ecb0700390f765838ae907b91ed658387b486872c1c1a18c0d1841149658a85248adb2c542b64b359a2a347a599cb0718152cc65838c08965f345469041bb8376062a596c8a10a16166a595c9cb08f2123c23a4635894a288a25ec3c9079a11d2020c635097a1392015c04100552ca6281805d127d286e4e58475143611ba593c379068928061308b0a869f0d1c500834e964b098449b4b2386f202fc1a248cd8df223321c7c125071d2c860a4880495431b3c049848715412c7e1bb80bf06892c7609586ca825f04bc1c74b1b86ee0d12470c45f11c2027e1e0809f08bd0d364e389cb08f211d404e83c8860f2c1c68a8ae9060e1dfc514834c92172c543ca890a87d712a41f54b198eea1de63bc8384962f127435989ca945328a46754b15962a272470c89891c352c5670c84ab1c352c4e61884f496232c2c587c59f148e168a586c0c106f20d1247fc1f911fd24de35f87010b36056427444fb89f624da585c6cb09d21b3a09cc12502712c264e287910c612c1e5ff86a318012c1621e882c9607272c23f846e960302cc1ae834695ff272c2508471939611c43a34ad19ab22b4257ec4a707652bee3cf8af695f31b94211477b93ee370a315c2470176087a0b2c1650c5502363bd858680df02340374af78a26201257ac79f100927d618c89f506352bce5748679137e07545198a4095e3091c05f889495df091c0b082290152088a576c81d02520622575c399106d238e05f88e295c32b84574cb2901822caa573c9c319ed18c64e288a10aaa18c2572c35b15c702ac1a54471946e11c2570cb5301d92b7e1cc88888e371d8438d82208f9b1f343e8859a86930d541a4432f810e0cba56ec51501f12b6e1238ac895b3271c14f827709952b5e192808701f52b5609589ea95a70e146208c56865f0cbc07d4ad1947a36b2567c5f911a52b364d28a3c91a7130c4698317010e0a7a50ec6d714392b2e09283c088af27142aa8456827b04f408f45778fe215dc16e8925058e1a4c6b643858fe20e121f3c7f107cd161e3f8858687631fc41d847bd8fe21ef2178c7f105e10c1e3f88306869b1fc41a64ac986ee023c07d802109852b1e4e3847f07260f2222bc9c512ce184a142c9c7053604944e38457075a1372137c28504dd017636786cb0b320524274405b80ba016c0c54ac594ba101c6d48dac950715545414ac3848a08620eec0bd009200aa019c03303ba076a560c08f1441011618d804506212afe24e84ab0e192af64e4897f0bc2096a12fc3c5086e097c55dc507137d2ae645085070b352ade4e58967104a1c3a55ac2bf08a616a2559c04b11f12ac635a8d3a955f1b1c62249d1843a16444e8497b93961acc4ca897b0a192ab625883890a0a22e2334c5110cd127e621e81610845268e4d189f911c5186e30d8a530ad12aae6dc83d31b752aa63f88db90ee6310462b838519be33cc6848d1f1a5e350c6ac8a3d14ba370c3fd87750ef6161c3be877f0f021e146d78dbf1baa1a342408525115e15b436d8681154f37446d48786954b372c6e688fd15252a8e31f8a490c792a8609583c0911b045c08d888c953f153435686ca8aa3144433a866688e711cc4e2405f80be0f22239c55108e52a763b086ca87d7272409f83ea8c2f33fc30b8d008bfb174437c86710bf92a6e2f085c89533121c23f870c952f023c1bb831091171e444458718952b16bc28185988fe331943b08c6285c71fc41718a1717b90b8e1718bf6942f2fa45f58a1717a52a4e6e589df1b992a462c18846951f1aa44b3855502561d4c3654a8d82da0a820bfc17f03920a720dfc1bf03762752545c54b09812a261c180bf06892a1e0b58222950b0ddc0104a8392ce1d743558a4e8c6718bc31986ca87430af41d0838e950334cc6e98d471b86357452589f694db2f043b789bf17e62fd40e08bd30ebd16462c8821c943b020c15049ff9312127438f47ef92fe1a8442888cd0de11eee6ac8d5b0d6a34ec3c047b7816623a2110c21b13fe08823c9c7bb0f6e30dc61c8c2f143a308a0d1c59d0346166a384c9cb09da29b438446af86ee01a435746378c6e271a014c9c708be062c0c2802907591016202879287b310143f74385870a0f621ddc3bb17ed1fc61718bf88f271e4c3f84a5d8f2636ca34ac5771aaa35b21f3c401124a0b1c16e869487cb0f9449283e719d1287e1f28ce493870f9467145778aee270a201cd71080528460778a1e92e325c44e441ef8d4607ba2acc1ff0f4a156452e874092b710bc4e34131904a2842090c1210261208641089be872b1f1c4ad422f8ea6)))) (q (q (ReplayFast.packedGroup 6 0x12ee114815309752fc6076875e97df33dc5f6cd0d15252f9e1ab834e979702243894361857a0d825d1c49d0e8d2e2e60786c717151e1e6d78dbf1baa1a3424083e907162e343408dcf1ba214d46d387868207040c4e34b5b8a2a1992502ca05138d2cce6a48d5c9663010c1d64a51811e0552373c7030dcd07665f481d917d51a46348845517411c665288718965f04640898472951716045454b2797462fa2592cbe90cfe2faa445c37306891af64e286bd16490e86008800d07411ef64e2889b11150f963de83e485e30bc41f247bf8f7a1efa292c2f10f7d0fa629283e887b714941ed47d3965e1f4a577cb2f1a692a4e5978d3287770eec59942e385c62cca1d8cc5d076128465fa8b30895712ac4c489c8934b09845ad49378d7a24da31bc3c30c6d248e0608b268d9b0b04366488d979627123ddc1e515dd0fae1f589c8806700cc4df471b823a223238bc437138d097e21a825e81bb03745084559820e043c38b43a38ab2272211ac7610469079e1d181e687df1a8c38d43a987de2722090c3a9024118a63dd89a482ff050c0bf43bf877e271a205c9230c522752081c1010206248c5498aa908160f0a5f2c923135d1ac6358855f0ed20bea5f1c08901e12f862af88b693071da434d87488013260c0044bdf98821de2475cd4911d52a063f98d0d119e2cbc5404bdb83ca091c1b04bd98bc21a743764bd78aba21da5eac47f08dd202e4098511101507d60fa874291a31fcc4684a95952a275a5e8c01d0ee522be4fb8dad1b8636fc6e98dcf0d1a1a044574bcf93ee36b46e18dbf1ba6373c2b6c68d0ad90f460f28af0823f00a422f899907a2083408f43018602100a5e6c9bf076a0ee44f4c18b13d20622536ca6d16612eae258880296b30f3c5d58315000628743c8889310b128161fb8a04946f1b1c620449184c212440418b58867b0a4419e4a0595520f0a36dcb65021a2d8a2b6c4810d02149436d83e90ada0e2a1e1c3c3138d061e0c389cf146d0f0e1e48a0507852f2e2a9889913652ec6243847f0c2526160cd80e503190e163e28579184630bc3638c451b52271c6dc89c91a76305c5078c5d0762270c67b8d0d165e34cc6a387e1014e2e0462b8dcb1b9a0e1447e841319be1a1c6798d5d1a12292c4c24151887e11f40a844bb8496088a0a8c35f046612ea09cc15102712a4e4e3810102062ec4220440f937e372c6e6840911fa103c208841312462e7c0aa876113d2021c549881d0df6273c04945779a4a15da5e4c791101a1faa500c48708fe28025e3c98912fe11c25e2c45517012f0e4e887610d9d2ef60b681490cc92eee54a88f28cb3372c6e6858b0826104432c41e782a2079a59ac9cb03ca11c2079c08f04a603ca4c2c693166a261451e4bb988220f22571c37715c52ede52e8dc2976b03041bb8304974b08941114a378ec227aa1dfc45f146e0efa3f8cb3f17822e9400e80050fe1167e2cf859a97670a441884bb1825223825d7c8fd13bd0b3e05982ce973333cc5d04097812e0d2a196c37717310ca66a78d5106520cb44ea4bad81d203ea5bfcceb08aa2dfa5d5c3cf079a0ff40224ba998b60ec25d3cbf316612e9659f8bc1137e0074200892f0ce5056e0ad813c9747164c5f54ba19a122cd256ec3770ed2178c37488490156248c0488adc973f25dc2208b14973b1d7c00e47af8f5e35620ebcd4f1aa20cac196832903ad2e6e035829e9733022c188438991420e225cbc3770e060c125cac703140d29163f98d4714892e4e00e8c18852701a4188829105252e4600e8774971f0ddc05f8304971b1b6c2b64b8b8eea02325c4cd43170f342459a8d2e970b052c4b84b8397d22fac0ea82a90cfd2e0669d8c2f155e316c1d889c3185631043e18cf718ae34341c28b2f19be1f4c5bfccf302cd291650188ce92170014339431b93ee381c485409598ae0e12022c31b008a0252485cdc31ba61a344854925811e1b9a34cc7531249161e34c858692e325c452240b7816e022c07848d191a2233a5bec41108260a7a1c4c4b107112dee235879d054212c453987910e4d2de63b4856495d31a8c4c547bb9a62350c3dd8ae91ab12c5604381548d9b1b3c3668761162918a612180f483cf079c09c40418c5201025bbc5d101252dd6092808b05352dce04780f296e3121c2374b6f92de25b44eb4b6d900e0a725b5c35f13a906d637d81b496d31df43bf4b678f1e27625b0c69d0d3e0a725afc87f13652986128800a86930dbc1a447a19396259c53040618432018410d476d93921e845a840098eda00225aec6a304312d6e3ae807116b320e41504b578bca134a163c2c707ea34ec35a878496ab091c05f821886a30d741a845c98bba172258ec3c908be121c58e4b5191f61d0a5a7c0bf16352d3605f88e48ce326fc33885d10c7d2a2e3588a8a969702fc2784501937e19d4280861e93cf2f4c4f34b498a2213222cfc1590b3d2d1e15e87469517157c5454b4581ce03940c249e7856e279a457c4810db622ba195c979053e353c1958d5093cf007446c84008d0f353c6a8897913ce17ea33fc67f0d0e0a825a1c7a510090e2645c850307112d061bb890c94770ddc1a246ad84c206b415046ab914226ea296ca3b0b42142c0c244918d561ab44dd402b892214b200dc01b00552cf609284e29677353c1948d509673140c59bc1490b31) (q (ReplayFast.packedGroup 6 0x75e6118b8a813726fc51c83e9137e026c21b89c68137026c6278cd717820bbc171834317a62f74570875f142230743c985251bb626fc0b08a39008a108c6b289c70a6a36a4363844b08aa313c6758a391c0a308c4b98801181e305c5c08dbb07c20f7c1964159963a09443b0821c823f0f8428e83df1225026e08f8a39137e271c21b804513962a3c1e0845f079e0f340eb89671142272c35987530aaa115c0ac82610f1e1cec25287090136071c37c833683af0b8418a41599142155438089f304c20564585411f91c226fc51c89c71bb6116c1f48cd7137e05841148d251472271c21b85f71b52308c5e082ef05c60d0c36387b9008a272c4b3844b08aa33ac2248e051a762f4c5ee8d6516a60ddc076811f0ebe2004508808b15c6307407d88a306be30bc44689dd03ae311450787bf07621f144e1857919ee1f5468680a71526351c6ae8a4b13ee24b41f083df0659277660c8555003a09845924975811603ea08fc0b3137e08a44e38125023d25ce4e385351b521b1c611812508be2aac5c08c0f182d115e450845691c30d6c57143e9856a27e21c5c3e9071520e604380f89017128423b47798ea61a6c50e88131651040e02289bf138e0e6421b8103105a0b0c16282bd1699040e4df81030ef201144e38399086e20b43d6c377100206a40d580b6883b26fc4e38399086e1a6c2aa8753163a055c1a580990f5a2a3c1dc841d08dd1eb64e389bf0782027c23e8aa9037e01940c54779938e0e6421b869b0aaa1d4c55088a1054e04941e08a4108fe2ec413089eb0f1e129449b4103808a26fc4e38399086e040c4164639812205522bbc2bd0975040e0558377020506561618c3a8207271c4df815108a211140ab84370732040c0aa808b100204941e0845f179a065c0ca81268a5b1fcc69788cf1a92280a27ac80b17ae303225ec6a30d521d1a118c4b1182906d62aa87531541026e34d87690c1a177426481b512e501164df89c7073210dc022809b08b60b1416182bd019605842aa87cb15be27241c684bd0f5208843b085e3130e27ac3a1812b03e20f0423f8230897b26fc4e383990136116c16282c3057a032c1e889c7008a26fc1cc809b08b60b0c16282bd181e2f041778bd317ba058461d8ae10ebe284460b8555056a335c56f845519d6376c6b280c88197259c5b840c99a76313c4df89c7073210dc507809519be33cc5d08bc105de0b8c6078c1b186213d45d489c319ee34345778d470f62292c6d483430f2614943e287d30fc2029c3638c2302c22d4c05f895504421fc444a87610456032c4f5812b0782238423f8b3b0aed026e04d8045071a26fc4e38399086e1d4c2aa869b15422724064848712ce11bc58f841d85860b1415e40c98df61be43b487530aaa22844e389eb02560f0423f8bb104c21af43c782a10b0221140a5409b813628bc056409b938e26fc0a8804513920e6421b838d0d361074243896714820f0c50d8b2b08ea049404d80c9095618e43b485e315ba1a0c374884106ee191404880ab0206200407c82a50a2a12f220ec9c7137e10dc0558ae31636107407244bd96862112072c0e515a9101e3b4869b17e90f6e5af84b1127e1444150846b161108c65af84b1181507663e58422808b112c4df89c7086e0e642fb838d093a12f40ec88a10aaa0ddc11883770aaa22844e38399097a1274225838d0d361d4c0418aa1163a1b2c1e7812b078211fc13088390d7a12c415080c10006144458d80450f9624fa118c161169e02fc3e582c3058a0af45d1860b04361a844d982610ec214b40418b1d143a12c45298b5883b3376c4e389bf02a21124221839903b202ac047837715c62c6c1aa8853140a00ac1208be483b3271c1cc89bf086e12f4225838d01560ddc5718b1b15ca228c3e5841d05860b1461d869b0ed207645fa8b5f185a16220ecc9c7137e10dc1cc85f7089205440558b1b083a110c5718355140a08c40eb837715ca3494225845519d623a466b86c717820bbc1718c0f1836308c6178c4517a62f740ec8ba7182e283c1d889c319ee343454983430f261efc3e2857905860b1461d849d0a6a35946d48d3b1a8e1f840538d5d149627dc3fb8b5301da1d7c00e87750ef2337c6798ba11a5e350c6ac8a3d1b5a101c6e28e071ba61a3424083db0f5a2e343408dcf1b7e36ec1f089dc83af26fc19581d712e912f62438967097930ee15e82ce98731b1c3bc4c378a262a4254bc2910f522a5a61ac8b118192d7e2a98b5e981724fc4508c0a8c731f2c1bb844e86330a4418c452d8d42155445086fb0db206cc31c87610256086c060852c986707b40f58800985b12c45294c2985862e544004c279ab2100a5ebc46b17ad12ee05484ba960b0ad45824c258c52100a610ca1f19ed307e6ad8402814b07a40524c158a222012609c5550ea6020a5fac5d70df22fd2608ca0707553036258879d14a7144449f4901908a2402379ca530de5302e2888588981312ac4ff82910dd2024418c4c07857a08a41114c058d3623340494c038aaa1d4c4f547738ee628da56ac0e70aaa1d4c56a81849803211414e85130ed20aea5ffc69b119a1b525fec5e304b5031615a80c3018a0eac4fc4bfb87b61eb25fcc9cf0d952fde2ec8742817702ec383454b8a96184a5fac6f314a6224233eca0f012919ee33d867d13ad2fce45084fd13e5) (ReplayFast.packedGroup 6 0x764606425b8d8e308c5e082ef05c6303c60d8c2f188a0d0c3dc8c4f17520f9422a8ceb0f8a335c4e18cf71a1a1f4c69d8e07139236e45e98bdd137e03b43af8a11182e283c04a8cdf19e62e845778d470fc21ec452584050d26271c51e84370c521dfc3be81d7003a1fc45f5884f006619646d48b80819309b44df80c904a202fc257889503da025a064cb8f01920afc5a740c9805227242f1804504da251448e894f04b61fbc4d58ceb10a214740cf861719ae303c5e082ef17a62f744278ba7182e2ef45b28ddb104a359453c8163137e2d3c16182c518760af459f8b530aaa0ebc0644473939225fc2f1851d1356052c1e6c19f0799112e37d8bae882b178c0a587ee87b7313c3638c2317820bbc1718c0f183630bc6228ba919ae270c412837706861ee41f28d3b1aca2f4c5ee8ceb08aa1f1467b8b531a1a03b43e9875f1422305c507809519be33cc5d08aef1a8e1f843d88a4b080a1a4c51e86290efe1df40eb87f1112e34941c2426d971e09b415f80bf136909b602289cb10560e346ed8163104a34ec01489c912fe38144df844b08aa33ac66b804513960e346ed8163104a34ec01489c912fe29e470285e3137e251c38e825b07b609443b38771017e12b410e83330ec21f2c20d84151142155455086d901060e2450e86fd04f209b454a444b8c4612dc0a181330896094405f84ad043a1d8445089f088971f2422a8ceb19ae27244d583db0c8a2bea1edc6c718462f0417782e3181e306c6178c4506861ee46278ba907ca1f144e18cf71a1a1f4c6b289c90bc62f4c5ee87ef109e2e9c60b8a0f012a337c6798ba115de351c3f087b1149610143498a3d0c521dfc3be81d7003a2b843af4351856a0d420bcc35506e20d2a01ac867181900a60148035093a0f6c0f681eb012f20045a74029806a28e45a782c3058a0af4014404d894a2fca01aca39139626fc4e3845b005226fc4e380451396116c04b820d042a1f2c4158829108a1da40bc89b10a262a42014c045012e1f2c4158829108a20942258377017e26fc4e3843702c21da4153817918522004103803501f601345478028889726c42898a9082f30ddc15385dd10021324045851501e1025e022809702f22544351849d07b728e43a34179812e1a844e5416790d221bc435886d1012191451281788137094405f8894812f271c4df809b1472116c16182c5057a2e8c4df809b1472116c16282c3057a01144128a79129e252c55f847708fa155421b8161147202fc11088950ec22c741e7809682b3025408fcc17141d026e04d89c6812f0ddc18a809712b1026e05f8045139626fc51c83e90896115466b843702c233ac6ed8535104a34ec7028555023e0f4c0ac809a823f313c6118bc105de0b8c1a186c70f7214943e28c0f183630bc6228ba9138633dc68687d31b5235945e98bdd1b76059c6798cdf012a283c60b8a1115c21d7a04dc377023d01164df809b07b627244c385e3008a0e344e584110ed21acc26886b10d06067c4e3843709ea2a3c23944f59392183c42284b70b1d11ce4e485e3130e052c30d83cd05420e7c3b6845e8823272c1c686a1137e05844e489c7086e02fc4e585e3130e10444b38555073e0c4c286888707d21f2c3d48bc30e861be437d84f5071222ac454827904da23ca1f9c5f708e50f6e022809b1396260451c89bf138e10dc4b383f30d661c3c3b4844b12422a2c547845f07fe1c2404d892108960fcc02289cb0d66259c4c0870f01562a2c60985550ea60ddc4f589ad038e24a41ed47099142304c45885550ea627ac0e3892916f6045c3bc468588d61a1417943f3889633ac22a89bf14720fa466b8c4f18462f0417782e30686271c21b8161013602fc36387b90a4a1f146078c1b185e31145d489c319ee34343e98045139626044b386a10e1e07647028ddb1aca248435a8bd317ba15541f989bf095a094400543f395c21d7c5088c17141e02541f98c4f04a208745a987610fe21c2458e43f3911a157c5a9851d0fe20fca446cceb08aa308c5e082ef05c60d0c36387b90a4a1f143e9898111622fd4258893f16a6144c3f884b707e51c261e983f28cc31acc38745f78f221982208c9cb0d422ada1f9cda9138e337c6798ba115de1f74053892d13ee292c6ae8d491a621dfc0eb877c82f32fd461a40b186ee02ac1a5409b808a05e404d80b1071a27242f189cb12fe1acc34189bf138e10dc4508a8f060d0f3638e825b111e0a82183c9c913961acc4bf89670aaa1d4c38789eb073e22ec45e845f094a24dc3cf8b5082f326fc0bc8437138d05e602289cb0d42026c02280b1138e36a45e082ef17a62f7459f8ae10ebe284461182e3183a30bc55783430f26313c5d483e5137e05846ed89cb139225fc6dc8e051a76303c4b386c7182e1c3c507839f012a0fcc1f48a1f19d6335c22a8cf719be1f0c6868cf30fa62e845778d470fbe1ec41ec8d651702292c6e58dcd0d2623f420888fb147a2e0c339862916a60c1a058c38d008a272c04d83cd139217dc4c989950d6627244bf86830ed2178c268819f0e7202cc0a5856906ee19ac4b882a1135a07ec45d88bd180205e428d40af91d20ad405780b115f105e60bc87bc8bef272c359897f12ce14321e6c045013626fc4e489cb02c21a844e3843712fe12b412889670e1e0e7c18987cb00150b86161839b0845))) (q (q (ReplayFast.packedGroup 6 0x10dc3bfcacb138d03f607e88388efb177c480456d9b7236bc6df8aa71baa15b21b1c36304851de64df843716791dce3b082290b3500ee02b803b062d1db660b8c31155d006600c8013010e130c18b45b794fe16da1eec0c106890e9e57087ab17ba2e9c60c83dd146d0a364e4828d074e0faa3adc157086e0b8239ec9bf0c020c22391c68715a10d061bb88010682022c0aa471d8d3a0d3c16187028e33204c52d4711833a20ca345c68b18711c2607e8b148dbb04ac42b40d993d226fa06ac0d501b206122f9c39f07321c3a2adc8a10be515061c8844d085113060ce854084b7335c12d44858ab613020eac1d5137e19e221fc09101e10dfe4e586b31399090e21f848482170c7c1bf40f5875a0fdc0218243021603d2366c2bf16191a761bb834a8d2710dc46e464d9142141c2cc405f80be0f0231ec4b715350d8612583608c7715e43ea43958eb60e522fbc23b1195163e47986d48a1b154c5ff44f5933a19ba264c99d0c3d12b633a863a815b0afc0568923110502b615f80ac88fb259c2c4443d8ba218f40f98092885b1744602441d8bc226da208c9cb0d52259c0d2440f9142141c293440393961acc53143f1939204fc1f843ef82d610b21cac89f07290f6e326861e8743272c3548a64872b264c4b1871085032284173809904fa0a041b343858a6a373a1bfc73d13ad0b3e3528a4e84231624235871882df05bc108404b8096094c16743699bb61a3209ac13507e10a0614083688657126c4ea43078ede2e9c33c4305896e2762167c37f16e509b669d86290f6228f42018bce845f05bc0b4829b0e062f8a108c169053507266078c170ee5070645d8394834b143453e84ec832b31041d8418f93862fba072c24b016d03262c18bf2809b2b84064402986aa0dbc1a5401d937e007421b89c6803b271c00e804d14260e642118377009a0e34014801d14260b144df8451088a1eb409280bf074210740d28574809b271c4e580e5105220ac00e844d1392259c1c680290d66013438287230e76065400e8a13031d06565f98555114226c44f586cf157a24da026c44d1392272c45e84b7009a284c0c7c9bf04522b8c4c240e5803a26fc4e5838d00521acc22689c912fe259c3878a13138e10dc0c7822f1396259c0728ae2831f34ec1c689bf003a0704014818f08a611344e48db913961acc50989c7086e36a43638c2317820bbc1718c0f183630bc62283430f72335c3df8ceb08aa1f146ed84511c0a06541bb876f174e305c50783b1138633dc68687d303920842117c8bd117612945458bf3096d08464e589c912fe1acc4b3850d0e761c8c38788bd11762fcc2aa8a8f11420a7436783070dba22da0e4c9bf086e359411480b3112e2084062834b1a4a0cac1af8a930faa351c0538d5d149627dc6e187fb119e103c6e9419596a603b20c7c9bf003a284c21e8b05138e0b841ce8b9680530074226802882a708a416780b30d462742062c015018900a64e389bf003a00a40a98399086e116c17082c5057a2d320c6c2c503290316009801712ed00a64e38029003a313c3638c2317820bbc1718c0f183630bc6228ba9137e0704570876f174e0d0c3dc83e502a62ad467584371bb6272c350882514f235947028555171e335c22a88a103360e1406286cd1a4a142c32288430fd602fc3e5833282ff34343e94029937e00746ed89c9139625fc70286a112ce1c3c4e3839f08b620dc3e58411189e26fc0e08bc115c21dbc5d38c2305de0b8c60e8c2f155e2ea46078c1706861e4c1f284531b521b1c6b28db9139200a40d48dcb1b9a231447e88fb017e155411786d704622872099c7770d8e0232065ccd708aa337c68687d316fd03263b78ba6818b06344e78a9c808b1d842aa86ca805333ac6118cd717890076062869b008a031401480c9139224744df86a301360aec350869d003a144c206401d9c0e376c00e8a2f169d00761bb8d3b17a62e3c5a9801c819326fc06280291392247402289c70d4607240c789c90bc61a8423889890ffa228414e817f02660584351822107de08a44f840c5818a00a44e48045019620ac06440cb842200a44e4891d008a26fc0628769138e09b44e5843707320aec2898161169e0b8416282bd178e032c1e684df180509b64e482bb08e6144c25b4211818a011401489bf0c1e18344d889cb139224742f180c9108a084410189ff138e272c21b839908e230cc42040c98ed2178c152817b0dd226245a789cb083620040f58746818b032413689bf018a0ddc18243cd9392178c0a581678dd20f3437840c9819228bc5a740c9937e00a44e4891d019202fc5a9804504da2f4c5a783770f960b0c1628ddb02ce0af469d8895003a0944703894f08e509b602289cb1c0a00a41bb8ddb017e0d1418282bf07b5007666b8c4f18462f0417782e306861b1c3dc852508aa33ac3e28c0f183630bc6228ba9138633dc68687d31aca2f74076875f1422305c507809519be33cc5d08aef1a8e1f843d88a4b080a1a4c51e862904b6075c00e87f1125e213c44b85fb0f5d032613689bf0192094405a8251017e12bc04b40b583da02d444a425b99d611545b440c981920ad45a740c9819209b40228029017e096c15f84ac84b7058c4e4891d137e096c5fa898705f6271c4588867086e0e6423e425b9aca058c6ed8b5304b512b61bc834488fb) (ReplayFast.packedGroup 6 0x1fc38943818bf21f6a1b6c48708fe100a013c9c7004e272421b81610a810dae4e48391089a263c1f681350882010c093402d858a00b21b3c2b507dd0c8e15a8b00855f0eac58d425d8f961702101c3810dc100f60608377068900ae21b8540804f03040b08203004e09140f28223045608945a7803d1002022404e89c7086e0e64015842903cf111422889d4830f16f42f7409d86e20d2c04c8a20807f0dc41a9834a807b079c4e340278406009c0f681eb012d009e01389870e661cb4060820302c2092c42888b10b0616044e38437073200f43e582bf056a1ea4258803f04ba2c0c4e68429138a0e344508805101214541c180f101221bac2f088c7053a2dec1d18718807f009c4c3820302c2092c2c18581138e00f43d48399086e00fc2f080b8807f009c39689870e66030410181611162214415f84b10f521f2c1cc843704460894115873b053a15ec4e28a990ae211dc277855907920274214838d007d02e64e68429071a1c7a01fc44508a220244ea835314d500f61cc845a804f080c399872101821cb40b0832306da10e401380c1055e080a013cbb51266092c58d87cb05860b1415e83610456271c4e2855506ee0e645958bc708e211bc428849b090e1b643658389025618bc05c8099004e0d9c0df836b030e00fc01e40b9817203dc46780910bca1baa231c2bf111510e621b89c687570e9416182c5057a1e1a1b6c2030646030458d82c3058a0af42b889c68647080c060816106da2714499835906a62c6c1bb82c3058a0d84112832308c211ec2318a7f0b6e10c4214432384060db40608b1b058605841628361044a0af41bb89c512660d4c1ac83ab058a0d4c1ac832305ae304423b849b065610c4222842887570eac247832b08ce111424d835302c210c421443ab88ee0c5c04583aa86db09744bf820301821cec0b0836d04060304157436d8b062ed44998b1b05860b1415e836113de08ac4d882a7068230a404c804700fb0bb403e42af963630cc25d425d917a22ec25242039396080c45e88bb0949080e0608203048a058412e82230e9e078c400837707b90976114820b0456030410189cb0e661c8439d8377011e2acc52888630a2a0db4101808f06ee218c28a80c11566249412285430b06082c112822b138e10dc4e587330e76058408780010b961e943d089c5068a24cc3e5835304ba25fc21c85e5119e281c03982d7062e129c24b88b713aa1114362873f100a2df4157436d894a0a9c5da893307ba02643e58c290aae011c03e82d709a22614276892312ca2584434885b10de12e43ff8811122a17d402084bf0afe0db2268c2a706ee30a4122854304ba25fc16b89850872177a1b6c5cd096101f61b3807900fa0db2157c815055d10e638f891880cf019c157425d938e10dc2548391159d080e4e5873301821cb439b873b12fe1c141bf870d138a060c018824b10d6160c4b286c1028a0a74277820303fa24cc1bb88a70bc613443788091033e191407885610fd2246c28a8563100a09744888438919f0a6c372838e8d83178454d86c10de113e627c82b98a1e0ae22d1cd2f1a921f8405387f30b46233a491c97d124629a438549d9947a0c9c6ac48078c12201a3edc9c7053e0eb43ed49cd889a0e9421449b5938e10dc2fc49898a920a723f4c7e90fd9261614887a913e924ce0608377069524261ba83b291bb130c13b82f68657123c19541b9937e04a40dc80d88f43272c4d887a091472b8446e4401926610044df484788920fda3e8c7c9108d1d6628387590b491f3e1cc89c685930e0c16484d68efb145412380f08d7b1d843a9821a87770eec5f482e305de2f045df8a1517d50d9e4e288a306cd10e64e38439121113263e787910fa21322310c6c10d79038e071877c87e7271445083f2842308444e24517923618821e5c0e30a2d0e9e1e583a68c7b038c31e443d887a26fa0bbc177137d08c608a8230860b041c18249738f960d124b8c60f186d258e4138be0922f2d7c4e247879746272a22bc4571389002648b80088adb1e1c2b6482382362cba2bdc82316cd13b64e5870d14f613b222ec57b13950d8e306845c846708cc1b146f38de61bc221fc251087d0e564828394838320a40e0493d904e2a2a1bec8a706f90c1e1838a6c924729d44e545cb81d6043c4e5897d0b9524861298542923b272425483ec9227129c24b81be9043173c41046c592321b144e44543811e2a12242c5430909145e28b85c891f71a8c243893d08dd1926255864891c32bf407448dd93ce1d1a0d2c1a51395232e3e5859c916f0d641a981be913f0d641a983f6912f0e0c055834a8fb709dc1e147d98fb612c43ec81a2911b055c4df42df92ae1c1a16dc2db05be0f22443c9bf0b9e250a436c9c707220fdc26e469387220afc349486b857e2c8a01ac55d00691fa652387e88daf153c36b485780fe1f8a427c24712ae08622e9c0750ba5210652b829a8cc3272c4bf86608e9723cc34d88328b47374c6e189f714960c9c6ae459d878a108a17ac74b0b4616742ab88a705e920e65d3867914d91e5e0b184228e8f2f4c4df8bbf0cf22e72340c4ab13021d1a22ec6b908b909b669d87b1149636ec4e48da913ee370c4e387fb0a6a09b21c2cb8d0ada1e5c1c2868090431d444f2413593920a7c1d681348ffb356c51e47af827e094c10047ad938e)) (q (ReplayFast.packedGroup 6 0x13123e1c9cb104a0e823e0c82508dd1e8e4e2810304f6184a3d0c37706891c564e289670e291dfe0b085908e9f121c38a473f97a619e436747338eda2ea2220cc0f0ed906b613081ad13390b2e28a82cb09ad0fee1fd83fd08820ddc093899916611c9e11e8ba48e43110c22489d48e0f228c3ba45d385360af42e946f58f821f0c5148cf68de72b843af46ef84f60f0236ec2c3058a0af236ac801089d1b3e5ee8ba68d831da44264693871a113430086668d1f0ddc560461b869605e45b545fd985e31122ebc5d70bf917ae6758455173113d630084f48b9b15542d245cb864e27122e4cb17157d0fde1fb89ca883f12ac250870c86df107c4e542ad86de0ab22dbc923139515ce3a98572829b0534404457b854223342ae86f48ab322ec3d285588ae7153c587456d871a10a22b1cbd51395158623f84028247048c45941d594661a3c48581d48a6315242cd427188fe128423b426f937e181c4434185965a2ae40c241cf84e209ba097c123025d072e0e581ce83a7074c0f986d48a130a74494897084ef271c23f8b7d04ee1374279c129053d09de4e382771771073e0e786d089a32ff44e444bf8ff615b2259c8c30b911226363808c88730e442144403893a12221fbc49d0ae50fb6378819f0dd10fa60b086c4876305ac55a43ab8f96108a1d4c0b3018e220a09dc13b07510e8e05f8332870323f45fb437b8aba21fc43b43719392261c3d4874285f30af423b411f981e047a154c5dd0ed22334379428592ce1554367421d938a0d6c17c40bb848e2dca01ac2510ed20872011c3c5071a10a2010c4ab093a17ac375401785860f72009c583002e008c4e580350042272400980270e661c8439687370e7605844e38437072217e4362861b050a009c01a8017004227244e386930e5a1ccc39b81610d8a186c1c8843701820aa41b881d9181a12c41c187b3127e1454284820d049e08f453589c7086e0d641a982e510da049405d43718552009c01a8017004227244e386930e5a1ccc39b81610d8a186c1c8843701820dc41ac835303b2303425883830f6624fc28a8509041a093c11e895910da0f0c09282e901750dc64e3802113920aa439680270e66005c39b803502c21a4c362861b01820d1c53587cb18190a161d68ad9053e1374243836d000a1b7427782a1085217745a440bb90ae200201ac0211392004c060816104ae271c21b839108520b8422d8443058a255c383813d0456089440080890e26027403989d509060e02011c0211392008c0f2849f0c16271a012c8b10961008e01089c9074a271c23f8013086e0e041548017004e1ccc060872d0e6e058436686c503b2186c60684b107061ecc535893f05860b141ac83530a2a0af4284860b049e08f424689d5088610a200dcc0f0035008600b87330e76160c2c089190042009416182c5006a25f425b802302c2008401282c3058a0e9415e89c7086e182c1ef84288047172c14e80e30bbe04ac01185ec806b15844e3402581820ddc1a24023938e10dc1c884f28043009c01e8021058a008c2b089c6802f009c00b8021007a0b140118561138d008e2c085830e6e1cb44e4837712321ccc06084b713c611cc3be85e30cc50086161803c802f005c01e401b98461b1c58c4017938e0ddc16282c3002610dc1c88ad70bf20a1400ac4c312e9004e00b89c702c2030400a803d058615840098d27003612940e089c9072210dc1f6893310020b9c175877e8037271c01e8161018200542c08583004e1ccc3968737054e200400b83ed09a1005e00b89c702c2030400a80131a4e00f41618561151e10dc1cc847f07820b9c499401782c2030400a803d0586271c2b080131a4e1cec412898107410056162801a802700544e386e507d2271c21b816105c2158400a86e508b6200409284dd0852376c66b8da90d9a115401386c517a60eec1a18b5301da1eac5ee8839183a1e4c67586db1aca16042c1873301821cb439b8c0f0eda1efc3e28579002634ec19383770faa2b940538b3f13ce07241d889c319ee34345498d471aba292c4fb802108fe0af44f08a0b002d0086702892d096e0f4c4f18473048e008200bc5631391004e36686e508b6200415384a50f4610dc09284dd02c210a417081d9004e1b142c085830026000c399872d0e6e1cec27780171302186c1b6843911620a8425888ab13be1e2c3f48727060a217c44289c90dde278437b820b137a145c48188a4802f0494372816112ae27045ab88ce802b00f4013857b0f960304366858300061ccc390872d0e7605841d589cb07da260400a848708061c3427781c70bba271c36286d70da21be43ce803507061bac53b84be802b0fb43e583ab1396030400786cd0006009c39987210e5a1cdc0b08015086e271a00ac981138e0e443628015138e03041ac8353067e022c0108959078608341d1401594d60d2c1bd83710872255c04482470046271c1c8800f001a005c00a816114be155c05d802504560894298886d07ee275409582db092a12cc369457b8b02160c39980c10e5a1cdc4e384d19392246400784d10ac2158e25b84728ac3272c15e857089db022c54244d1848e150a25fc089004112ce37f84b2887315a4458879c87db030449983770116008407d820d05ae281a1d5c00f057a0e940608933093a281c174847687470b9452f407f80e6) (ReplayFast.packedGroup 6 0x26c441589290362031c01487cf026e26fc27f82a302d6003c113822d138e004416182bd0b2a079c214895b134217dc1958908802305ac01487b7089e13ac4168421068e0dd44d0838d0592229c2ca82910fca07b40f5826a801f05ac1518361001e004404b41b1937e13fc4a88a79114213ec3db8bc90eba0a142aa85a501061b2c0d88b0b0712187415c44fb937e20a44158a7912a2228422544d5937e254453c882b1052082445084630182112e3ae855510ea13ec3654419954626fa20ac64d0b7a2a321e0c9190cd10e162ef89d2862b0f0c55d8636860b051c59b40b993ee36b46e287f70171021604283c682bb057436a41f39232154418582a0812726fc3a885d1012607cc31f42818ec61d2a135c27b108107a61ac834a833f28cc36d864b0ce502e64e38da91b5a26443468481070a0e2a039c8a7069500be4bf80c1050227142c08583163612dc1bb8933033e00bc15385e1100226dc4df8157138e0e6423f843700e60b9416983d70f5202e2039c3c102560d8a017c0c116360b141618281138a00bc250881f0c16271a017c569094a067c14089c51266229c0608b1b0f962ed42c08583096e2954359897f138e0e6423f802f03d217942ed830505ee155c039815702d210644df83410782141c095841480e700bc14089c5138e11fc060897f0d6615a42c18a55176a2c6c2c084b70d9a24cc0cf84a503d217942ed830505ee155c1cc88a70f9601cc277879b062a24cc45387cb176a16042c184b714aa1acc4bf83c5086e26fc28385190b321f9c13588130962061c2ae85a710661dac395831f12bd0c561e0856d02560c52039c281138a271c23f80c112fe1acc2b4858314aa2ed458d8581096e1b34499819f03d217942ed830505ee155c3d288a70f9613540fe878b00e60f1421b89bf0a0e14642cc87e704d6204c2588187033a169c419876b0e560c7c4af40738aae271c23f83990f960ddc1e083c90ada04ac2c68557011601cc07d86d308961d022c6c8010f5a26fc36985070c8a2334590859889ab271c23f83990f4a1f2c3a2893b09660f0409589ea862b1b4c32288cd167224fa182c9c7114e1f2c1bb827b0ab20b94182893b09aa0f5c18a84b3878a10dc55d852687af022c2598a06862b271c1cc856d0f961c6416282c3100216344e3839908d2016418a86d709ba0a841eb86428b1b05944df86d703f312c448d41e9850227144e3847f073215a43d2819f1266229c0608b1b0f960ddc5da85810b0612dc52a86b312fe07a413d855905ca0c1449d84d50be215b401181f90b1a149a2f8c71f11da100c07d83ff01161b5c47f8801096201643f684dc83d327144e3847f07321e9449988a701822c6c3e58bb514aa0bdc2ab81f9078207a4095815702d226fc1a085070d6e105226ac2c306ee05a40b78c29011612ce2348316882b1b4c2cc85b1030d07e652a83c5086e26fc28387e70b32204c26a86f10dda1c940ce8a2a805f12943d285810b0612dc01785e313fe2462017c281138a24cc16983250642271c23f83990d9a12943d2819f114e030458d87cb176a16042c184b70d6625fc0fc84ef0f36178c01782c302de106402f829f000613b412887ee805f07a41e28437137e141c28c87e71026203c3f7876b0ec61cac18f802e83f30b4c45385e306ee12dc35989e30f4a1f2c18889c70ed2246444883ed0e3e08c41eb82a104be2b1a0f4c9c70ada10520cfc281138a24cc45380c116361f2c1bb86cd176a16042c184b70d6625fc4f187690bc624640cf84a50f4a1c7c4ff88ed074a07a42f185810b0612dc14089c5123225fc0608b1b033e12943d2871f074a27fc16282c3103e20644e341e98cb60fb40fc888f046221cc2f783170622141c16a82d3137e0f5c1e1419f896e1acc08782a7100212cc4e389bf073211fc21b819f03d2202a2b4c281138a030422f44d983ce268421441f992321a0c1f684f70ad207e442287a511d9117e1bb89ac882b23b438f83ff0791067e48c86b30bc61da41f689c7021e038c306812b033e2e141ff83c6876711441d9431d83ce268421442898b6216ac1c342818b02160c14081c1053a12dc20e89bf12ce1acc6098c0303861acc48c87690cb6009c009819f082a052c26c8b088503271c0608b1b056a07042508a9706ee0d2c42982c312ce023c359897f14160e6423b80a110ee03bc15388bd0bc226dc4008c29137e155c21b831d0502055c05c42818be224643b4884501c60f5c14482bb0256145407c80d10502117a2f8c1c1108a24642f8487783821292434c919180117c62f880c90a2603444348662863b0ddc4e2832d063a209444089b290d309443ed416582ca233a3f1c35b15c50206039808103c61f8a22ec9cb104a260422e4305821e13bc18248638c3e04ac1e283c090b710dc0ab84288fdb0f1421a87ec8fff2d1c4e5414d829a1ffa2bfc5530df621fc2bf48578a0e068a308c29d054a200221cc44d087115be30884288077021c01d8154833f246432d89ab12fe178c0a5819f0ad215bc47644b3853a173c259484d874a11da41dc8a10e3120e61e48815890e11fc22e47eb84f61faa27bc4b109722464288883a801b003c0068b94857313dc15c4275858609d209ec957027a0a6a2d0c8c10b4120262a88a590cd11fee3b08751043d1fa615a892a8fb70ddc07b44c58bba))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc2e382ec89fb0f142a044fb83da26e2276c6a901c1007e42b801e89d70af450444d989b200045a7849d058a070415e89c50c16271a26cc91911761e9426a44bf94ba370c25f44d592fe148a264c47f05f11316054896a89670e641e6448f84622e445198b26826f129c09b447992322bda239cd3b0c5111a60bf84530571119e102873f17810b8e5e982e288cb2fb41658453945233ca225cbdf11cd10ae15f80bf06e60d12210c9c50aaa259c28184fd092110564e2882b0a95102e30e89e487df0afc22983ee8803272c2508b3487c7079450543d79726236411643cd9002116a090c9c90e8604845834205840a2e9c5088a170de50f2e05f824b04310eee3638ad2874f1d5c5fc4385974e249c076438189de16da1bacb91124e08c21aac87d0cf61a12157c0bf055e272a1a1c6f317210cb63b486e8860f0d5420542f198560652176c6ab138903b60768ba71422285c5f842e380a62f74508873f17822fc2026c9bf177e19e402640578f6a015a165cd0f15250b266878aee8573343c3e942a99a1a2bba14bca1f19f10a464e186f484ff270c67c427d8776306a136c3bb183909ae1dd834284930b8c60d423f85c6307211ec2e3068508c62008774845b100460c420595c21dba101cae10f5503b6076876e83bf0f141c6842a83af2e144e441c9899226fa0afc6bf0c4104f60af813c83871a9415441b1874e1a2a071c10f01c5065e30087650e9a1d220c9c8bd0709064621a84b282bb1ae441041438bfe1312091c39d02e6048a09bc24f040504861c089c8823f274c4e4402189420082079c113046103662ae857e816b0e3416540ad8f9225c2050c69f12c502661bb80f280f720bc51140799362198202bc79300ad01a6114877e80af1ccc178405381da1eaa023cc230d8e17f201dc69b01de181c2e7863c803702b4446400f8746003c4e38437007621ac00d882506ee20ac41482b505860b1403e8047105600ec414800f003601f442289c7104a0ddc4a2894f12a2252c53c80ab01621da402982c505860af2029c7bb01320b1416183770122022c374815d0bca233a023c509054e1c74381829b09da02dc045804f01ee0144029827f00f60a5c02b804705da01e202bcc2907ae015c0458a0708d201a202bc46908ca015c16c827d0d120a4a04cc0f1013214542e48a2c813302ac1bb80f101ee081428a80d1109227240908c2880fb02d405f84af100100ee00781570076119c06c800f014200ec24d848f08ce006c08f894b14f2253c2e489c9005e2284234815705860b1403e89c7086e216c547813706ee064c0cb8098826f062428589f281b3108c21b89c6813302dc0b2407d815600a4058835f037e271c1af8157086e004406c8101024a0d0201dc825001e006c08f815706ee02fc5c783a3069600ec16182c50aee0d8415e80c9045626c415383411852026403e411f816a2d340f58096812b0e3422686628037003c4a88a79017e2d3c0c8816105860b1400d82bd008a155404a81c31362050c09b40958496003c435894b104a2d3c3e5894f02c225445c78191058a006c3b082c31876091c1288945112229e436c89c70d8a335c0508b5301da29b45e082ef05c630746118c2f155e313c5d489c319d633dc22a8d0d023e025466f8bd30ebe1fc40eb869115de0d0c3c987bf0dea1f4c69d8d470fc2096c6988d431abe3594525840507120af46ed826d0362178c24e8b848363376c1e283990d8a10a413683cd07c60f8419688ce832320ac1258829040e083c1bb80bf0696229c1238b8f169e1f2c12880a1128a253c4a888450a1217741e583ed0de20c3409581df071212c41e2851703161e4433f4045808a086a09bc8a109fa1dca070c55513c90286541800f12a2252c53c882b105226c415180e11362003c3a880a081c32d3c07080b30452058416180290f9e063415e883d0446185411e85690d3a27241af8717093a213421489c708f21c82070c7cb05460ad416182bd114202fc0708143094a22545a686d904a215942aa80c681c3228422540c78c662ab2050c7610546058400dcb4f04420b0c15e400f801e2a0c4df40118b2a1362007c9b1137e13fc41584d5125211541518ceb177e0bbc1718343128a25444a58d65104a29e441481b1018e050c09b8011001e05cc00d81ed012d006e0078173136220ac49481b1018e0ddc1a5834501c230a2008c8a1094a2b846278307171e0ddc5a7869d183a335c5e480170f26271c15e852507322d343e2874718322c4c5d489c319ee34343e9801b1b52376c69d81731852155c1768d251526351c3f080a711422f2459f80c700e20b043ae86730b320044144868e80371d7410c8b4b04a2159414281910aaa10541c480230ccd0046177873f0392303c33c8bd319ae11546758c2300361b1c4668cdf101233cc48c8ba104da2d4c2c3825a801f003c4d8882b09aa24a40d880c700521f3c3db8137028626fc27f895114f2028406380290f9e1edc26a89bf12a229e43b08227045a19c400881ed03d61b54400898b070614ac5d540a1814207b40f586d51002262c01a83830a5608fa050c21b044600bc4e4849d109a2b8c11e80a116f200464df89c7018e25144a7895114f21654008838d0e422724017821904a2091c239401188520f144ad89a111720cac1ba86e1096209441248190801f) (q (ReplayFast.packedGroup 6 0x2c3c50086d91826100c1c489c9005a008c0864367886a0d9a24dc9c708b5113e4e3844f017e272c014816b169e02c416182c506be0d843ff82bd044e126c008444f889e17f43a9869b023a15542fb45fd9396271c4e2856303d607b404b45f793962e3c5a7842d0f960b0c16288a70a0e193415e8289179211bc1a08487054e0674585444f889e272c4e389c50ac607ac0f68096889f15544df8027138e10dc3a9816b085a229c5878b2d0b3e02140dac9bf017e010c125837707662bb414f40858aaa1d4c34d8005180a2874466812b090e02140da43b3810e042407b425586ee113a080c2551211029605583770202094c5718b1b0f9e0ecc1af80d110a60b0c052816f0021063e66b8ceb08aa063a2efc9c903821aa42aa84a511421d6408281550122190441e84b7125217060168a908b6f2a3c5a245a599be17aa253c3290f09097e055845e833320343cc880482ef0e440578507089a216c1bb8753087213f412f853f02ee0a840c3852b14a1057628387530aaa03240e0855b02ba0a7205bc377086e055c0cd81990b5210a405b82c50dc90ece25383b28b0f272436284d4837b1d4c6e58dcd0346104c00185030e32130c2fb41a394621bec4df8659146206f42a781a30a16161a229cd3b0f620b246a343af9a761f7c3ea8d47064e34941164375875e0dd2164c2a908a60b2225ccb650b622d8a0cec8a1033a167a244c08f06ee1b9a195c48904b5007e216845f114e141c00f41278e4e0caa086c4b115ea0a82021c043021a049a216c37714cd04763a88115023a10b2239cceb184211ca0e8c8050e821c7c0e887d8872f12e44028383176504ee4e48397027515de2d885a08aeb022c5f2452d86ee234a28bca8f0a2d12f608981150c2d11ce22a8bec884f11341c8885a882b17c421f812c859f28f412d847284bb11cc51e41dd8af208b43ee80a70a5906462a6811110f62ffa088c54d104e26ca075c9c70a2a00b40c880eb0d360e94226802f0b0203042aa865f0ea62bac42d89bf1142141c0578bc9093a136c1bb847512661adc2438111059e067641d878f094903ae0c88555005a197c3a9844d074a2284075849d097a05ac2e089cd04ba067442989c710b6097c4df86b703b9067624e88a1074a155421389c704be28720c8c9c5005a271c1d2816b0b820b0c162849d099103561c985de805b00b406a89c6805b272c4e48515005a030435485810b0612dc26d897f0cbe16da0a0c9cb12fa2ada06ac02d028203540168aeb13920ddc0608b1b0f9624cc2ba869b1142155432f87530a2a141c35b8bc9022214420a0c9bf004d04462aa82a1119a20cc048819d01f2036c32640d5805a030428a84da815f1f2c3e38929105a20f42e783c5086e250a00dc01b156900b64e38575005a272c1bb85fd0d36272432f89a912ce05ac45080eb0aaa1d4c28a80af023615cc37d81dd17fe02ac41989bf0256024421b80d501f102be2fe89c9005a272c4bf869b0cbe26a42ba896702d6228407585550ea60a843c8819105c205043c8837712ce22844418507007602bc0558bc9135a04420a0c415139225fc3e581410fea076418985f3157a26c220ac4151792142c5fc8577073e16da2bbc429033515164e585a70b49105641b839d172d044620a8928805b271c1bb85fd0d3615d445080eb0aaa272432f8aeb005a1d64088819d1069044634d88a10aaa220c3ac80ab020a25cc0aa8545070d00b61cc816b0aea22842aa87530a2a26fc42d802d0eb60e64093857706c20af438082250456165408881e68a8b02442a24127849602fc093460792ce209442c45fd8a2a136c05f4007800e1b7a2dbc9c90cba246428881668aeb02fc4e4857513960ddc28a88f913c5107615a8be686e70dcc15f8344830f1a6c3a98507083a0a742f781870a5618e441945738d3615ca2bac9c7138a14541bb816b0b6e271c4e2816b0a2a126c2ba45b794fe15d22b9c6fb0e2215ca2bac39906ee02fc0728b4f0aea0d2c0f4880105860b141a981eb0b6e0d822fbc27b05ed17865e883ba89b70ddc2f041dd919a0a84419854f033a1d6205ecdb91392185c5528a80805b0b1401681dd017a142c26d859a870b2f741c245f1930e21420fac9030c3d07360e681f48bc3094c48645df88fe269a2edcba1059117363df87c50af114c6453835b003d0d3e4df85070ea61f2c416834f078a229c1ad826f0a610be64e2882505f111963a081d10e3d0b2e61082ca845b337c23241d59726075411645c997262f422e3c49d072611d2232c29708c902be21a80ae80df235440b806f03c220022dec9cb13621042298c5311251112e5c8844a8b6f019400844cd899a221c25245a7905610422d2c4b70e09168e4e28d270b45099e47a82a082931bbc48d41478732099a075c149028e03aa2c6c5ab0ae5161e4e786d28aff22ac454874a87af1dac3b18b6e859b2f4c17182b707ad0b2e5f682cd059515f61bb8b728ad31ad469d8d4288fb15f44ed80f885fb278c07842f785fa27b417b8557114e1d4c2cd42f988fa27120dcc9bf086e06e213fccdf04fd03ae3a985cc800303ac26c89c9093a0e940008b4f058a0be22a5c599033a289a2a0c285138914ae2d5854f0b31148e26c80eb1392000424e83a5116a0b1417c4107820e26fa087c60116f1041e3a8873c81d703ac083810f090e) (ReplayFast.packedGroup 6 0x12944d481fd03f1015628385190ea2272440385a1053a17d43d285bf122a0742021c0bf06e500564e389bf00861d4c0138011017e0e741cd8a35137e01bc0b58921091210b400a808f06ee255c372835306b2229c1a2800d0e4e01fc20d855705ae166c4fa83170a16125c48989d5031201542794043938e0c9c69d8b8f10d611546758c2317820bbc11e86c70f72335c5a980ed047e011c3df87c5137e02fc125816b06ee0d146078c1718560654573817f0faa00446ed84170f96097c3a9842d114e35940218e05004e012435489c9073e0e741a0858d00be1cbc4d480631a4e36a422a8ceb18462f04177823d0d8e1ee466b8b5301da08fc02387bf0f8a305c615819515ce05fc3ea8b3f1b72272405380bd14660ecc1ba85a117be140c0d180ca80bf2724024897f1aca010c70289bf004e0c9c3548db900220e7c0b58d3b0e0a2a646d48d27037a029c02f40638ea626fc35489c909da0a1449b879f0b0d017e0c78a4480ab01ac03340499396010e0088399138d00a616187a0803f10bc2228428802302fc00f801102d61a3c04c80490085007e00f837707ba007c4e380bf0022015401389bf089e00a400f89c7002210ac01389bf0b0202fc02a8583089e0ad4347824506ee005c26d804912ae2a1c0328015011e12dc396873702d601cc04e893302ee0d6411a823905320a4c24b831c805305744e2401f803e272401482c5116900a64e38011003e2724146805f09520fc41fc813f088e11340808245017e255c5438029121d017e4e380bf0022007c4e4844d095204fc22383f107d60a34122816b00be220c28389c5116a0b144ab8a87087210cc1da83b705ee0bfc470830300c6080202fc9c7139205ac01589be80ab2724254891d051a248434784db011e04d4024805512ae1eba00fc0bf003e00440b5868f01320124021c377068a02c416180d705bd00f64b381c1153e0a7200fc753089e1aa44e3816b0086113c4e3803d106e264c4ca875300221aa405f801e808727144b388830aaa26fc596843710b6066c1d3401f848a271c0b589210d1e136c047842d002a0ddc024809d114e0d641a2801f0f960b0c4df89570a0e2a1c2d0851900ca17d4158831c807b1d4c4e3844f0d5205ac01e89c700220f8c3a9844f0d5202fc0b589210d1e136c21683770a2a012445383450f960b0c4ab897f00861aa420885a70c4603242454043803e26fc40385070b42166c08485570a9230a425b812f1532237414f403d938a259c441855511421c044df8b2d0b3e10dc58880050369007e161895706ee271c21b8139053630a4040855705ca0b5c1748b1d00be2e6c4fa401588a204da008c0150e6e009c39d89c7003e2724036816b089a0d9c27e80bf002227143a8844f0d52092c2168377114e0d641a9803d15ae141c13784a50a4e03d42df81ff04f620c418a4015938e00444e2806d003e2724226898f139209d422680bf0496097c2168377114e0d641a98345007a2b5c28380f5058a168409d829b0086005200fc011138a02fc22f801e807b128c370401f80da113c01d8011138a1aa44e380bf0062007c39d872d005e16042c184a5007a24cc4d4851f015e12dc453833f03fa1c640c3401f8022271403a834f00da00444e289c7017e141c1b98075089e00ec4bf875102d6007c27e8023005a201c03b85490b360df42904077853a12dc3d281d0803f00c42838751003e1aa44d487290a7d01d6036844f00761d4400889c50d52271c05f816b086e009c1b980310ada0764283802b10b6116c3ad802d088a0b1440380750e5e15cc4d4837709620d2c40288a70f4a26242cd4075900e141c01d87510d5202fc4bf842d114e0d641a9859b010a152428f829d096e1e940e885be80db004409389c5138e05ac0dc89bf0452031410e807506b6212c24184c300ee25dc119843710b611441e68779024a033c0c5806d055a06fa093c9c7137e05444e389bf024e109c00889c5064e34ec69389c7137e10dc1f7845519d6308c3638bc105de08f43dc8205047e011c66b87bf0f8a15e43ea816b03b236e4013844f0d5202fc6d483771aca10b41a280a7114e0d641a982c3058a303c60b8c2b032a063c6a38d5d149627dc6ed885b088a11440428e0511a2372c0de85bb077208940dd4151884e2722093c837138d021615e8127099100460428151040e113c04289c7017e054447489670d5205ac00884fd116a1f2c08e898b155a229c34e401180221f2c1d14011810a054422780bf0022061439c837703cd081e4e3816b1392113405f824b06ee0fec384813b06d6124c2518439116a10cc21785751001079e01d89670bbe170403c418586ee00ec2ef870482a3113c4e3816b02a2272422683671106141c45084fd004e1cdc26641518076220c0e084a4810b271c4df885b003a09ec0b58437017e054447481d9045206e41bb8b9f107602120a8c44f138e26fc54785550ea610dc01389670d5205ac5968185074e081c05b4011938e02fc227852300220544474802912ce1aa40b58b4f016222843e582c3058a04744c5835f070e0af41b089070b2a089c0f3842882a3113c54184a5110500464e380bf08c605ac4df849b05860b1415e843500520544603824d0476004221ac9bf09360ad416282c3057a1f2c01389c7089e003c4b386a902d61d4c2aa88a10b3e))) (q (q (ReplayFast.packedGroup 6 0x6c054824b095e23940f6809681b31154154403d9b5200f204fcda9013e271a069c0a701a502d62e7841881570c9c3ee8b33014b0f640cd40a18fba2ccc0dc409f82ee264434680ef03b60e2a049c0ef154a2832044c0ef17f501060a88d43014e0574020404b9a8612f45c340418fe6292c18d403d9b5a077200dc01b009600f40558377068900f60508041014a00f44df89c7086e055c4e585b7112d00f64e380ab00820e0c0de80110142272c4be80a50d522adc45e803d084e177a01ec751037a02844e580110d5225f40528ab7117a02242e8803c81130104008889706be02ac1be82b50142272c052882512ce1f2c16183830d5206f44be8ab70fc6245c1cf87a90036271c2588589155a246c282890704f6024c0958625013e02d412980ab02de08bc044851512a6055205ac01f004610a406e8804812702844e580a50d521d44070403d8126182401e40a58fc6271204ccdad031205dc4c881270345010600881bd0142272c4be86a90036029455b87c3104a259c1cf8995132602d43a887e3122e1f2c04c8515051e01045bb84b0816b02844e58011037a25f405286a9156e0e7c3d4801b04a6271c4df885b016a15f2052c7e3138902864e380ab003605e41bb80a514a100c60808a4b022a2fea00dc0ab00362c6a016cdd307161a34077401b938e036c00d802d0022019c05089bf0732216c3e581bd002203ac1c6893f101a204c34d87530aaa00c450e40a18f96271c016801101b6019c57581bd0f521a6c3a882b301b2259c09884d9005e028442a84b7107a1d8c3b584f9023a1b6423584b1070e0a84538889b158903663a889c7005a004406d8067073202ac34d81e702160e0c08e82170db20364243810508ea0c3c0aa411591ae03ba085c01101b6271c00d81e7005a019c57582b30ea21f2c0de87a90732261c34d88a1023a053436c88b106f625b441f87630ed607fa06dc25f1389034e478819a805b00b40558b1a805b00440de89c701b62ad434d87cb01a626fc2138769004a2464016893e81a71f2c0b489c701b62ad405581bd0022261c34d875104be08044b389951326070401d81fd06ee034c08a85d110a201cc0c8872b0a2a2db2069c2b5104a259c48b869b130e17cc01d81c10f9612c410388a910c221cc057829d09fe22e4481802311e6034c49f89d70216143c1334207856a1f2c3d488a10299080612f8751056a1f2c0b480db037a00444c3869b040e22a410e80db0022081c4558751056a1f2c0b480ab037a261c34d886706fa04b410b86d9116220fc4b7896d040108764508873023a085c08986fb0db222c406c821117b21cac1eb84c10f1e0a7427f8518842f0ad44e38ab509620e0c4e58399003e1f2c055889706fa0d7c556891b078a008c13d8429127e0d3406ec4510a2a0372103c9c713960e643a882b50f9605a40de801101b62ad43d489870d36228408e814d0db222c41bd883f12de25b414582018ec607fe272891a829b2ab41c38023029907f639a80a1107905a612f89c481b702ac51d81690156200404583770696036c0aa41f982122fea0f3c16915c6036c1a041dd9b52271c0bb89910d1a03bc5fd81db89021fe40c285351b71075651f868d1b5a26420e8cdad02ed06fe67584550f8906f64e389c90722081a0cdc7f31496049c3bd838b1ba6066a0ddc8f10373029c52581b58fe61dec0938dd303472fec0cdc68d0211024e4df843d1492024a0c9c3f51ab60f9a0c5cd590d29062652e87f6830f29746e2418593ee1fda0bbc9f71b8905766a48d5e82a3351c3ef413f9a8e357a09dc23d0f7104de13587b8826b08f43c9412f84d61e4a093ce050f1104467028794821338143c641019c0e1e2207ace070f2903be703878c81cb229c1a540e386ae14c206ec9fb060d0336066898c81a70a5414040cf927e0e5a031c11300c5032e43c8354818b291c21040bd8702272a021c6a7008500ae0ab802a816f03b40ea40af8222271204ec5c71395021626a89c880ff03bc07140798326272203bc2cb08e501d64c5838680e7261c20a406f8af21f72036ccd70b4901ae06880f680cf272c4c087c2804b261c2f8802480c7046c286405f83261422018c93f1022203c34d896f07ae00c202ac4e5127d012661186c705e1010e2c080dc806324fc40888130f52135c2f8857f0aba0432013c45519d62b9c0bf8dbb138e14d46d48e0719be17ac16485a30d6a07742b38d24802b140c2bb4011802200541c889c6802b271c1bb80270092004400a89c50f9e27241cf80310e0a0a8c3e4873b0dca201c28a80e4804f004401389bf073a28d40b5824b06ee095425d8801006e10b44d780d3016e076a013c027138d00c64b3803b00f1009e0248015138a27240ae83770496004451a80bf002a27142aa87530092259c354816b137e009c4508b2d161e167c1d383b3103a00145854015938e097c00a80bf0062141c021842b005a00441ce839b0ea2012435489c9073e1a3c244842d011e0ddc4ab88a7068a25fc614852b0f96155c16b85190b36166418b89850e7616cc2d885b5083e0c7c48a8465042d010e00a80bf0062141c021802d00220e741cc875100921aa44e4839f085a0ddc45383450f960d04400852b054a015439c872f0e761f444d485a10b62061a02ac9c9007625fc354837f0e1a25944b080550e5a) (ReplayFast.packedGroup 6 0x157437d8a2682d326fc283875d052a00b44e280c70aaa22840078967056619344098511136616b40b287cb1635059628c893f123e0bca030c0bf13020e9435083e902c2026c21b889500c2086c45881d9049e08ac258893f0a22031c01f811703fd031e4e288a105f102e614a802d138e36a429a845519d6313c66b8c23167e080c363813b0a4a1f145a6816f047e011c5d48ae702fe2f4c69d8561080627146928487181e1554450800f031e305c13081510cfa19cc66f806d08a634bc1ec8d43018e26fc5df867916a6359416381931bb6292c05c40c78ac2271400788a10806121c2aa89b3074a1a840b0843703b210a43d18169018d045e23d848d1099030e42d875b08b606a40d382c5112a030c0b24093981e024a089c9c5007b121c609402d805a271c1cc81c30f9600f4083845a807b00b44e38571138a03240e1803d15fe1f2c4e28399023a1da449e8113022e1444494845b04de17744df81df09e9070e016803d138e070c57f8406838700f414a81c313921ea448c80f3005a271c2b889c501920e6457f811c84ab261c2f187690af5070e4e383990f0d04764e2846b023a10343e081c3090e2c22108c023127d04764e2855511421c6c20381c3127a08443c78508807b271c016829508e22bfc24e83990ae211bc2438ceb08aa335c101801102de08fc09a80470f7e1f146928579184602fc6078c1700922b9c0c7803d06ee098a01ec01102de303c60b8c2b138a300c4e486c71b722d4c1728bdf1bb6359401e402d805a1f2c5a7402d823a26fc4e38571138a0a5412a89c9123200b43d4875d0aaa193407981f18ae2271445085071792272448c87a9075215541cc875d08e211bc17880210d02121c17b8a59119a1d0c36481f105110bde2388377061e008412880f684ab271c1cc8786805b34ec4e383990ac6349414a811d137e271444180c111ca19e45df8bd30de6313c6078205182e2f441dd806d19d6115466b8203047e04d429287c50af21db45d4818f02a236a466f8ae708a60f642008787184627246dc86c71722023412d8ddb005904764e3825502c20e642b889c50aaa22845a5809b05ee04744e342f79392178c4c386eb05e311bc43788650e9d095614a89c702c20e6421b81d9023a36e44e485631a4a33ac22a8c4f19ae080c607824b0a4a1f142bc89c50aaa092423784871a7636a420082cb1846011c33e80490d8e337c03683af15ce114c1ec8b4d04421d844f58b5305ca023412d8ddb005902266dc825d1b5a26446df80891b9e095455342e591422cfc383823b16ca2d8c2e88288823b0e643c34041823a2b3201ecda91a7605440538d25138a335c66f806d008100b66978d431b5230943c0803d0ef6062c3fc8d4f1aa225e4080889900590b7669d832706010b2e60b8b4d02dd0ac60db8a42813f1e4430340419a7636a44e384531a5e292c6a18041013e372c6e688fd08261c8a156c9c7055a030423142ad91062b7c4df42a9967e05bc1668b9316ca2d8c51985ab164d0a8e0bd84de8537153c37d854a85331bec1f6868301350a5615f8b22805b2a9401642938f062762147c32716650a3619387dc812734bc6a1815d184e10143c0818b01250a2e4e487690bc624640b34201840227120eac5fb03771f546d489c71462185c0dd409983aa14d404c42818d7620bc38540999b5202644e3426b8f9622d2133cd271a5e359405042638f960d1212ac409094d094e0c588ae849b350c22a8b868327064c1ea8d25064e062a125c24902690216042829c848b218c20c40858f4e02120fac53703ea275a11ec5130cad08be5e9822e84772f4c4df8bc10de608e2049c2dd097d01de6d489c7138a349403b8d2f02a2350c053815d149600f43bd8a3f0ff2353c6a88979020222640498bfa83772fb40dd41d59b52271c6dc8a4b0ef610143fc812717f6042434689911b5a27240ea85cb147d089e6dc89c91a7636a411389c684732e4446c811a832326fc4508191070e0724465840e83bb02b44e481dd00bd08ce3e58386801b084c00689b8801322ac004422f937e2efc33c8342844f114c6978d4303a903666758c2108e60364692841d00d9087648c85e309cd07560538a4b0ef61fe40dc81271b9637345fd841311fa042434381d4842f091c05f8542840f292c6d487dd147e0f640c3420188d60fca08dcb3f172224bc118848f023619ca0ffc4310e4210a20fec4c70539079e6a78d5106620ce439041dd93921e940edc9c9096e06f64e489190109061e6d489c71b5a061c4c8868d0212076c5fd41b5930224643d485e3096e23b20d7c5e50241068e3d489190a2203cc2e187cb0f65066e4e485e312321ac42694191937e1544011850081331f7451f80a7013105e61be8263123505de19380a082df080c23341698df606bc16041599396260455b415589260332069cd3b064e034a08ac1151a8505366dd89c9138e36a429a81b481d733ac66b8ae700da03aa098c10917f5045608a8d2e823b19f4036411582b201b2085c3770e1104161138af281eb078456140eb99be0ebc22981b881a71f5406940a599ae34ec0368cdf01b211a42298151014900c604680ea804f33ac573845502fe27244e385351b5236ec013803081131a5c07a80888063308466f83af19e6029c5d087f308a600c2075c25b0f05037637c8b7681b7)) (q (ReplayFast.packedGroup 6 0x1bf437b85b9177a199413988a50b41009e4e38061137e017c0168027129a252c49a807c811326fc283875d138a115c06389170aaa228432681710b5a0c1428081c9136609e40b2407d8eba282c4e28555114219341d489a50b621a3a030caf100bf017c37c802d004e25044a4894d126a01844e386f902c208843b081cb050a23fc4e285610b7101864df875d0ba21b4202fc05f0f962d3a02fc07700c226fc283875d138e0e640168027128225344a58935169e00045a680bf06ee039414d851909621f9c13c807d0506008c48c8173139230a42b0805f0aae2eec4d2407d84f21d744a08949129a252c49a80890542267440485110a66187446188030b5e1524143858e80c3271c01680271292253449a816104421d8436b807d15be0fa46068a7300c206f203ec02d004e271c49a894d02c208843b086d715be12c421b8399128225244a58b4f00022d3405f837700fa039412883e901120a8428187190a2203cc3f3827b100609e41438429132e267c4cd84b508b20cf419d821d003902262688561138a15541304077817e118a02fc5610a81015e2aa846b013d009e0138401138d009e4e38399189e335c1018057177e081411f81350a4a011c5d48291137e1d746b28571138a34942aa864d075215e41568ceb11ca2f4c33c86f3172619f4036807704a2296410c8163061211bc24389eb0b9e376c013805f078211ac05782af125207c203bc5711a4a01b466b8ceb0af2271445085551aca0e646ed80270bc6017c4c382f10dd5017e6b28d3b055e36e403b4021804211c202bc161189e08845a580bf181e08ac11288950596026c33e89c70ae20e644e285551142015c3c389c90bc6261c17886ea80af15c44e285551a4a0e641018c0f0492313c1e5816f00ae335c3b68ba90522337c14b8469049e2d2c3638c2304421d8405f8d651a760ebc5a782af08c611bc3e58db900da121c22989eb14962d4c20282e5011a096c12e8781176e1fe46d48088808b0d641158242805b00b4022805f137e045c02f89c7137e011405680d50059045e4e4802f1499044e0b584fc81ab141c3a984030ac2121c4e28555114202e62ad8a83137502d64df8753138a031c2aa88a10192259c32689bb02da02d202fc02d008a017c35489c701721aa424e860b0226213205cc9c90732046c2508a0b022611da02fc045052a02b401686a90172017c05c802d008a1aa43a98295138e0e4c00080d5093e20644e280c70aaa22844b385030a22109c365859f0ab61664252884502da06dc3b4866c81ab271c21b83930d521da44c088b102c202fc25886c503b224fc60685110706031c08b881903d200fc24c81ff0e4d017e4e4819b00f200bc48c87a909b2017c27780bf02c222b424280910962271c1cc843703b2303406a880482371aa43b489a881ab0e0c3be40b9805a01143548753052a004405c8045015a1d4c016849d109a121c4e384370ac227142aa88a1001e2a3c4d9875509220efc00183ad06ee0cba05cc9c9005e271c1cc80b90942282c23b89c5090e1554450800f050a167c35640b99392271c1cc875302c210dc0ec80bf09b2246401786a90cb61da44c185e312fe21141f682a50a9205ec27b83cd161e0df40928bbd054228043cf8121078d011602280d5137e1d745a5816306120a5406a8045017227244e38b4b02c600b41f189c7073226fc283875d123227142aa88a1001e259c32689b304c21d5430981b3133a0724150824501e6118454b41038f5212c427b84790c222a2206ac3d1008902e6022802d01720f4402240b9937e1d744e380d5138a1554450800f12ce0ea432689b30c2613c40d9816306120724144868e808b00b435080b9139201144d48251017e026c10c821f02c6069a022c0bf008a1f2c58d4045852a00b405c80450d4227244bf81930962024c4df89190bc60dc43d480bf181a03cc0bc82a08127272448c85e3066a0e7c4e387a902c2026c21b84c703b211e40ed4045805a02e44e4897f052a11546758c4f19ae308c10186c7027614943e28b4d02de08fc0238ba915ce05fc5e986a11a76024c4e38399005a02e44e4897f0bc60a543508161086e0a640ec84b109ee05a423f80bf04420df40228181029101165a68bd317821bcc14a80b91392271c016897f0d42178c14c839902c210dc0ec891901360ddc0b4860b0352070c2148ddb1272253c69d845519d6313c66b8c2304061b1c09d85250f8a05bc11f804717522b9c0bf83270faa36a427b8db906fa303c08d816103b2272448c85550206011413d812b1076216426e82a104b2048208dcc1716a6349c33e811b031e01b404688f11a5e096c1ec82dd1a86077a049c9bf177e1d7428386790de62e4c33e80bf06ee337c03683af04c60b2412989c51a4e0c9c04982770535024e4e48ddb017e2d4c33c85e3123236e45e98c4f08aa33ac66b8b3f096213dc1be891b0a7a19cc099825b012509de453842c84a7141c3ae897f0bc61a844508bc905360a841c483c10c3a03820efc7810fe6094a0e1c9191b9a28c446280f2835327242dc81671812000c192827682d305840ec86a1138a1554450800f12ce0e2421486330f4502e601689c701720e9435085610806271424385551142003c03889bf0f46058421b84288173271c14a802d017202fc030856102d1069e3b083088327) (ReplayFast.packedGroup 6 0x34bc0368bdf181e08ba010c9bf005e141c3a985810a9209dc2cd4009805e02b400089cb138e0044057897d0012030c0108157138e10dc21c402180f2066c05e84b7004102be4e389c9084e00044e5802f137e18042838107138e27241c88011013e1aa43a980af0b0226043b480b68187272c3548753137e141c300856b017a13bc45d84b7034a12942a4896512c2065c2cd889d03e902de135811304de140430f85090c8e193c32881990af502be4df86010a0e05ac43884fd07b500864e582a505020e7c01040a3859227141938266813f0afc1bc8345017d026e4e5856b0b79024e5e08bd30de626fc5a982a8810b02fc1a2407d832a303c5e840618a0e0d2c13180e280a30e44444404f896e021201ec16f181e305a017c04f007a21ac05f8b55169a091c017821e807b313c66b8203009e013411f81350a4a36a44df8679177e376c6b280011846011c3638ba9052221ac675845515ce2d340bf8bd30de62e4c33e8cdf00da0b2403e8cd7189e013c4df8679009a2efc028886b169a2f4c3798b930cfa337c101823f008e2ea46758ae700da0b2422a81350a4a0a440bf80011396260435086c718461d746ed803d138e1ad403088bb012604b4184855f1185024e00089c7007a376c02789bf0cf2308c363886b00a202fc22a8c4f19ae080c026823f026a14940238ba9052233ac573817f177e2d345e986f3172619f40368cdf05921ad403085e3139622f445086a11302064c12989290abe29dc10c81630782019203ec9c51a4e0a3469780a7051e292c0c3829304b60234607822e80cb015c15040619aca36a45a68c4f139236ec29a80a11a62096c0468c0f045d0146027805110d602fc5aa8b4d087600a4017862a80a334ec6278cd7167e080c027804d047e04d42928da9137e19e4283875d177e376c01e8d65138e00044e58c23008e1a845d4829110d633ac22a8ae702fe02fc5a6837717a61bcc5c9867d19be01b41d78453014e292c0a6818714fa09745668b5304b62284099829b146612e455280eb1b7223242eb82330689013e6ed803d073e35944e38c4f0002272c66b82031112030c0b0843719d605bc0ec845507d208fc09a85250f8a02fc57886a1112a011c607825117520b2c573867d02fe337c03682c900a226045fa88b1096224fc28885130bd2031c15087dd009e349c697828f149610140a682fb0abe12da028c9c7007a0e7c4448af1189e058421b8c0f059619f40368cd719be11546758203018605bc11f81350a4a1f140238ba915ce05fc36380bf18461af400089cb0d4207646ed8d65075e114c5258405030e2d4c028404f9142015a013c9c51a4e2fb4013403d807a018403e8b55048e238c05f821f005f05d405f82470d1e085c1bb8b4100ca0d2c02780a3005d01f603e803d08aa33ac6278cd704060184026823f026a14943e289bf0cf22efc6ed8da91aca00044e58c23008e1b1c3508ba902b22d3457389c51a4e2f4c0bf818f0de60a345c980a70cfa01b4697828f1496061c149825b011a303c117407d80c200f403e821716aa091c47180bf06ee05d410f8b4106961a3c051804f00ca00ba03ecd3b007a11546758c4f19ae2cfc1018061009a08fc09a85250f8a26fc3ae8bbf1bb636a46b280011396011c350814317522b9c0bf8b53169a2f4c37980b70cfa337c03683af08a6029c5258187029a2b344bf89670382220c3878183028a230c184825280c32bc403089c7086e058401e83e91bb611546758da91aca313c00089cb19ae080c61186c70d42260404d813b17ea05640c98b4d0a4a271469384b102de303c3e28579012608fc165876d0a6a0e4433e8ba9075601b42398c0d1a5e05dc6dd887305f501865788d3b02c2376c01e845519d636a46b28c4f0002272c66b820318461b1c350813b0a4a1f145a980bf169a1af40b78c0f047e0b2c3b6867d1752337c03680d915ce11a4229815114960f640c380510f960e8a02fc2d505a60f22028cc0f1a762b3412e80e104b60b94046403d857e0e8a017c051046e08d2016ca4b059e061a013c9c91b7614d4069402182720f32000c9c70002009c016802f0042101c01e893514de252402f849f182620644e2405f9392176408f403d805a009c00089c7005e00841b784068043004434d8021126a26544a589491282017c5058c13138900865818021138900be1cc89c6804300f42374001804e00b44e3802100c2000403d81dd138e00b4013875300420184000856100f9000601689c7004e018401789c9004224d4537872b0b021cd400084a50ac21d4c4e280c7016a15544508503084e166415886ca80fb271406385551142167a030c9c715fe00b401389c7004215c44e280c9114215541cc87530ed2047428885030b3e166439a816d00c21e1c4e440618bc62464337402187321d4c008869b004224d44ca894b1292250402f8271138a115c062855511420324070855b0f1e16642cd8491108a0a7439582b0804300441cc869b0ea615c457f847107ee11bc4e284ab1392121c2aa88a101921b6460187690d06008448c80611392178c3b485810e6a052c0eb84df0d5901862cf815f05460a2a02fc69b0ed20004056805f07321a6c3a9856101aa27144df85551142038414280c5092210dc3d1815f0b3215bc15884a480bf2724145802f0d06178c48c85030a22)))) (q (q (ReplayFast.packedGroup 6 0x25fc3b485e3043a202434183ed017e0c3428a86fd04c60d2c072853708fa0b5416985ef0b6a129417a408f8ed2178c10e80bf061a145413180e508fa14ac4ce84b10a7a246a044c001139600bc04f801700fb02b44df856b09de041c35480bf03460954040807b096e01f428440818b02129425b807d92521e6a01fc1c10ab6142200bc001139600bc0048993132a027c05686a90ea6271c4e48391002e272401f8081138e10dc1c88161017e10a4224844300f90206101802f007e00440b7823f026a2f4c19383771a76271c4e485351b7600040048ddb013e115467587531b52359466b89bf177e19e430080bf0de60d2c5c98b130f7e1f1402f804915ce05fc3ea81b911e2063c39d88831a4d005e4e288a112ce155400b8427010227142aa89cb12ce22843b480ad0d521d4c49e8159104a26ec4d9860d0bba071c186808f066d02061bb873b0102167c05a8a1c802f27142aa80011396259c450802f0ed202b43548753137e005c28386010022022205acb09112603ea049c9c50aaa259c4508769015a1aa43a985070c020222047c1fb019502262ad89bb0bba050c2e7830d128e06b419b4061868a0d2c16b82d505a61eb4614405f86ee271c1c88257011e03ec16a82d3062a0ff444f8241159100fe4e48001139600bc4e3805f086e26041c8809f0d521d4c0b080bf0e4e0fa4022845b05c2076421482c50892110c0108407032630340748873007e289c39086ff02a9008622480bf138e10dc1c8813d00422f2c095803f0aae1b4c39088470dfe125416d80cc80bf027c22a8ceb19ae080c026823f026a017c02387bf0f8a308c0178001139600244df86a9138e19e45df89810d8e272429a8dbb1bb636a46b2873b00f6220c0138d2717a615e43798b93009230ac0c781771a5e01b45ef8c0f045d017e4e4802f138e1d4c4df80bf0a0e041c1c88009013e1cec1238377011e09d413b80a50efa0184131859b096224fc01185570019009e4df86010a0e041c3b483910ea602da00bc9c50002272c4128967005e26fc08386010111002601780ad0002005c05a809f08aa33ac66b8203001205bc11f8135000200bc00b802700be011c3df87c51396308c04987531bb60c9c3638d3b17a602b46d48d65002629344c18bc10c1a2d4c37985bd0552349c0248c2b0af2063c3ea88f1014e292c0c38acd00da2f7c6078238816b15144e2405f81260ddc4e580bf0696229c02f80af93c60ddc48c80130efa098c1bb80bf048e029407b8217002a25fc08682ab0d86130c4c281cc814b163407b4093938e10dc05689cb12fa1f0c4e280930722058421483d309ba04ac1b180bd09de22ec31a84b68127272c4be87c3138a1ea44e38437123202b43548079017a13bc1cf88bb096e1294152848502c202fc1e681a3024a0e3c0d784dc804f005c48c8009005e00044e586a90ea626fc08385070c0215ac1bb89e312fe1da415d86c1101202fc13b877d094a098c14d85ee802f2cfc101800902de08fc09a802f013e02b422a8ceb0002272c35487531b52271c6b28cd7139236ec29a8391002e10dc0138d3b06ee017c02387690f7e02fc0b087c50126272400b802702c202fc4e38437072210a4224844300f9024e4e28d251142259c2aa857907d207645a98ddb0852020404989c50b0220ac52687550039024e176860d0bba198c18685150a22074c07c85fb0faa06e4478818f00920b34049828916c902064e2855512ce2284354809101160f3415389bb13621604456407d86ee0d2c1ac803f138e09d421b8727010a2eb443682c516e9017e1bb80ad011e12a405f807d02c2271c21b8391062210a407d834b079e017a03ec9c51396259c354875318060a1437186230742071c4d84027938e005c21b89c90722027c00089cb005e1aa43a980a500122f4c59f802717821bcc4e48257138e005c21b83910a6a36ec101816f047e04d4017809f015a1154675800113961d4c6d48d6519ae058405f8727048e0fa40ad822303b2303c1158c170eda1efc3e28b53015e26d40098021151e05f436389831a4e2fa403e860d1bb60f342bc818f09de05dc040836d1a5e2b6403686db036102be4e586a9138a22844b385550f86209460987151046217460640a5880e26040338193138a058425886c503b224fc6068873065a004c3298982804f005c4e4802f015a00044e580bf0a0e095c4e384370ea605843938247044608ac0c08021138a22844b385550171008601f886c802f005c1bb809f08aa33ac66b8b3f040600240b7823f026a26fc33c8bd3177e1bcc5c98b130f7e1f14000802f16a6041c4e389c90a6a36ec3a98da91aca008400b89bf0002272c01786a9138e272405687530d8202fc2c08027011e0ddc216808515b603ec16b81231851009e4e288a112ce155454189ba8043308c02486c718562b9c05f8ddb02fe02940138bdf114215543bb864d16c6098c1444017805e26fc000809f08aa33ac66b8203001205bc11f81350cf22f4c5df86f317262c4c3df87c5138e272429a8dbb1b523594057802f0ea626fc300800113961aa405f809f020e272401080b50d82091c28389c707221d4c1bb808f002e24cc13b868f0a86098c3be852b09621f9c48d893f078a09ec01189b9001a020417484ca815f308c02486c700ce30ac57389c51a4e376c0bf8bed02ee) (q (ReplayFast.packedGroup 6 0xddc017867d19be01b41d78453014e292c0c3825d04b60234607807104622d8c14487cb010900b6000802d03c2078c4008054805b05846ed89cb0042259c2aa8c4f00021a8c02e85e312fe359405f8bc30df21bec02f89cb0042259c02e8c4f02c2271c6d480010d4625fc2f18555017e2f0c37c8d6500ee11546758cd70d8e080c611813b0a4a1f146078249008e2ea4573817f086e376c212802b0f9605bc1298c1716a619f411d8cdf00da0ebc0468453014e00b202fc05f0f960e8a02fcdb900ee11546758cd70d8e080c611813b0a4a1f146078249008e2ea4573817f1b52271c4e5897f12ce155400086a3071218cc5e08205182e19f466f806d075e03ac11381c30b16349438788431075017603b845519d6313c66b86c70406308c09d85250f8a376c4e48dbb181e09240238ba915ce05fc4e38da9005614d40b78c170cfa3594075405586ee0212022c0770962155445080010d462f241c4805d042101064e3811304d60e22018c0571439008603b8001004202fc01889c9008228640f081e310021ecc2e185151681010601889c900ee008405f81a3139625f46dc80010d46064c2c58040806301dc01889bf0eba141c05f80210002376c0228055143207840f188010f66170c28a8b4080ab2efc4df802f138e272c2b58919017e068c4be8d27189e1a8c611867d03261b1c0368d2f00aa178c1c889bf0ad624643d4811304d613842e884b10a76043423c852f03f9015602f8bf5061204b42e885d70ece1dc432a855f09c223dc494805480bf349c6278203177e081411f802f16262ea40c789c5051e11546758cd7026a14943e285790bd23594103878304b60234607822e80ab241402a40459bb6349c03b845519d6313c66b820300622efc102823f026a14943e28579137e27140008dbb0cf2271c6d4802f0a6a0e445898ba9031e01040f081e3181e200445a8bd30de617840368d2f1aca05da020c0771a4e313c1018031177e081411f802f16262ea40c78da91bb611546758cd7026a14943e28579138a19f40368d2f1aca05da018c0010062078c0f0880106ee0212018c0bf0042349c4e289cb189e01dc22a8ceb00021a8c66b820318461b1c4c0813b0a4a1f142bc89c71b52376c0c9804102de08fc0238ba9031e017c0d18a31181e305c33e806d1a5e018403b8d27189e080c00086a313962714010804102de08fc0238ba9031e271c0b0843707d2017c2f184cf181e305c33e806d1a5e0a3c0ec842916a61ea405f89551bb601143638c230bf20f7c1e981e709ba04ac09283cd006e00c45fa86f90ece1dc401a87610da225944b084e50a52033c1c1851500e500c603b845519d6313c66b8b3f040604ec29287c50af2067c6b287070062081a030cdb91aca05da02fc0771a4e313c10180010d46272c4e28021008205bc11f80471752063c4e38ddb1b5211546758cd718461b1c09d85250f8a15e44e48dbb0a6a303c60b867d00da34bc6b281768083271c1f48981032610dc0b080bf084e272403c87a90bc6068c0de84cf024222ec42d81d909ba06ac092810306ee01ca010c00106ee00840f081e310020212010cddb138a0c9c69d8d2700ee11546758c4f19ae080c0108bc1040a08fc09a85250f8a15e43ea80471752063c4788da907b235945258c0f030e305c020404f939207dc54b81bc8087292c04c89c680430ddc000802103c607844008084805f08146078c16804327141938d3b00ee349c627820300422efc102823f008e2ea40c788f108aa33ac66b8c230d8e04ec29287c50af2376c6078c170cfa01b46978d431aca081a010cd2700ee11546758c4f19ae308c10186c7027614943e28579138a0c9c69d8ddb004205bc11f80471752063c4788d65040e303c08a40219a4e27141938ddb017e01dc1bb826304ee36a44e38d3b08aa33ac6278cd71846080c363813b0a4a1f142bc87d50eba141c4e580010d46109c4e48db9181e25fc124829b008e2ea40c788f11aca06e40e18aa5037a0c940438318802f27246dd85350155002669d832711e1000601780011396027c0048017123200844e288a100860ddc4f1801112fe1da42f18061009e02fc3b487390efa2122027c9c50aaa259c45089190d52046c34187ef0d5a1e7c584894704ca23b2021c9cb138a07042aa8967114202b435487530f52050441288bd096e184c4d984a5007e010c3e687d710be14a2010c05f013e005c48c8001139600bc0048993132a02b43548753004200441bb897f0ed2178c02780bf01ca098c030808100420ddc00089cb005e027c00b805f009e02fc0728011015d02060b3811b0d060fb43f78947117a12dc37b84f70a3602042a48269161d0186281814b177a1cd42d0404f93c60ddc4e3839101f6018405f4021802e246401780ad0002272c010807909de013c2c08a22804300044e5801712fa271c02f8437005e02b435483910bc60224017800113961d4c02f86a9138e0e4421b8161017e1c9c022845b08520b84162802081131ac425b81b507fe13740958363120213bc2ac883880bf005c01787530002272c4df85070ad600fc4e28001139600bc3a98017137e141c3008107123202240088377011e022400b802f0002272c4f18377002226fc2b586010a0e041c48c800913262654354875301f602d41bb86010ea602fc02f834a816b) (ReplayFast.packedGroup 6 0xfc136400180022e3a024c5c907750116478813f1a9e35444bc8d4311322c9c2258b8680431bec466879f0241005e00b8ab10041000e22a8002808703bc4b4803c807f0b8c0298384807b37541b440379ba60442018cdd306d100be6ed8100805b376c093402782fe0542010c2b902a100662bc8150802f0ae43ee401397262c4a001cba11a610006001800103c2078c40083770109004607983868007000c00080bf0dba2c6a001c00300421d4c00086a31396005c4e5802100ee000c056819b138e0e444c080010d46004448c85e30d6212dc03e85ed086e0ffc26e812b00fe24042778012802f2714450855502b2032449e89671376071c27640138ab220541e140119396008403b8003015a066c4e383910d8e080c611813b08aa33ac66b80170032004c39d804d00ce004200cc6c70406308c09d807708aa33ac66b801900ee000c010840700021a8c4c081930962271c056819b0d8e080c611813b08aa33ac66b845b084e0fa43e5816f127e08fc02385110f7e00b43e28d270af100664df804d1106004200bcdbb139601dc0018021138e02b40cd8da91aca260400086a3040600bc00985811bb61cec4df8bbf009a009c0338679047e011c5e98d270de62e4c024818f002e34bc00c806c805f272c03b80030042271c056819b0a6a36a46b2898100021a8c101807b1bb600bc6ed89cb004201dc00180ad0336271c1c8840700021a8c4c08193096214d46d486c7184633ac66b8b3f0406116c21389b507d21f2c5e9816f033e24fc11f80470a222d4c607802d007a0adc11c804918562f7c5738cdf00da028a017c9bf177e01340138679110608fc0238bd31a4e1bcc5c98049031e05dc697801900d9004611f80471a4e1732001c001000602fc58d8029058a0af2001c0210006000410a81e103c620041bb8344800700840088003137e272c4e386010a0e041c056875300021da401780210022272c00189bf1aca01dc6d48ddb08aa33ac66b820302de08fc09a867917a62efc3798b9316261efc3e2804915ce05fc2838d3b0ea60c9c3ea80a70032337c03680d908a6010c5258d43029a34bc2b5803f1a4d00be4e28093114215544b3855b01360bb410989c90bba0e442ea8190803326fc33c816f17a62efc3798b93184630ac3638bdf181e08ba00ac1ed03d612ca001c003000207ac0f684b3138d000e01089cb0006005408d800103c2078c40083770109005600189cb00421d4c00086a3002a27142aa8967010500564e480030556008400086a3042a083456d82ab13961da4448895d09560244542852c8007008400880030002083410a89cb015a00bc39c860d0b7a271c4e28437002a271c21b80210022000410a820d005e1da410986a3072209d44da879708520b141ef89570a3a0ddc04880190d5d005600a80210002084c0f081e310020c4c02740158062008403b801100020854106802f0e6e25fc2f1876912321a8c28e83ed06ee02443ed80f104ee005428a810c80630ddc131402f8bc61da448c83770cc6145417e4003939200840008213042a011400181e103c60152001c07708aa33ac66b8203004200440b7823f026a011c3df87c51b7627246ed8001139634ec3a986a300060a9c02c8c0f182e0124573817f138e36a421b85351aca00c44e28d250aaa259c36c819d03a9000e03b845519d6335c1018021002205bc11f8135008e1efc3e287691b7627246ed80010426272c0568d3b0ea61a8c6078c1700922b9c0bf802f10020a9401b89c7086e0e442148d6506ee10b402b89c901f6271c1c88dbb1bb60084000820d042a34ec0098327136a2b5c16c8321014a0a7c69380030375015e4e28d250aaa259c27686d903aa0bb40db85110c1a025202ac801005d01163e58377068900c601080010426082c69d807700260c9c34c87d51a4e06e40c78008805f109421b89c6805b22840324021800200840f581ed012d0086000802f0042272c01689670aaa1a8c01889bf11061d743268071058203044f280450b621a3a022c8a100ae13a2018c001005e078c0f08021005a1a8c0b0871700620004017871702c2078c0f08801084900c64e4814110020c4a017c02d139600844b3855511420004351802f123201544df875d01ba01140b1816b101200c2022c055137e1d7401080010d4601dc4e5802d1302064c01780dd12ce141c0ac88bd0bc60e7c02287cb1252232c263852f1512170a02ac02100021a8c016802f138e178c03b89190f5205641cf89cb1302259c2aa88a102c210dc0ec80bf01e62f0c37c8057119900be03b845519d6313c66b86c70406308c09d85250f8a0004351802d139626040c9802102b20e7c6ed86b5139236ec0178dbb139201dc22a8ceb189e335c3638203184604ec29287c500021a8c016802102b20e7c6ed86b502c2359405f8955181e09240238ba915ce05fc4e38da9086e14d4015842902de112460b867d19be01b416480a11a5e349421682e705d6227c1e4402f937e2efc026875d138e36a411f80470a6a2ea4573817f1aca00bc33e8cdf00da0b240508d3104b6023460780dd008208ba016c001005a07840f1837710020212016c07708aa33ac6278cd7167e080c016804d047e04d429287c5004226fc5a98da90eba15543268bbf1bb6272c4b388a100021a8c61180470d8e2ea4573817f1aca))) (q (q (ReplayFast.packedGroup 6 0x26fc007800906a2097c4e288a101660034278837704c6178c26c86a112fe00ec4b3805f1186016402b8aad0a9a1d84205401980320e642f185110782241c10e879705c2094416284ea8033006408c802b1b5206140178bfb01de00c43bd82af1b7100662fd818b003e36e404e8787090e0192006cceb00362f4c5df82ef137e19e4367826d001e2d4c5f88013189e2ea43638049184200241a8845519ae239c2ed804d0f7e1f14059837704c624642f1816302e600341e089c51a4a22844e38017170e0e6402189bf0036003c0048351001a2714450817302c602cc1bb82631232261c3d48ae30052025c27d8a070032037c008821f0df6008a021cd3b00f6350c01d84011846303c5c8808d04b61e0460f840500860aac32b830b003214540f684fb01fa161440081cf01fd010e1c385fb0316007c6dc846d00ee2ba201dc9c50036178c4df83c1123202cc350897f00be0e1c32b8061061604b428a843e80471574168400f93920abc12f89c5016623a44e48009137e006c007810f0c020e944b3803b169e1f2c0118b4f001e02cc0b98213041e200457183771852022c0354023804622841c3403b8d36262a007c9c9001e0aba01bc071156228fa00fcbb7008500664df830900f21592007c00913920e9405986a104be27140078b1b00321f2c53084ae80332c6c57180970f96022c0f6800b0e26094406f821e801b0d6c40d82c3006d00264df801b13961a8400487690c02003401d897f0bc6246410e814b0a720c3428a867706ee097c05d89c50d061fbc02a896703820e5437e897b10d2275c2a687bc801b26fc00d8009021e18045e98bbf05de19e4367804d04da33ac36380b31392359400688e919ae115412f89c51a4a11043df87c516a6012c0ca818f0032003400d89bf1396097c4e289670012043c300845d104a0e7c0118200803334ec00c801f0bf6165c011401f91e2292c00f404f981e1722011c9bf00462022025cbd3177e2fc417789bf0cf21b3c60785c88047008c033400d801202cc0b9820f085a0ddc01486d5001a022c06889ae8013272c350801b17a62efc17789bf0cf21b3c0268ceb0166313c03f8ba907ca06fc004897f0bc62d4c5f880491842359402589bf003600244e5856b1232178c35080b302c605cc1e083770102097c36a83450162271415287cb114e259c0e0829d047a01d2025c0d911d2097c66b89c51a4a11544738967002e2e1c6d48057014e012c05980290b221a3c42780d7058a1862025cc23009626fc4e28da91a4a2f4c5df8b5317e2313c33c86c70d6a2ccc525804f147e1e0c12d808d181e2e42025cd3b1a86012c525804f00e2303c5c8408186ba0ad440d405f80be2712024cbd3177e2fc462782ef137e19e43678c0f009100264e489c70a6a36ec00d8bd3177e26fc33c807f05de1b3c0268c4f17520f940df8ceb0646335c5738d6504be303c22a8cd7177e0bbc4df86790d9e33ac6d4800911ce01245a98bf080ff0bbc367826d181e1db2021c7f91b52010a038c7fd06561e0200fc071139100266928bed138a005c5c38009003e1ad447540719b7601c2016c9c90036178c48c822902c2274401a80570df6139c288802c80fb00741de84e280f734ec692824d027d01e612887fa80ef121c04e40519b52272429a8dbb19ae09fc028806e8097349411688e71a4a2714478813f009617ea039c01b00b20874324851100e9019e4df85050cea236c03389be80e3271c6d48535003d01be66b8ceb08aa01ba02ec03500b901be473800880db15740c98a7716b9019e28284ac80cb1a8c03a4061848e079427887fb02c60c2202fc6a112ce262a004cd3b0bb6009c00f8a4b001204fc6928b8880bb07bc10d40598036178c0548035043a21441f68511070d015e37c893113a1010634d8682806f05d40b985d280572a942c5899901fa19d41288b5a803f029c01b401b803602cc474401b803600ac05989c701b6272c00f86a100ae27144b38391073a006c0b58d65181e262c02089a30b22078c40080e7068d010600d804111be2efa015c8df137d007e00d805d005605ac4e3801f003602cc0828d65076236a460780db13961a8402b89c512ce262c02f87cb03b20d1c1a485a908b610cc2288bbf065216ec02c80e70b21017e00d805f11be2efa02fcd650166036c4e586a100ae27144b3816b003601044d1859101ea078c4988801068e16741b28aac80bb237c4df405999d6115466b801b189e0bbc12585250f8a09246dc86c700ae349406d8c23008e2ea40c7806f014e00dc5258b33170e01644734041938e0ec4675845519ae006c62782ef049614943e282491b7227240598da90d8e015c69289c501b6308c0238ba9031e2b9c5a9810b01da2a9445f8ad311ce005c5c380a7006e292c599856902b900b66dc89c90b1617ec016402b938e00ac4df80570036036c4e589c512ce1a844c5816b098a24c4020405996a62b4c07688be80af0d6c216402d91e200b2021c02f00862fea01bc77b030a00da02ac82b105221a2029ca4b170e0152016c7f30059013e0e88052805b00b4525804f17f500de01880370261014e01e80531b7214d44e340559a8628fc202803c80a70624029403d976e1fe40168bfb021200f46d48968809f013c0844053805a00c40fc40218bc60082027c77b00610136136812e807f) (ReplayFast.packedGroup 5 0x1c4d586f712fe178c1f6891909ce0e542b580590c02144c4d8889b03e625ec28d4005802e052c424866b0fde008428a8033000a03f414f85930252016c0a740098166001c00d89c70f6e1a84005800d000605841148035086e0b8416282df12fe0ddc00880131b52097c6928d6512ce36e422a8ceb19ae2f4c3638c23026e2d4c01f82e308821efc3e28d3b189e2ea46078ae7031e00240138bc1014e00b200bc7390c1a183c2de401384be2712008c6a10a3a024421b839108520f841ef8310801b02cc199400b800e25fc350800302c2271c21b82e11232178c0598229006a1ea4267842303b20b1407982df0af626ac28e83ed098e009457d86f70f3a06d425b88a91156219c477831f0bce27f438789930319001e0018007138e005405981610e4e27241d284370852110c22483770b2a186a003c00b000627243f4845519ae058400d80b3045233ac3638bd3000e24bc0878bc105de1b3c136804d138e10dc1c8845b05c20b145a9844105be2fc43df8c23080e013c3e281951aca01445ef8c0f1721001e4e5800b000627243f48161045202cc00d800d138a271c21b83e90722116c17083ab08520b1400384b105be0044300880911420e1a008c01d04f6003e4508516800f000c4e489c70722116c1628161086e10a43f483ab05c2272c00689c512ce002c34d80b3045200d437d82df002227142a989cb12ce1d441ca800f00c6144c2e786270c5a18bc4d888b912f626cc40880068023007413d8753015a115c3188337136206840e2400f8ea21a4c3138062801b0d6c216400b800602cc2a3800b03d607b404b400988aa063c66b8ceb15ce2f4c09b85250f8a009c1718bf1117e01145698a4b11ce101401e8009170e353c6a889791a8622645938b91006d002e059800b0f960cca005c9cb001a271400189c90fd211546758c4f19ae006c5e986c7016601a461181370a4a1f142a386a31b7605841148035138e0e4429a8c0f04fa35940238ba915ce002c6d4806f15a622fc5a982e280172094005400d86b610b2004c4550c76063c4788052800702cc00d89bf0012003c2f1835106ee098c001869b0ed21804087821d0782145405d825f138a22844e3838707320fb43248074800726fc00d800f00120d4422a8ceb17a62efc17786790d9e09b45a98bf10026013466b87bf0f8a02cc1bb82631232178c3638c4f00922ea461088e70bb600342788c0f18462e44046825b0006097c4e28d251142271c00b87830732057400c89c5114213c448c85e3137e261c3d4806d002201743b0830901ba180c2ff873111f62d842068a770f1e21942e240199a761e0460f84050032)) (q (ReplayFast.packedGroup 3 0x1c2f180b3045200d4350897f1352054c5ed87e301760b7c4e280170c0900264e58401028e00540c68bc700810016003800302c202cc1148035138e10dc3db80090f6e000c0b089c7086e0b8400385e3016608a401a86a112fe00343e582c505be26ac1f6864509ee00141cc818d06fa10a40058059003a09ec007400b84be2712004c9cb028e0e6400a818d0f761f2c2148b030d3627142378bc7114201cc03e8683003a00e432287ea800b006c35080b3000608a40b089c7086e0b8400682c505be001c3e587b712fe00d42f183ed13561bfc0058377123200440098009000a259c0018161003602cc11480350d42) (ReplayFast.packedGroup 1 0x208240018161000e001437c89c700120ddc0018161138e10dc17080050df2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4100400a00000a080006000000004000800088400000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4100400a00000a080006000000004000800088400000810000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4100400a00000a080006000000004000800088400000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 82, 87, 91, 107, 122, 157, 158, 175, 181, 183, 205, 207, 218, 228, 234] 0x4100400a00000a080006000000004000800088400000810000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
