import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c69893)) (.fork (leaf 0x1021842c821) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xa213c2684b)) (.fork (leaf 0x1422744681d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb035e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11d80a)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a228448889) (leaf 0x149862))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf3de0258)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21e434867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be35c678c7)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x1458da))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239464869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x102145) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722844c889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x130830)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1a433827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1021fc3785f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe0dba24c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x11f88e)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfb5ef3dc)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb5563234)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x10e18d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12a8a4)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63ac7186b)) (.fork (leaf 0x108175) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd4da2246)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0d416825)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106605262)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba35462895)) (.fork (leaf 0x1c61cc33863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x20238440861)) (.fork (leaf 0x17a2744681d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x102a03) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12689c)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021c437851) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11e88c)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5602c)) (.fork (leaf 0x13a2644a893) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf7de825a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1ac3182b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb155b2b4)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x129822)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xf21d439835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x101147) (leaf 0xd159b244)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62744d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff3fc)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da394568a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe35bf37c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61cc31833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x120890)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xfe5f525e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b42682d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb956b236)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x11018f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12b8a6)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2744d895) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x109e0c416)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa34c62895)) (.fork (leaf 0xd619c31843) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x13a2544681d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xa213425845) (leaf 0xdcdb2362)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023846e8a1)) (.fork (leaf 0xde19c2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc05792f0)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7)) (.fork (leaf 0x16625449883) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf5de4258)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646a899)) (.fork (leaf 0x102169) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3ac728e3)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19623445883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe75c7250)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3b47586b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xcf597242)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xba1540e815)) (.fork (leaf 0x13e2744d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1025fd3f8)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2022043c861) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe25bd24e)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e61d439833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc758730c)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x11620c05803)) (.fork (leaf 0x13e2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfcdf225c)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1b43584d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11b806)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63cc758db)) (.fork (leaf 0x19e27c4888f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x101153) (leaf 0xee5d5254)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd65a5348)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee19c1b827)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x108e0a264)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1a433863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023f44087d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021fc3d877) (leaf 0x144681286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdfdb824c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc3d802fe)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x73066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12e82c)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61b43582b) (leaf 0x138840))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb355f2bc)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15a2744888d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea5cd252)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ea1d439835) (leaf 0x140850))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd2d9e33a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762744d81b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1318b2)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c1380)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a4728c9)) (.fork (leaf 0xe618c29833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xff5f73ec)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbc5712e0)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1a224447889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf1ddc256)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e43a869) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12581a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744a88d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x10c15f) (leaf 0x10ae0e41a)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e636c698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdc5b1360)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbf57723a)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5)) (.fork (leaf 0x340580a012223846010) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23646a899)) (.fork (leaf 0x1d21a433829) (leaf 0x118629450))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13623445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe6dc6250)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13f84e))) (.fork (.fork (leaf 0x107145) (leaf 0xce595242)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xde13c1780f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x101dfc260)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde19c31827) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2844f897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e638c59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145e84506))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12781e)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e61d439863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc6d8623e)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2744a815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfbdf03de)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xb6565234)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e2444788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xed5d3254)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d638c5586b)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd5da4246)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x107607262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe61ac31823) (leaf 0x110619268))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023c440871)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1021f43a83d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdf5b724c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc357f23c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x6a054)) (.fork (leaf 0x16a2744a893) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf8dea25a)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb255d2b8)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15a2444688b) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe95cb252)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfa1d439835) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd1d9c336)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b62744d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x103e003fe)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x115623444))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x18628c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc037e)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61ec39853) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x15222414809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfedf63ea)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1da1b42682d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xba56d236)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x110a1f)) (.fork (leaf 0x14224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf0dda256)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x106a0b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd95ab248)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xee1cc1b833)) (.fork (leaf 0x13a26c4681d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10a60d418)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235462895)) (.fork (leaf 0xe619c31843) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023c4778b1)) (.fork (leaf 0xf61cc3585b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdd5b3364)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1bc2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc157b2f4)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x4e01c)) (.fork (leaf 0x16626c49883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d8aa)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1378be))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc758e3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe7dc8250)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x122894)) (leaf 0x3603c0600b115c2b054030))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 88 [87, 86, 84, 96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114621440))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe2dbe37a)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc8589310)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x14620c11803)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12f82e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb8569236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e27c4780f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc33837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x124898)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422744d88d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10960b414)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1bc34867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x720d412815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe05b924c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc4d82302)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xfadee25c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ec35863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb4561234)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xeb5cf252)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1d42a835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa212422809) (leaf 0x123896)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1422741081d)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105e04262)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1288a0)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61cc31833) (leaf 0x13466127c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xffdf83ee)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbd5732e4)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12c828)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43a839) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdb5af24a)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xba15426845)) (.fork (leaf 0x17a2844e88d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10c611266)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c69853)) (.fork (leaf 0x10218428821) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xba16c2684b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdc5b124a)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11d88a)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x20238460881)) (.fork (leaf 0x1a22c448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf45e1258)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433849) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac678cb)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x11e23445883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5388)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x103145) (leaf 0xcdd94242)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22844c889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1308b0)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1a433847) (leaf 0x13583a))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4d897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e638c69873)) (.fork (leaf 0x1021fc2f83f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe0dba372)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xea1cc31853) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc658523e)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b866))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xfbdf025c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb5d64234)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x10f18d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xecdd2254)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d638c6586b)) (.fork (leaf 0xf21dc39867) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd55a3246)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x15a29416825)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106e06262)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe61ac31843) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xee1cc33863)) (.fork (leaf 0x1ba2744681d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63d479873)) (.fork (leaf 0x104a07) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xdedb624c)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021c436869) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc2d7e23c)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5702e)) (.fork (leaf 0x1aa2644a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf85e925a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61b435863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb1d5c2b6)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a2444688b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1298a2)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f63bc758e3)) (.fork (leaf 0xfa1d439855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10c147) (leaf 0xd1d9c244)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 5 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11562326a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x18624c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe3dc024e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61ec39863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc9d8c240)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfedf625e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb9d6c236)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10ea1b)) (.fork (leaf 0x12223c46889) (leaf 0x148860))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf05d9256)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd8daa248)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2744d88d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x10a60d264)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd619c31823) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2744a81d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023c4778e9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xda13425845) (leaf 0xdd5b324a)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023846c8d1)) (.fork (leaf 0x1de1bc3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x87)) (.fork (leaf 0x16625c49883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12d82a)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x104169) (leaf 0x13783e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc728e3)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe75c738c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x122814)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4e89b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea394628a5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc7d8830e)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfcdf23e2)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1b43582d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb7d68236)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x19e27c4788b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xea15429845) (leaf 0xee5d53a8)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x124818)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10960b264)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd219c31827) (leaf 0x11161b268))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023fc4087f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63dc79873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdfdb836e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee1d439853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc4581300)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x79072)) (.fork (leaf 0x1aa25449815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12e8ac)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11a804)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15a2744680d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeadce252)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1de3ac6586b)) (.fork (leaf 0xf21d42a835) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x123816)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17627c4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x105603262)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19224444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x128820)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1e61cc31853) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcbd9031e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae27c4b817) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xffdf825e)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc35867) (leaf 0x125643274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbcd722e2)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf25dd256)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43a859) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12589a)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x20230440841)) (.fork (leaf 0x17a2844e895) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1338b6)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac33863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbfd782ee)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x85)) (.fork (leaf 0x13625449883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf55e3258)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15623445883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe6dc638a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1101e9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x10c145) (leaf 0xced96242)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e2744d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1025fd260)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1bc33847) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee35c5b897)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e634c59873)) (.fork (leaf 0x2022043e861) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12789e)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e61d439853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc758723e)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xb6d66234)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19e2444788b) (leaf 0x1478de))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xeddd4254)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63ac6586b)) (.fork (leaf 0xf21dc33837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd5da4346)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde19c17827)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1328b4)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 1 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1a433863) (leaf 0x110619430))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023e440879)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x143856))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdf5b736c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c434831) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc357f2fc)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x72064)) (.fork (leaf 0x1aa2744a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf95eb25a)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1d61b43584b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb2d5e2ba)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2744688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe9dcc252)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de3ac718ab)) (.fork (leaf 0xea1cc2a835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd259d338)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x131832)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21a433849) (leaf 0x13683c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe45c124e)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61ec39833) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19222424809)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xff5f725e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3582f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbbd702de)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16224447889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf15db256)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b869) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd9dac248)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1722d41c835)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x10ae0e264)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xe619c31823) (leaf 0x134838))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1f61ec3985b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12681c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x108a0f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11e80c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x4f01e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf75e725a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61b435863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb0d5a2b2)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe7dc838e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0xf21d439855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd0d9a244)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762744d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1035ff260)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x398370680ce18823026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e27c4781f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x18622c41803) (leaf 0x147e88288))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe35bf24e)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61dc39853) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x120810)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x18620c21803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12f8ae)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1da1b43584d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb8d6a236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12b826)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x141852))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd7da8248)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1622b41882d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x109e0c264)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c698c7)) (.fork (leaf 0xde1a433847) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021fc3d83f) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe05b9370)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf61d439833) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11f80e)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2744c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfb5ef25c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb4d62234)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12a824)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd45a1246)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x14227c1081f)) (.fork (leaf 0x17627c4d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04406)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19226444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe5dc4250)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61cc29833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x121892)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda1341680d)) (.fork (leaf 0x1b22644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1005f93f0)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbdd742e6)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023fc778bf)) (.fork (leaf 0x16228448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12c8a8)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdbdb024a)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xde19c27847)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10ce12266)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x260222cc741147a1d1a22bc631145218ca22ac50f0d3623ba228c8751059113e3ff827083bb07744c9444b929225344d344498f261f22223c82d148e209a10bc21704f108461088994886b0a9c280408d811a169c4ca4423932605ac23f81d2883705ac21441d783ae264a20ac61b1319104e27684c0880720d4201440b87aa0eec204c36106c609ba108c2111032100e41c8278880313b404a824c87ff047408f827487fb27dc37843fb8fca1fa41384211932a2054108881887eb26341ef83e104de0ae418b435586b20d5413743df931a0f841e7c07f01bd0f1e1af835d04dd0eb619d834104e90eae7168e3c85c30b8463943a785c231c21cbc2e118dd0e4e1708c6c86f30b8463542ad855a2e221bac2ad170d0dce1568b8486db0ab45c1436b855a2e02158c2b116f50da61588b7886cf0ac45bb433585622dd2196c2b116e50b061608b5c86430b045ad431385822d62188c2c116ad0c3e1608b54861b002c5a6430b85ae2bd2183c2d715e50c1616b8af086030b5c57742ff85862b4a167c2cf15850bee1678ac085a30b4455a42db85a22aca15fcaa505b60afc54b42f385b62a4a177c9870cf50b9e4c3855c8133262404c42e58f16265a171c2930b321fc42c742e198ce000463441d383a6264a16fc07f00f10b6644c889b04e10b4e4b488ea858f0c5c02a831e858b2b2c566808f8b4a023c4ca42c196a20a6c5a942b196de2dc40b6c16d13250abe5af89e316c10ab65be829f16fd040e59e8b3b161e277458840ef964a03bc593400b80162cdc5928b270556002c16a82d7166e040c5728af5160e002c16b82c3166e040c59c8b1d163e2c3c5888b0315e60b7c57142ab95f2276c57d4103964e2c9456d89d115b9002e170810305ae2bdc16a8ae905a62b641678ac9055e0ab415882c1058a0aac0058e3b1c722962005c00b14cd0aae1558a74858b0b1453f42c185822a32158c2b115390ab61568aac855f0b1c55d410385ae0b5416182cf05a22c2c5868af915f62bd45728ae715b62b7456a8ac3156a040c15f82af152a2a5c5488a85032e2a0a081caa5153e2a8408182d885c30b5c16a82c316422c8c5878b1105ba2c1c57a8ae705bf2b4c56589cb15990b765888b0f15f2275c57d42db85b62a041438a8285b70abc54242d98c4e263a16bcaeb053a2bb216ac2c305a62b5a161c2d505ae0b0c15f82af154e2aa45508a95152e2a44542819515050b5e1688ab685ab0b3c56242d385a60b441638ab885a70b3c56342d1955e000c55842cf957a0a4c55f42c7855a0b0c55542ad85620ab454d42b185820ac454542c1858a0b0453e42c5858a0b1c71c8e3714ad0b1e0058a64858b0aac53942c3855a0afc54c42ad85620ab454442b185820ac453d42c185820b0c71b8e3514a90b0e0058a6285830aac53842bf855a0abc54342ad85620ab453c42b185620afc71a8e3314a50afe0058a6085630aac53742af855a29dc15782b11c6238bc52742b180162972157c2ab14d50ab615682af1c6638c452842af8016297a156ca6d05572624534400b930a296a004c0091436002a154c0091432002a153c009142e002a151c009142a002a150c0091422002a003c00913f6002a002c005136e001a14fc005136a001a14ec0051366001a001c0051362001a000c001135e000a14dc001135a000a149c0011356000a143c0011352000a13cc98b130e268a13ac989130a2682138c9871316267a137c98513122672133c97d0015092e4ac800a8493255c005424792aa002a11ac90b001508a6445800a842f1e9400342158f46001a108c79f000d08363cd800684171dfc00141f98ee6002a0fac68d000d07ce344800683e3199400141cd8cbe000a0e4c5bf000d071e2de80068387162400141c18af6001a0d6c577000d06ae2ba8006834f15cc00341a58a9e000a0cfc54d0005065e2a28002832b150c0014193800e15040024191800e14fc002418f800e14f4002418d800e14ec0024181800e14e4002417f800e14dc002417d800614d4000417b800614cc0004179800614c40004177800614bc0004175800614b40004173800614ac00041718a4200220b7c51b0011056e28a800882b313fc004415789fa00220aac495001105362488008828f100c0044145880200220a1c3fd001105061fd800882270b9c002410f85ca0012082c2e3000903f6170800481f30b7c00240f585ba0012078c2db000903b616c800481b70b5c00240d985aa001206bc2b10001034e156800081a30aac00040cf85520002066c2a70001032e151800881670a7c00440b1853a0022057c181000902b60bf8004815705f400240a982f60012053c179000902960ba8004814705cc00240a182de001204ec0b30009026e058800480ef02bc0024075815a0012039c0ab000901c6054800480df029c002406b814a0012034c0a30009019e050800480cb01dc000406380ea0002030c0730001017e038800080bb01bc000405b80d6001202cc0690009015e033800480ab0194002404d80c60012020c061000900a602f8004804f0174002402580b60012011c059000900860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x418f82c70a420aca29ec2c30a0609c42b5853c89970a5c265450785260254283458f8526166c2c74079852601f403c45f1852602dc04a80788a770a4c29d451984ba054428c85128a470a1c29e4501857226541728523102d13e60af84f888bb21d4440887f0a020f02004c00908b917be149847a890312044c744558a1a1152171c5e50db60b8a2f6c1b913c206ea2f5c4c9141e131208ac115023102d614e80b4885310a44cc437b86f626522f4c0010f01178645889968a2f0a9c4ae42a98552145a071c0e31319175630b898c8b8b0a742e245c9902e265204cc0970131171e00082b28b8720644ca4585800616120a4c29b02910df61be899486ff0dfc4ca438387062652202c2a108090e061c089948b830a4c03c40dd81ba263206fc0df13190386070898c81cb03944c6402b850e00aa0ecc1d9132516fe2158998886710cc4cc443188622662217c42f1331060e14f818283ab07544c9406d800601b22dec16d13161a02152c29b0ccd001e00382a48b7722cc4cb45b1916a265a2d4c8b7132d169e154897a8b4b00244c0459d915a265a088c111131d164e31b898e8b1b0a4c2c7458b8c76263a2bec631131d149631c898e862718cc4c743058c6a263a168c0090a490aae21b843d134902f618980bd168a2d1c59e8b3b02060aac05e8b4502062cec59e8b470c8e2c9c5958b1505a22be42ec8afa855726340928b2516562c541688af901862bea05ec57d060a2c9c59282ab060a2c942c5857d017a0b4458b8afd0602153416282fb05b615c41798a8f137a2a422c5c305164a15f44c68b11162a02f416842ab961e2c5415582d0817b2be405e8afa89bf34ac26f8d2c8b13031c062826e8b0f264c0af81e103b9045e08b898e8b07211442489a68b03016413a45718ae22a8a182c305165d15762ae8e008aff15746ff457d860a2cc2162c2c5159d15362a68ade8af700e402d8318868733641a18cda8af3303c38e8c108aef34ac41d8d2c81eb0c5c07a83188aeb0d541e883c08ae7001413a456d989a0a5c6254561983630746078c11180627e45fd4551877227541e14485931a037c4e980dc885b178c39e438f82d610c2029c0530ada263a186c8ff0a85076e0ed8992860f0efc50183b885ff20dc41989a685bb1f9c3f5841281cf263407389bb01c50b5e12d825485ab12140c4846485871a5c34f8270858325cc2b0429785820a5c4c942c18ee2263a158c5b90c610abe1c7883b13290ab635086a304e103be216899881930a1c2a8400b855e15cc15682b1059e2db4160830705fe002c16182d505ae2d3459d8b4f15f20b740778afb15f22cf459d8acb159a03242f5898c81df2b4c57380ef15f62be459e8b3b15b62b740758623131d03be57a8ae315e62c2458e80ef16650bfe17f8b03061a040c58c4307861a040c1838b1d166a002c5a745738ab22e5a157cbab175215cc1578b9a8ae70b3c5b4836906ea0c862ac8b94859f0c842b98305166a0b3c1838b1e8ae72d2c1828b2f164a2c9c5a48b3d13be2cea182c2cf16362c6416e82d1857e2bfa167c2bf05fe2c1215fc3050ae615d416782d10ae20afa2bac2c515a115ce2a68ae08ae315c44c78a9f0ada2a822b8ca9f00a62a822b7cc59000e316a2b2cc95000a325a2b1cca305f232921f9c563131e35941f98d668ac735944428d668abf374423a8dd28abb37f426c8dfa8ab738741548e1e861738940048e26860f0bfc584830b0a9a0b5457242ff860e156c16282fe8ab7153457142c595960b144c6808b159915665c586a51719155664387971911153e0b081e103b5153656d809715b9152e59d8b3d0cb6195c13c454999a6339c6748cd919b633345058cc48a8f09e414e82748a8b04c413a454391e6290c476454191fe23c229fc3d50a7114f62e485570aa114ee3fa85970b1d14e63d587b1077514de6da843b1b6d14d64cb88b3147e22d2299c353069209d2134c475058d09961348265134914c60b184f88a5f019c035823c8a5b22444498270838f263c31a81c70a57190413c452983f607f4137452787fe00dc07045239276265a290c0db04e9147e3a98757131a00ec070451d934a0a3412d82528a3718744c64519939a090228ac15103c206f2289c25d02a2090a288c3ff04ea00dc074450b89b6098411f450783fa01e2281c7a90f5e09c2280c0bb131d014e029899289ff265440c8a3f1035071e4c78635038e18c227ec815132913ee4578996839320bc0e4882489f3097412a40a3849a094c05184f784be09d227ac08901bd13c6423884b04f113be11e89c7048113ae21989e7085912be25f84af0499139e3b586e70e8513863ac873e89bf210c41f827889bb27940ec44cb8b9625bc3a144b9978e2f72256cc0f04c6304224ec87b10b1126e50f863a823304644c74499903a265224bc82f144e20b2151c99303ba279c0eb42179bca0a8c6f341c98392085a08dc11b131d04564c789cf0229025e04b85bb131d125667e8d12892735cc1508d74891b381c2464491941a1322247c5d712da1d0a234c4691c2112362348e0e8907132c4f984c0890317c42fd863688fb1a6c4b588f288f7171c2c7447789ae07fc263446f8f2220b2235c4d7098d11a670582a71c19119e50783c088af115c4c744638dde1bb4138444f9002113a230c98f0bee180c31b445d92c6) (ReplayFast.packedGroup 6 0xb6e4c785b908ad0afe27684cc80f7024403d4009929a00220fbcbc103ee2f0a081c2bf02060b6a3bec0850d251dee65c8ccc8ef336d44618db68083038c02080de8eef2f040f48bc28eeb266407789ff08611dce6cb8da88ee30c841ba476597ce2fba278cd2b09e234b23b1c13704e9002648480088ec3122c4c9475d812602d23adc7cd14821f3a3a6c4f313311c6e0b881d28e2b1c5438d408d811a168c06f4749967a2cec39dc135027609d239cc47913491c6e38d89a68e67348c69c407b80f61702396cc75057a31da395c04f0d591ca61e883ba8e4f366c391cdad1b790abe15782748e43376c2458ddc8e3f1a0430f84690c4a0c8424683748e331c6413c471d877e281c1dd471397de300a388c5990b191c3e2ca858c83eb13ec0fa85a88e0f263c31f85af0b251c0e26b84c28dff16d42c646fd817e030413742bd85ca0af44ca46f380ee01cc07246eb920e23e447a46e984a2279412946e1817e030434e413f81ea1a4c0dc413d827e04f44d246df927613640ff84c68d9f1cf451987428d970a0c3a146c98f0a1e342f446c7805e13d2294c26f0a521af2208c41113311b1614b80970af91b0e0a7816702911afe4c680bf0d4d1af60a786bb830a052235cc08f13191ade14b87428d6b079401c85ec89bb264c26e81d689eb263413f84f48d670a2c14889a48d5f0ae42e346ad805e03040c3802a87bf1d5c3a9898d017e0f7a355c99509ae02041bd46a98412081c13746a7931a09fc03e80de8d4b0a5c39e469f8ed21d2c3a1469d881e10341374697836a27ac0db4695837e1a4e0f081e504e913ae2758998861b1a6c186469184fe053c0db468f8bb61632346c8950d171e4c2f4468990c60f8c4ca46879b26369a1c9cd871ab60e4a342cd311a8915562aa8d208c63341c690461d9a0e346a30dccdf19e9186617d8cc88c2f32d4664456d996a333a2b1c56d0ac5184e60a8c268c233054616460f8aba2ffa306cbeb17fd18265f58c048ab315645ee430f861e2ee22fccb9f177117de1878bb28beb2e7c5d94493892617d430e8d888927124c6ca45f58bea0e4c30d8d5c8beb17cc30c8d468be7166c30b8d328b3715543098d1c8aab15543088d088aab0de43078cf686f30cd43068ce0866b0bec3048cca85f7155417d833506f231f22aac555196d0bee2cd82fb0bf230fa2cdc5710bee30a22b8c55f0bea305a2afc55d0be630022aec55d0b362fb22aec5590ae22f7a28ec9f309aa134428e455986d615645e4436b861e0dac5da42df852600441e382de861f0cb41878ba08a4f006c00c898d0176149a1fbc88107ed151e1a987d90fc20d242a3447b9002165414986e10b6a11ea2adc975118d0a664b986ce813f0a6404f42bf857e18c216dc2bf16560b6c2af8b42865b0afc196855b1659085e10b855c8c47188c2ae4627842e189a340c6230c4d19ee6d98dc28cf336c46e146739b663702337cdb11b8119b66c78da08cd3363c6cf46679aa20e9a332cd291a7d198e6938d3e8cc334a469e465f9a4e34f232eccfd1a29196e67f8d128cb33354675465799ae33aa327ccd719d9192e1b98cc08acb159466042e198660b82324cc3505c117ee61a85fa8c77303460f46399816307a31bcc0d184118d65f28bf68017002c5ea463380162f4a318cb2b06590afe31882bf160118c657e8b168617385418543759c260c2a1b4ce151c310c867098e18817b02f45de42f3817a2eea005c0bd00162efa167c2f3174502f6318832106ea0da405e82cf16d518c61798ba68c570bcc5d2430b9c2e0c2a234ce0908d115766fc855c8c4f37dc2ae457f9bea15fa312cdf30afd085e6e782168c47373410b454d9b96153230fcdc90a9914866e38520892718746c243a79ac60e9a1cbcd61072d0fce6af849307e635b2249c4931af5187630d861d1ab20fcc6b4461d892635da30dcd430c3334bc30bcd190c273414308ccf30c1f3374306ccc70c131554659437399060dca2b2cc8506e50db6640836c86cf31fc1b3456398f60cd22aac3790ac6159463c8555191515962b28c988ac7158c65342e1988e0b822fdcc4905c10c4662283108adf310c188430198820c022b6cc3d05f50de62fc83790ade30ec2b68c4e8adf15bc62e45f9984a17de60985f597fa17ce5f4859b97b615c65e2855997620dae1878b9c865b2d0416d430f8abe15641b5832d16c62cfc18745598ab22e3a2afcb290ab72bf458942c595220b121d5ca8f05890c2e1d5830b0ab6388a185c30b1c550eae1d5855f0ab638822afc30b1c51085e10b8de30abe376210bc2171bd915362a68de10abe375a2a6c2171bd514862908ddf0abe3752290c2171bd10e9e1d383f31ae10e9e2498d7e872f0e5c1f98d6e872f124c6be439387260fcc6b54393892635e21b9c3730726155464943938aca32821b9c563195d0db61b683730aaa32421b9c565193d0db62b18cac86cf0d9c1b68555191d0db62b28c9c86cf158c6554335866a0d9c2aa8c8c86cf159464d43358ac632a2170c2e1066a15b462b43358ade3192188c3a7062215b462a43118ade318a180c397060215b462943018ade318217dc39305f615b462842fb8ade317a179c2f306e602f45b3836685e715645c942db85b60db419a831116c90b6e2ac8b90858b0c042a682c505f60b6c1798570858f355c1eb8d548567))) (q (ReplayFast.packedGroup 6 0xdb61b6872d06e6330a469c36d197d20161b68cbc87e70fcc40243979a9e0e5a45cc17b11a522660bc88b8910b05f444c8503057a17a208cc7e702311f7626c88848e9b253c3a687dc914f172c3b4864306091a363ff868c90fb1b6c2cc868e8d870614361438f933213b41c742df801a0b7a017c04b005d0ba620682e88bbb1fec2ee47218fb214cc3f08720885736d46db8537114d002643e800881b7266406d810f085517e631585f892071ed43d982709203171c13748fb9a9a0e5a443c04f00551b5e23982a885b31f9c16c45d98ce20a9216cc2d90233250436b88868187030c2ec898c822f263c08b89c10231199e3338668817332c465c402f8172061c01748f7869a0d444d248e986d6156425c877717590e561ca8577132923566c88d0d1a4a34e46a688d491cf21844ca48e580ce01ac11f40e7931a020c07348e39a6a23864028d4907e523561cb88031b361e6c40283f311aa352246fc01f002e13dc04986e8917b22f46db451b80ea027411f407180e201dc11f4415931a105450e851a8f7f1b9437182708ebb007c00e801709ee1d721cacd2b072a34b2093c01f003a2cf459d8749024e26343e1898e8f3736446cb8daf0cf61a04234879b091a18943df861e91bb1dac4c748db928a169a46cc74114721cfa46acd351a2e347a1a8ccd906a2336a469c52d0f0e17a21a6ccdb069a3362468ccd91416336a342c685072523363d982ac91971d9c3a787429193263c43d857c918f21ec45dc86110b106f60df89bf03791b5639e8a2b0e89174636a85b70e1d0d762e885950daa0d72071c0e3131922e61fd8710916f041413a48b5847601cc12048b39806306240cc98d16222062393c8030e4d153e2a789928ebb0ffc3ae44f784ba13da458c98d007609fc06e48af86ae135c26648ad885203c421846c7931a0f444c680c10d8d22ae27681ff0bd51fde3fb87fb04e10d763fd85b70b190ba61ae82b905d21e02090c12102460aac1ff45578aae0322453c441134920ee18d89fd063110d641d8434914b015402c80dc816f02dc05c826e8af703d42bd8274914334e46de8d4d1b5a0e5c44fc8031b3522764fe837e913705a43ba48978b3e09e2446c4431331222e0a9859c91131b9c443c94f126922164ca83e101120dfa436c86d132d1ae602381148117022c35c48778f32000c13a48738dba250449a486d8bc228c42d441b7807606da435c0a901dd218e12a89cf04a107664c981d91382076a42dc14f04fe08ea42bc04d04e9214615e878706f51e563ca8428809b0d3c1f080370631008e026802303b1212e01b827490930a3c0e948478bc6263a422c743052e07723abc7df1331123e3a887570371075e247829703ad210e15c826e907f33146728cb10c2d20be01d8471062d17762ee86fe9043037c03880e08a5718fc295481f931e0c145118524814f08ec053823e903b0aec18f481b8242048c4d2481982060cb43c68b24902f0d54394481589ae0dea409c99302c207840ec4721853e09e238fc50f0e8912664ca84990b910b161628daf0cf61efc38f42cf87562ebc4c98b9b0eee0b3c5db8bca8c470b1438f4493858a188a163c2c70e420eac01f872d0926369a333c2c70ccd0e4e39082c707251486162852090170eac39082c7007e1cb42498daa87e70b1c1f9462b875618aa2b1c72d0ac50bee1d5872d007e0bec66743678e5a0d9a2b8c3ab007e15c4616436d8e5a0db2325c72d0c950bce1d582f290130eac167430f807e0eac18740bd875602f219ac3ab0e5a00fc19a4619807e0eac39686188c1f0eac01f860e8abf0eac01f855e8b3700fc39683ab0b350de601f83ab0e5a0de467a45f7807e0eac2fb4807807e0eac2b88c268ab30eac01f855886d70eac01f836a865b0eac01f832c82070eac01f81028abb0eac01f855d180918d600586348aab0eac396803f0aa91a061628680842f0b1410b4627858a189a2a6c2c50a99187e162861e8cdb1c8433646698e4219a21cbc2c7072d0e9e1638d53074d20163908d8a90071c846c647f38b9e174c13847df82d205223eec9990fb705ac12a47d7895a306a19ec8f911fa269a072c33d080a2692071c0e51372038a3eac0f904e91f3666c854719b517ee4c683d50062037a2b2c341006e0c72188c72d058e1c841628bfb095a183460c861118620c442fd836d0aca32f432c8cd1092a339c32f8cfb0cce343c3348d230cde34e43408d4d08d20e5c3cd8d8d091a366c3128dad1b7a187a3e2c2f105ee09ba3e1cb3d0c8e2cea3dfcdbf1b4a36a21bbcdb50f3236da19fc27f01bd0cf619e833f13490b9643a8858811f0b941bb808f09f91ef6044808b09f91ec64c680e1138e0392121c08304be090a3d2c98d00760f8427a47a38e821d142ef84628f4311a4312848d0f351e7e22289988c67265c49d878709f5002e1d5863300162eb43bb400b85e6002a390cd810822360a1d5cb5f02a62d82162c9990e42264a01fc3ab007e0b123cec3e313191e6e70d830a8f33230c46082788917122c23f88ee8f1f122c23f88f48f1b2cf40928b3a8f1725a44478934805f00bc0154197832e06542be47858b2606ac2be47838c8619144d34499944212620e3c98f04f215a40e34043931e18fc2d68592805b00b4021802a8bdf16cc2f74781859a171a1f1c3e310d626523bfc0330055) (q (ReplayFast.packedGroup 6 0x203a18fc31f137e0c72391c66f113e1c8c311429d9b6a0a746db49f9933211fc4c9427d84fa06e24fbc5db04e215ac064476382621d8a4fac02f081127ce138887d8b6a21f2272c4e513db134426449e58c2e186a4f1c3d5062d153668b85770a99277e4c7887f0b72164a4eec59b0aee1a1229ec271050e14f24edc88110f215424ecc29704a913fe37284fe93af0fac1e483bc937325bc43149b18a061a2a27fc5b71251100e201859f09fd264637186e50a061efc29689568387070c138497587c621841de468b8f0e224434549578f0e1a2a2a6c65f0a9a199c3374883813609d20a4c2030291169644185a485cb1f8c17240438086071a0c6c18d038d15366628cbb0a9233344e6883f1a1e153212bc25b04ad17be2cb85ee91d31e1c34648d58322063c295858b143e010a463c903103321e442c454d9a46274c69c8d0b0a9905260a781488e070d5c38147d992d21f3e3d588c68ee31f3c50f87d28e5b1f6413c454d9a3e23ec69a889f11c236b46cb8dbd1b52189c6dc84690a9a1dc4312c6250919196e0a6890b134a05041de461993622644587898d131e2c943e186188be7264440c435b86b626e432d42c5937224144ba82c487e726c44c888e8875726e446a439386b626c44c883f2807f0d6c4c889b112ae0e4c396803f075617cc6a242e186b626e4170479b93721e6a188c35b13720c424eac9b90589188e4dc8622858f0d6c4c889b112ae0b1a405c35b136226444ab880a8c370d6c30d42fb936226444ab82fa8ae326444d885708cbb0d6c32e449586b61252187c991061d183e4c889b10c1d157e4c889b10abd166e1ad89b11322255c2cd437993220d6c4d883788bef26442fb4807932226c44034559932226c42ac41039322040a25cc9b1097115764d889910ab918d64d88634801726c40058be517f115561ad89b11322255c2aa4469937211a2246c9b90919274e1ad8cf893a326c45f149cf93622f824e6c35b19f50b963d582e48e33126c2c943c3877627641e147178e2e1c62015c03300550b9643089710bae0b924e5c98f0b9621fc38381c6866b26c41ad8991066a186c4dd83788f4326e431387a0853b223414e87988d8b058c12e85310d8a0942445c1530bc2292444549c991fe1a6c47649c788ea06e20dbc47511fe06da4e2c93b011226523b0c76108fe0b4a308c6110601270e23a88ec9383280418a49bd8d3a13320aec0af04e902a605680a9037d052e0ae814b029126ee4688cc49373266470184f31c090d6e677835b19de1fac678435b932a0d6c67849b7981215824dac50f0e7d26ce0c5899293632f5c1008bd88faf2fec60387d6935f00e418c499f87aa267a4d6c039068220ea3d6c89f1b591e9e3d387ad04e126ae309856284d7303c1358c1093532f9c2568bef1165268e13f824293430fbc05d83bc933f0fbc05d83c086d726444c78b270f1a0daa2f4c2710fee17a2088c097022126764c8898f164a1f0c1b5499b89ee095a196c991065a20624c8caf901862bea4bbcbf1180625da4c5c80519a1262636c86db04e10cb619681030f862c9a152c6a10549261e0a984fa87970fa41e583bc92170f24485498599b214cc66d491186023064615456f99b21c8466d40ab815609d203ac37b00ea0e0a1f9c95707e60eac396803f0be6352a180c95706010b864ab863718120b8460d864b185e19642b78495100a197c668866719ce19bc67d89110c45158e4ab85629307255c2b7464992ae19224c0c95705c10cd64ab83348c33255c30c437992ae0de23c1c9370f05231e2e688c692ff0f844ca40c786ae0f3429c402b818e012c015477d87060dfc15d877c89a7133c269892c8553134c154472780c20194126465b9972334c2a4864f19f6196c687865f1a46199c69c866f11f61c9c311497d912617623b2cc1b0ac215e43b2497b91260c32446c88d0f3e09d24bcc791106a125a3f0ccd90fc2336a4bbc4ad183125d66c88d9690ef1e7c43b480f89aa0aa2406c80f101a13ea108c211132921de4468876912f020c0744211912e08423aec0830eb912664ca8835093125ce0b6886292df098412d89a492cf0054007840892c7255420d486b9332058c435495f84ba058c431495d8bca0ab24adc95b133111364aa844d11e5256e244841a92b325ac36a495798720a0c61b40bd817a2ebc5db49558ec22662394c3570e51194e326865304f125462e5898e8473022413f823b13e208e24a2c88f132d24fe3c9856b04e124ce2dc8784926303640768380925f044c07e8380879f263413786fd079d0b2616485c688372664276841a8bbf26341f0803b0909176e2ed85df04e124b60f381e3134924ae4478463126924a62cb858c904f209452288269243220443a83c2923b09d427b8087122b01c428d88e50169244e012805703a924466878dbd121f348c6d68d3911f6227a2e1c3d70b85200e1758802921b1dac2e58592916b15dc69a4241848222d405583ac8f13022411d44998f121262161c1770585242e1e989a490070f341e14523931e21fc16d42c38586148a336c995070227341c1463b8ed61cf231bc63b0c6e303c6088c0713f22fea2ddc7410a1d092e27d824b0b7519a6061873e874f0e9c3364367874e19a2180c30106cd0bce1798bce817b02f45e8466d900619b2482c8031b390dce1f98d311a95) (ReplayFast.packedGroup 6 0x1ea41958cc519a2193c4c98baf13ce1ddc5db8a39135227f465c8549199a19741a286e910c6095404b898f164a0a5c352887f0f861d04231859308ae37c430287b71b222c3c30c8cdb066a274c6868a331a4a15543308d3914610d164b7834b06890a9e50789550a1e266452f82f9132e073c06184ff0f5e1ea428189910a5a286451d829b14aa232c4c788fd11f21db42c482ff081a171c3cb849710de0cf44a1894b10521c1437b82a51146145a0e7c9990df60a9c0e744018d4226c415643c9851e1002153c5a30ea613b4507850512aa05bc4cb81ff128e0b9415386a11366264c4f384790d160f2421a896f0dba218c12a84cb131d0a9e0ff875309da143c52f87af0f52262438f8a75131e19c44be83fd12e5073e4cc86fb09da283c282816f0a1e265c0ff82e51326279c23c82d7039e1a8435189b30d160f2421a896f134a223c374886304aa0a9c04b898f052e21fc2e580090b26190c322833d0f1e1ea428184631251073e27689e703fe0b5c23c8a0f0a0a25540b7850f14be0be43d787a9079225bc4d286e910c60954268898f052e073c0e885cb0daa1d043bf8463050622ac385823e8d170be417b82f10d160ab4149870d8d3a14a221ac4ed13ce07fc16b8479079225bc4d286e910c609542688097131e0a5c0e888ab10fe115c3bf84170d3a10d4149893f10591c2e02e869c87930f241e08141063d1bee27f89550a1e265c55187af0f522644281852d14760ab447e88f90daa1d9c38486fb0eda1c3438582a505fe22a44518517067a21bc4154aa78da2168c3a984ff132e251c55187a90a060ab4552c67112fa1b5437ac6f50de113fe2e784fe9547297c350868b055a1fcc27f4aa19276253c49543ab9be20eaa54fcdb510ee36da4dfcd0b137d2736482879a8f031024183477d86c21e02324c99507c21df21ebc86107ad16b62d6898e86db19241b6498193020db2325c6490c9511a64c0864a86d311a41b4432188d20c8232ec9cd0cb928ce4e68d1093a3273468742f385e6274205ec0bd13a1260e6188982939f2f344e740438086263a495c96b1255255e100873e8fdf07ec51947d98fde1f623f2c7e512ad2436486898e858705cc16148b982ee22e244cc173113122160bd8884850311cc140488b9116265a226c475089903de029829701ee0c12453c8a7131d0bbe0a982ee953b088c12c4613806a047c0f2804500d9158e30985628d73263c08f86b88473135c11c4a9b840a01f411d4a9980fa17c2536cb3d167629b43a44a9786ae0f4438e48dd817623745384a959a72345c691402b85ee00aa549c0810a0d2a4610382090f891a460c2869090d321a446d4a8d9a022a32517c187030a09ba403c8070ac526fe69c8d1f145d267e17583d5133e283c4d0402b830e00aa4bac6671a7226fa10dc1ff04360952233c24d00d609521ebc3d708ce25d2547c15303792a366c8835a951730643084a8186ae2a02542ca8512ed0d161a284f694e7345c68f457182a608ea180c571060124763688a728a33146426b891c8b8b16bc2e24a8989721822309c60f095a184a401c3571005231e43085cd118d2a1e32987b0859f0b3c4e7471f8e3e28b44da49d399ca274a1e9c5cb0ed60f4a0ddc6930375298665c8a60950b29bc60c4a8393262ebc3bb833495030f341e04a7f8f8a1dfa53ec721063d29ee59e812b1675289e59e8b3b144e1d221bcccb10c360de466c8cdb167a2cec093864d8c9a1c8253cc76914e129de368863a94eb1d4c3f989b48c77176c31d412f823e0794036412d967604b40974a7194e21d0a539c75307a629c651a874694df15e45fd4a6394c6158a536c0050ca529ae0df815309f529a6587898d1736263c59287c307e5017e02f80de944b23cc51288ee94cf25c43d588ee885b1dac216427d83c609f2532c9051b59298e46a86128e5b336466d87e10e59288e2b4881e91a32e6c4c98baf0eee288a41fc9d311a220fa530cccd1451297e477899694bb296c05d88dc94b7030c39e4a59895a306252bc4b7094208ea52ac0c30e79294e402835a94a30a7c13a4a4f806a06fa16bc28b05ad293669c8d0b11f6347c1d388e30589292e6178982948f1a74241449b9b6a22346db43d38da21d4c3a14043808614ac24d42818a0a0f4c1404a19943229161568a418f7e1dac36a4a3f8d3a22aa51ec03b13c51b164af86c494770ab429688f2916f016c45b4a399796273a477c8ef149223aa4a2c475128a23ca19dc33b103928ce0a787de9463199c517c8fb1a6a227c470879a94570be44f14a2999c6274a513c29f0ca5289617c847513c50d161a2896e8bdf202405e89d117ea1f5c4db87bf17e217bc511c5f509712886101820504dd17ce14580068bdf040c2f985ef164d2876615880506020d6a1eec3dd063d286e47b861a94331b942f748f191e228d447a49f193e2093a50bc6e712b12286673865f139a199c687866f1a46228211ec23d13c208fa50ac4b917e1284634981dc9217242c18f4a0d931e2c943e1855c91ab12e430645ad8b5a23522bfc521091b15fc2464a0b8c2e15bc30d4a0999763332503c60d1355281667189d31a15280e23989a4914322843114a019a3e238a4ffc93b126927f6615830093f72c3c4c6898f164a1f0c30749bf91f6203e337889f1b5a36f430f87a0825f04bc4d242818502)))) (q (q (ReplayFast.packedGroup 6 0x27b2021c98d1332010c265c41d1276223c44484ed050207fc2d286a10d460ab43f98463132614ec23c848713ce0b5c345809709961ba22d2c93b111e22240ff8281083a13b44aa88ef05f21ebc231892b132611e424389e705ae132c3a6829712b1132e1308345121510763d488e8808732c45cd8809017a002c587832d0bf2263420e899d139e2fd431b8a6917e230242b0864b0aee25544cc8dc50162010c20884171b4a36446da84cb133212244c944cb998a0b946a08993175e1ddc5068a5913062014668864f0c12263c43f85cb09fe2a8c3b585b90996148c4ef84010f72190c32288f3067a20dc2d2460997f612b44fd861119721524666865d0bde274c30b8c231355010e1408cb11736202405e800b161e0cb42fc898d083a26744e78bf50c6e29a45f88c090ac2192c2bb8955133237140588d17008626642448992808733141728d4100862fec0b784ed095a07fc27289771a0236444c1880519a2193c24a865f0cce264c5d78777090e279c16b89fb11ee18446738c23197227444d58ccd0c2e28a430d83aa8bdf37c451986610cce19bc3118dbd1b5a227c47d8d391a2e348a2d2c94b1061010e4c7887f0b9613fc551876b0b7225e428180430b17224c371866b0cfe0a92290c397074d10762908999083a103c212840d131a25544c98aa7073514864cc841d081a103c2c484171b6a36446d284251be232c45cd8b0f065a17e44c6857712aa37140588809017a002c5f38bf30c6e308c234899311a21ddc1cd8a3905ca2a8c0638bef0a5e35046808c090ac2260c4fe8d1714a5107620e898d12aa266455384ed115607fc113886302d6264a20ec0b11332148465880b11332308c5cd8809017a002c5f38bf30c6e11a468b898d05ca35046f88b0f065a17e42bb89551b8a13fc551899311a20be4281877700560a6c51c840917de14bc24183c3181215844c189fd083a0f344028db51b4a2a32290c4ed03fe120c1b0899313ce1b0c1cd445b999a27445148d23149902c622d80b0891b12342908dbb1b221a1a023c04700d914be5f38bef0c12296228bcd251a71132e4a985a488bb13b40ff88ab044e218a1e4cbe70abe12b44d5439b805609bc0e7c209079105be26b88aa816302c41cd845d132e073c4c6816f13320e6c4c984790a0a279c265816f1332073c058839b0d46264c23c8401131a00ac149869d02f60f54282803b1542083a265c4ed07ba04d222ec98f10fa10044cb43dd8d16264a1cdc0b1039e263401d89550a1e0e6c4cb81cf131a266405883d50a0a00ec4aa816f0a1e23bc51282f90822223c417820e8737263c43e899706f323bc51287af0a590c461a9829c841f263405d827f0f62037c40d8213054d04d60ff820b10c502c65cd81cf16220cb42fc898d196215dc4cc8dc502de143c40480bd00162f9c4cb827f17e618dc05886a31366264c5d788d113ce12243bb8479198a28e46c8840117de0a4c0bd85ef0c12192c52c8983100a33443278505141e0f5461189fd19721524666865d041e073c4c680b11332264c4cb840102f60f54507850508f2279c4d986a304fe00ec0b789910b6e2a840d283b101761b8406188dd063e11744c781490b1e1c9437e80dd114a164c4bc82c90269083e5fd84ed0d1612b40ff820b0c1a28f422e86e910c609544d58475012e263c59281cb03a2185c0de86ad06f2274c0a9814f0d3a3434519826f1a4a19842e38d391a2e1e5c20f83671a3e20b46da8da51a6a19bc1cb889f1b5a36f430f87a11be2223c231880d0d1d04d609a8a510ca506964c683d5052609fc01d882101be1ec4045868f131e206c015869d02920a9c3e2826f041e0b2434a40b19736202405e800b17ce2fcc31b8999039e2c4419685f9131a32c42bb89551b8a05bc2878a5f05f206945fd84ed095a07fc6038c1b0162141450783b7073603043708a3d017e35044a28da51b2237c426282a709ae3404188832b063d0c46662899313ce1ddc29482d71472171c47b8bef1a2e107c4688c031b6a0c42105c34507ba25ba058c1a503fe266427689550a1e297c17c81cf131a00ec0b7850507aa28f418f882f0f6225142268345028e104415389a5016209540b58992834b25542878a5f039e26340d28a5d0dca1b8c28141a592aa143c4cc8a5f05f2073c4c68997007605bc28283d5147a20bc3d88945089a10441058893034a13444554435907220b20d2c81b027a263c3b585b90bb618ec2c581a50f7d0a9e27184d10bd5073e0ff81cf13320a9c21a85171326279c26584ed07620e6c18f814d0a0a05bc1a288628a2f263c43e8401132d132e27f8401132d10d63a980c312aa143c39f86d90db6140c4778996854f073c61180c3196215dc4cc8dc502de143c5cd8809017a002c5f3899717e618dc23482a70d46264c5d789e709121ddc23c8bb7198a28e417284010a0a0ec41cd8d4102f613fc2f7831f17f6292c27681ff095a0d144d4880505ae1ba4431825513fa334404b898f164a0a5c65c864f125221fc0818549199a118c38388d10cba18346c889ab0c2e274c51986610cce10d466d88f70e42134447289e10a5d10d630d83aa854f32c40e78c231736202405e800b17ce2fcc31b8469018615dc4aa89991b8a05bc2878a5f05f214141db839b1a820c7c0a682a717f613b40ff84ad180e306c52588050f5e) (q (ReplayFast.packedGroup 6 0xa2614482a8851b1354146404393f2010a0d2c6d10e2e1bc20cbc32106e905c659e8653167505a64c785b910fe065c4fb41498e06284c10540b19426130a021c1ff034a010c4b589990162052406086e1017e104c1b0840902d214a44c94149996205245cd8809017a0eac59281030bf2264c3bb8a3917ea1f5c0d28c231496201400586370c9626644f384ed17f6010c4b58df112e235041ea85771b8a02c416b820b1b223404468897713fa05c420b8da51b6a345c1ad41718502279c20984e506c60c440b843f78132027e1fb809f07f10526021896b034a2664058899313ce052406086e1017e104c1b08528829332c40d2899318462e6c40480bd00160eac59281030bf21ddc51c8bf50c6e11a44cc8489198a279c276898f008625ac6f889711a8228d41ea803b0aee3714058827f095a082c6c884851a022ebc4688b110d4e1ec44108bf118121584525880506220c7c0a480591a2e27f424d8da518320b842ae8cdb0c9a2cf2188c2f105ee1c320a3c147134905266588cb919a2193c6a083d5063e1ca46808d171b2205246d28cdb0fc20c441ad4485931e21fc3b585b90b96148c486856b0c0a26443a3446b8d5a102a213c8910fc90eae21380b1008625ac4cc899300560eaa109c27f04261212213c0b1008625c40d28999084e264a0b8c31f077a05c432d445b820617d2213c427081e1b0a213c02b04fe02ec1ea803b027a10241df87c500fa01e407980e8884b1e5c228441d99a20fce67389d0834b07fc0d243e7881224021eecd170c390eae102869d040a080c3e2826f0812109a1b5c35703a30f341e141a599622e6c40480bd161e0cb42fc898d03a226744e78bf514d22fc4604856106d62fec4bb8983100a002c31b864b133213b402185771b8a02c4256897112d635046f8820b1b2234040d284171b4a36d44c98baf0eee27ec3088d1706b50696058899906d613b4021898d034a07444b5820b1a0237c44b88d41095a0a046588b9b101202f4587832d0bf226744e78bf514d22fc4604856117f625dc4c18805001618dc3258cc519a2193c2bb8dc50b4a345c4c98baf0eee121c4f382d713f623dc3088cb902910dae0e8898d034a264c3bb8b0f14d22e6c19685f9133a273c5f8898f0f862c945d7855d133232c440480bd00162fd431b8c090ac2192c6628043016229644c1880519a2193c1b58a13082e36946c88db512e225ac2e5876b1a8237c41058d01092a308c48e89fd079215321b5ccb11736202405e8b0f065a17e44c681d1133a273c5fa8a6917e230242b089930eee263c3e18b25175e157452c8983100a16e400586370c9621fc02185771b8a02c44b8896b0b961dac6a08df10e061e142d68d011b22345c1bb8da506b6308c4fe420f8812104a0e8c043133202c40e8840d081e16242128a1312d6264c147802b0d3a102410741d1808625ac4cc80b108260d841b181d11325083e04a8507153a131a105c35708d507464f3802b0a5106c66cc8da91b7e187c10b8321091a0dd20d2c9990912264a0ccca611a1505e626a83e70dad05266688ce70cba197c22d413d817627d41dd413580760f5406f4043808625544cc80b1007606641ea81491276223c4448609144a0a4c4d9899308f2121c4f3813510fa263c05d828f00560f7434e8a3d08ea23c43d58539077a102c25f84af0eae03cc0d880e0826b264c20e893b02e624ac377817909da0f5401d827f050207fc34581350416263c3a685db10fe16d414b858f0b26037409e823e829306640218999016207444aa8043007618240b981990aee266405889910b6e052438880c3041e26cc4c98479090e279c0d2420f83322554021803b0c1202c44cc857702e626442db814910fa263c17183d50e22030c4778a2505f228ac208882f077a11cc0b8820e83a313b40ff81d101821b844c984830d8610220e8c1ff050213b44aa803b0c120a4c1ea87b106d626cc4c98479090e279c34582d7063e082c0a38255134a0744153877f0d390dae0ff828109da0f5401d895511de299c51282f9082220bc18f83bd054e051c0b889a51326279c16b413d89a204f20a4c29306d626cc4c98479090e279c0d280c10dc2052437e84090f8a109a1b5cb9b101202f40058be717e618dc13f8df107aa2c4419685f9007632c44aa8dc511de299c52e82f9018e3504070882101be0c7c6808d171b4a022c02c8d910d1e126c4c78b2706d61e344e783f317de14bc60485610755109e2e3842709050696140827f05260f5401d80e101be0694045868f131e206c01584e309a2102434e820309910eae4c18c230c962872195c4d7011208fa146c4d1103506664cc84cb008600ec658857712aa26646e280b11736202405e800b0502066402183d505d60cac18f4199998a0b946a08c230c120a4c27f8bfb09da07fc25686391b2211a40cc8993131e2c943bb848713ce0b5c43e810317ce17e44688bf3147214bc30687d7130627f44d588051972185c6688549199a193c32e89d314661984333828d082e36946da85ee851b07fc2728a1b075506660cc840d084a103c1cd8992833302ec0ff828107aa255420988ab09ca0d840cc88ef13661fbc4c987c5005e09ba0ccc4ed04fe00ec17c8a2b105e0ef44eb8171134a1474105813510360a340838169000e09bc0cc877e8c1310041bc45a589c6) (ReplayFast.packedGroup 6 0x34e469a88fb11c20e9c4e64121824210e421f881a89c31a6c270416382c610c23f7cdad0ce61fba381c98f10fe0ac22a2c753131226d2277c1ff09dd051e02c810f0a8a051a335c98f0b7221e43b585e30b2517a60348077049d10b64b8842c82ab0bac335414782aa051a26fc2710f2617a20b0c2010dba104a0adc4df00060aba0abc96b0e0502ce059815702b62692055c0ab02c209d246ec44f11111c5648389090e29027e0a1809e918f26cc4aa82ec84a3025c2dc8250916f159c064489d80d21ba2369c0bb0f61131e4f8824c87bb23841ee8d36884f1ea421340b18162131a366c7e7111e27fa1bec2ff107a0df235bc6dd0ea61ada2ecc053102513ce39f874313260a5c02881d303150bce279899882e306440c7878d02e2263a173c2f3178202f44048b9b13de2f0a0f4c99303d21b3201ec98d007a0b9a1b8c6d90bb107c61b881f082d322440b445a58da61692188c16b06210c0618084b8901b1f8c4634729855a20322aec8b7131915662ac855c8b1f156444e44038806265228ec1930b1d084e109898c87cb030c46e42ed8e52264a0f7c20503dd0b5628e898c85630ac44c7428985da0b52142c3e5051105e61428178826b04d44c647df88da2512395c40f040e1f7a248c491098108561af821486270c4c4c7430386061caa4dfc50f0cd126c60fe8a9885fb103417e499d8a1e295227fc7e909fd21f63f4887c855f0abc69549918036005c05749798042007405748478dba1d4c2f740d7852e1dac12640d381a6035c2144591851e211c35b43d98b220f624a9c953132925de27689988f070a7c26f457192721e0a1b7c977132902ae0ed8027015507c615e836f0ae213ea0e1c1f1038525de26b81ff132a02241bd837f014e03e432d4433933210cc4f4842e92eb01cc033824e8f470a5c14787a3131d097612e81e1030525ce2fe8304855f34b41ca82ae903b263c29582790b5e1492082c99505762074082866c92a70ae41bd42b7856e0b224a1c99509ae0d5c1bd491d83fe0b5a46dc753131217ba12cc8db133101be04e806f04b1009e0ed802703a524563a08a370e7909de13b890b93d60752480c0c30bae0f0245bc6fd0bf609ba3e5c88f13910aa603a88b70705085603f82a8841b083410a87ca91d3266434e88db8596256a45ec087047922ce69286650cce19bc340830b0c4a187c6de8dad113e23ec420ca731a7520f641e8841134d226e4cc84ed113522a62bb8d02814313dc13a84ef0142218a451c2b5059103864c68037023e038244ec55d13f921be43a8496889321d4224485f9a6e2382353c28f0e990d1e12e86a681470df41bd80f904ea005c03780a2868b097412f8345068e0d3c13a4063810e018c11e478984fe1e2241bc9930d2609d40b081d8906305ac1478258905301cc0314819931a078434983ff010a038a407c8ad04e90cfe2eb80c3067e26323b2c27f09ee196c0a884ee86fb265444e837c80c7265404e889d00c510163158993175e2edc20243b997de1f5c604876480c70274039837c80c3018403183b8901b140c4fb4807931a00ec410813e84fb09f44d2455d865a18ac5db8a3917e2157454284b88fdf36f42d5c61f0b551f964b582ad11b11f6e36d858c8f43264c0ed88ad0d251e760f2803514d50c062af83008efb2fec403475787e20fac4964747931e2c9c3c685f68b57189c3d086250a1e065a1ecc5ab0b1907de1ec879c83df00341e380810b8102be5e08bc3132607dc0f740a5815e0294127472983ca012426e45df931a022413f85de8e4b2f9c5fd84ad140d14be42f88da89730cb43158bb7147217d425c852f17ce157c25686108e3f257c13a44c589da13121f1c3e307851c5e3f18818870b0e341c24277852e09da37acd011b461bd2388c98d04fe04d2168c4950cbd0a5614a82d08e1b06240efc69303bd1c2e37e83ba88071de420183768cb713dc32d82748627149451683128e0b1d64381c7f30e7d07be0f7827483db03f40f64459852e116237dc99711fe223c27d42578516095a21dc441087626920f6c0d90b7d07ae0f681eb13491bd665c854919a627443278d230cba19944ba46d78dfa0f0222cc7590b961162361c3fb13e502b605280ad03b109de0b681d284e709dc13982748d4f057c12c4695851e18ea347c2030d8510163bb8a388247048c202468b89ee186a33fc8bd1b6919d610280788cd70fb41de465b81062452326c0f909ed15f602980510af918ee276862382d6093230dc4ed0fb518665f7860d916627f216ac46d05a90ac63b582b08c13223c44445f18dba1d442f745d9928e19c42ec85a30ea605b41fe82548bdf1cfc51687448b8f1d4c2eb873e8b6b30644c145b382a209d22d2c9470ce21bd44be441d900a10722c7c1810cea06922b0c881104d15362e5891c82d30ab4449852d131e1dac0b44539855a299a28ec03b07aa038216cc96b05b113c6673865c8997364432f8667132e32e42a48ccd06d227445148d2319b2336c3f08d3906a623ec14e880e898726ac2bc83c8895f07840de449d87aa0f0a246c17f09e10da66c889d11a46198c33389be83a30d540e842fd85fa1df2185c3690615121610086dd09810fe62d9857c875707fc457412d825a2cf2180c61114de0c021cbc5e309390dd669a839686b7234c66843219a6e0e5a154c2090be1))) (q (ReplayFast.packedGroup 6 0xad425b863b08ce041c508424d829e1caa071c9990526264c015869d02d60a3c0718a91049909ae4c989990056200404b88230d2a2a4435480e30a02010a08ec2bd131a02ec3d285c881c726344cc829313260a3c0b5802f0d3a1e841ea80bb023a25d4071406599620fcc4e887cd199a25e41358cb9142a183202fc06500bd040e08189cf175e116a519ca1511cd281e31a8a06930317e431586370fae2602126c94f04990c3e526830e93a333a44e849f199d228ca32ecce90cb9234e6738a328c9f234c327480591a6334a3d3c8050c9d1c664028cd285cf0b9c5f946c185ce2fd2005c2e7001502f605e8bf28c5702f45fa45f9817a002a196c32d0bf1183e196862a8207040c2fc45598d82264a26fc2eb13e20f02035c06b1325058e2ac860e814b2664052816288fb1e9c26f43018ab20c021acc88f08f90c16062835883f71c644c7410d80a60a5c086830482cb07ec0b24a5390f21fdc42c4a51996210122e8c8010ba1281e31b8a069303292c4c04a07940e2602202c405175e0b9a202c00b080a2fcc31b8c2308d10b0e3d782c2949b040c3154a378a5a0c322a6c96b111e0c32161c56b058510165f38c2308d228dc526840502060cb45938b110ed61532414cbfb095a20a2526cbfb001612b431c4a3780162fd431b4a35931e2c9c3c6830e87ff0ffc0744a318ed61532516c2e717ce002c5f98636944b36d41704a1d93320a6c0b38185081e140c1b487a094370f5418ac0db03da0c5250cc2830bdd157e51486170f9a25e42b144c38abe130a1acc359152507be00881ee84ef264c14b816d04ed27f61758a8090b7022426b877d8406216a261c4c30ef927561e084b50779274e25984bb077515ce181826e8a97049c53d85730a951b3e14b86ce92c71a8c423490b92c6264a2f8c69b12d617c2468c993091205ac468828f00a2242a369c6d31319239e3bb8992907f20fc51441158052016408a47fd8f561ff41ab88e710b1185e51489d31376185a4d4ca1b1329260e4ca8a1b144125fe4bf895291a3264c028848910910b364cc82cd12b522de4c6807d0e211e6e03e85c11362025c1894725927a02c21c6cd911b2e1e6c28789d4870f0e341c3892c8aa71efc216446585ea143423245498aa622da265c27f0a250dbe4c9899908fe03c21b4c95508fe23ba04ecbfb14320dbc587832d0c5602f40058bf50c6e1f5c3a987591352260c1b6809d143a143c2868a25132a340461189fd11a615dc6e28d170c9e12546f88cb1197215241b48da5099626ec514856d11a21c92512c35709ae07fc4cc84c5144a00ac4c94a25881e103434e8589152504260848998943b26640ff89930d1e1a5404a802b08121a74209410992aa264c147869502d604240e9c90b03a51fbe276850f03fe082a37ac40711d915d620389c2813b350404e82e513290e0644f87ee813b35041ab809d076e2a4c4cc816f0d3a00ac4c9409d83fe05244cc4073813a01cc1c0436f8ea60a0c50e850d1b8a1414284850f01761d4c141836f095a2fec5f386350c7228643ac8b9b101202f45fa87d71846292c1b689a913fa234c32781ff1be20b942bb8d41133e33146588cb913261524666828f0cba265c6c88d170aea28a466c8cdb0fc20d141a9861b06560a7437a457580560f5401d8d41141e26c42868dc5017607fc6f885751a8214346e28df109ae340468b83688aeb0da4680808910b603a43e281010ae9287605d836f05ca264c50e868f1331287601583d5081204f44d887c489df0544277436f932a0f441ab836e94370f844384a198eb20b3a1b7c99506de022408f803501d126861ea82eb134128364478542912f047444b4a078772292a4ffc4ed115d275e354841285a70ab4169475f8e9e1d7c4d347838f060aba078c99313320e3c20d80f100d51aae4eb8d2a86bf26541af86aa8d1f103c34749fb87a21c2a32bc4d7132e109c4ca464f8c9e195c4dd8cd08beb0cb42fa49f98b7221fc31e49e782d6279a28ec7530b46251c28e47818402143c3a1453f8a0a14244d2449780561e02106c791041a1f2424b83650a7d0f6e4b885c687132654042838907b60e02424c99302d62122450c8050cb2334424a88a091771f8c45d49f7976e28e21fcc98f0bb60fe413849f587aa1c2a4f9cc23149527c61948318822f263c090811687eb201c0c2818707e927be3b58a709053301c60d47cb92d61f2a0c6c17f031918862d18620831b06040c644b9975e264c5cd84b888fb23fc23e4525931e0c14292809701ad02ae01d8475105101ae0b580270c3618ec03580aa837300e40f281b88d8305ac02986c1084623ba4f6c2bb128521b6445886d0b5211d434b49e793ce264a434c9610ebe21a24f4c85d134d18264b5860893cf12240e949c182760372414c9c1127109364c982f30e9a20a412649c389da1242120c4d9048120a603587a082cb059435e45c59206262441c438b9a560e2c69641af835e2e6a2cfc41108a6270a05ac59f0b89021e4ca851b010e20a405a496d88ea23fc35a493988ea00ec18b4871932a022426b89528b4f25b447e875f10ca24e42d34645931e191443885928d83014c4aa81d28c2319dc360460f8c1e12b430849e185760c7a4ebc83d1a5912e63bb84b8936b200437f48398b2a17722e2c63f107217124a2c7b5019110e668b85771a3e) (q (ReplayFast.packedGroup 6 0x37c44eb81e5082e36441578a2483ef23bc4b588b482e71a6c2a68172819f06ac6a08997084637146588d17175e002c3178a4d176e14ec3608637052e1d4c0298bfb04d6192c067896b1be2308c52587a703ee26546808577092a197c4cc824917361ddc4e6845b142a3314601889d19721ad46668d231a7223ec1d382c511c234d468f8d0b1452336466d8353069207fc3454249928e168c33b822987fa07fc30d41f7819e25ac3f7899882e70be454884c0819f06ac4cb829700a608a44ca85a3128e109c4cc816b02f205cc39b819f0d36033a0b9c2970846265c029899902d605e44aa89cd198a08a44ca84270aee168c6808777175e002c3178a4d176e14ec3608637196209ac3258bfb035635046e28d1711de1edc66d8659092a197c0b9895511de0be44ca8947111e15343f389350a86010c13388f911fa0af41b781f705fe1da44c7802b04920f0a0b9cdf102e625ec38241739736116c50a8c0302e6262c1f98d230872342c5148ccd137632e2124c68f0811033e35082ad07f61b0c3878043131e025c15e802b0d2a0d640fb8a91019e0f0a114c99906ae13b423b8053052e266421189970ea606ac0b581790492062c350819f12aa273449e888f089e24d41338949045226640b5836b05e209341cd4229931e1da4316862908f6140c49f88f10ee2111c114833c89d3274c21383fb0086263c3ae82b900560a5604b835884930da433480c68357265c21185d712e209243b3876d06ba06ac17287ab10ea24c414a819f0d420ab429687f708fa1e4c37583cd10b221bc15e8865107a19b214ac9710b8d084627483f1052906ae2eb8995128e1f8c430851d093206ac108424992e2175c4cb8423052e014c52a8a13082224cc3d588750dd626640b58559081a103c0bc819f0d421e3c3fb88fd10b20e6c42e898f0ede1da43148839127e269c41282491059295617289949427266427683aa8bab32e435a43e387c61752508c56b0d8527b606a840a8847062414b805308462662184c99519b20d344c2830909a601d246aca1511a927ae50a8a888adb15b430b411d97de0472317cb270c5e2c924f1c18b0bdd274e21386c2939f1a8427f83fb080127360b5848902f11f963a9893d0ba218243ff87e48d6b201435a49bb98462272310c1ff06e106ae0d581a70c4125e63b584669267062c2e34929818200b2116c22d046606f23aec2ad0e6224a2037c06f0eb91d3627b874c926321d43fe445f882226cc22f88ea88a7104422984750a8524be27a89988c470a3c311491b8fce24d2290cd170aee347c69c8d350a4123ce5fd84ad14c5056e0ad8d968c3312b430c48d59806227625689108703348c3308d390cce23ec1c045af97ce16ba271c4e909c6269240ac089102901de03b889c917b0794024806c8e3332e438c46218ea6188245aca21029122ce37e802c8abf025c0f741f783ee0f3427e416399622fec5cd87770ac6157c0b18841997615b2413c91b123e17ba217c9990b7e284c217481790a21a323fac98f10f2178c3b589328e4b1364392446d9b6a22fc6db446588da11923d2c4f10a6219723cdc5cb0e9e29e23a2c0bf102d1ce637089d28e37128425385508d73097c45e46b587e62744298c9bb199914564c783ef0d7113d64aa8993051e05ac0228178877f26341e884f4821f044c087432d865a273c5d785f485eb08bc11b80de80b7016c014834b0d6607520e9cd911a46199433389971b4a347c42088b311f636d46db8779139a1e7c0ad40798f8a0bdc20489b1131e21fc54882f10dfa01e404b807d13320f5401d827f0d7e03a42a08647052e264c3cd816b00a605e44cb82f905ea035428787c505260bdc20489b1131e2a4443f82f10dfa0f5401d86bf00fa09fc07486470f3615ac29689c9132626643c7836908ea0ab44d9851482f3074c4c940d5933213b417886fd05ee10243e28a9105f20f5401d807900fa26c413f86bf02f2265c04b898f01d2150443f8647052e1dac3cd899300a605ac30d826101aa14c4149897105ca26541af814909ae0af4051868d055a1eac1b4891281ab0efc0a180d513d61c6c49640d5931e220406a86470286150448682970c36075406584870e71183649789310b7d172602e863a8a83263c06f80e90b96191c0fd44c18982265c20885408a2b1f1454882f10dfa0bdc204807b07aa09fc03e86b50a2a09d421389ed132916be54484ad1221056e470815b1a6916664c78b250f8617da29dca390eed10d646a8776871b16bc21a436f932a251c2e443598d521a52135c62b0fad043e155810f024507e643f882682f736443188d3b116a23ec44f88e1071905ce5fd84ad023b300c2da40e3932600ac147829313321a743d2820706de03c44aa80e3100224f430486dd133221f44c785cf0a76025c4c981ff0d29038e400893d0c1225dc1ac899902e605ec495887d131e1664149898d023a26cc13582e301c6010c126860c823b26340b9880102f624f4495894d0dba25ac1ac888f10fa263c2cc88f311d611d447e88f900760be44c989e3023a0bfc3a5874503f21bc40a9827f0d2d1e964c9802b0fea102414987c513321b7449e897702e605ec49585990f4a1fd42e7853b05ca025c4118695096e0f0c1b585c28f4b263413580e305c6010c306c99300560f5405d816b051e1f14137813d13aa) (ReplayFast.packedGroup 6 0x2634029856b143e05ac43e836f0a5a0a6c36c86a100f211ac35680c30dc2083c4b586cd129a150c52d869f0542252419e86290f7220cc22340b3931a263c611877704fa09dc2bb899f084e345c6628b110c1e28d4593853b01761e346a08a511962014c4cc8da503120b8c6e28bfb04d61a54147816b1496024c18487a7131602cc0c0817f035a069c3f08a9f01fa13c45d78b9b0cbe058c2b188d313ca348c6868d391a3e148447d8d350cde238448282c51b5a37c40d8896b0d0a0d2430e80e31a02031c47740b39332263c13b802b05c61a5404a869d051e186c04984ed031237146d2898d184600ec13e83d50aee345c4cf8cc51622183c51a853b017635046588053076225ac6f88491041e13246808185029636444c281e30a6e0a74293812f022a0d2c1f880b2876309f44c68277131e2664171802b0d2a025434e828f02d60c240c484270176014c1a4845d133206242a6828f02d60c2405d805301c623bc17c868f08d50d2615688ef05f2140c14d846a81c7062c07142e384fa0e0c13b898f005626644c683d505c60a141b1869c85c72664015816b0d7a083a13bc277131e09f4029899907621a5414784ed02d6025c049830905c61f8c4cc89710f56109c200853906d20d221d8c99904ee263c015898d01760f5401d827d07061a3c17a8409016109de13e87e310fa178c4b8805313321eac2b5842706de10044c4852d0ce20a941b4827712290d4e33882a4857f0ae449c40fd91fe03f213ec27d131e177c4ca42af932a0d5c4c683e10d1e0224438898d0dfa1c4213ec999132a09f41ab898d07c20a144ff42a18d4a0c244754285881a103c06a418988fe062213ec995133209f43d585e312e215ac4cc8995131a014c276816b07621e3c0bc8297055e245426e86a10fee0d5c0c486eb11ea242415f847684fb1eac029835307fa26340b584ed08ea0a1447c88fd0076178c4b8856b06ae1c9413e835702d6292423a898d0076178c4b883e1081a103c03c86e10d5a24e407a83f504de0af4141829300f611f434986d913c6211213ec491090a13343fc878b0d3e133c22582a104fa1fe41ab87250f16253401d85e312e20a5c2c882bf084509f6184817914ce121c23c818b04f9108e157848e87fb11fc0c4435392e213b41d883fd13910afe1ab87250bc60a5c1578291007625c436e878b0b221a7c4a4875507be269c15084d3057e103c37083528313101c0c443fd8be215d20fbc1f718050f8e36883e481fb1d4434d861081b303f406c84ea876310444478490870725ac447811886df109c5084189831211921a9ca7f0d390d26386840711590c26029895502f1077e23381de85c325c440640d581aa1c2a157c971046d079e0f386b284cf00ac20442658c2e342a124cbb70a7508de0c58914845f2fec46a41f78eee28520f1c26b1302292c45041e1840229c2005c99700a60a5c00586d90db61cd4398899902d6140c0cdc36902f106562e985cf0a59060e68183f28237005400987c503a1033e51489f08017033c00589970236265406789970016046c3b5898f00562664507829700a60f340c1818b054607840ca83b103360ae418f84d70551066e3b5898f0d1e16220cac7370fca2664507876b02e6263a0c1c0530ea60a5c067850f001626644cb88d90b9e060c281870912f9060e1b4816b02f105ce26b8a93147d046e3a985a309fe109c15685a514e9044617886ae8017033c14b8997133205ac27681f700a60a5c4cc8423019e143c4cb816b139a33146588baf0c5e05cc5cd845b17f61ddc5268bb70a76285460189bb1972333400586c10c6e09ac3258c2314961e9c4c587a502f225542848505141e13b46e28753079a046c39b819f0d42062c2c382a303ca0abc0c183b7074a1fdc0ca81110a5906563d583b3076e0e943fb877f022221d429c847d00021e4c15e86a90fa60c7c23385328307350427481e3133213b40b5850f1a2e340c0d286b51be2065208dc3cd133205ac0bc847912aa14242828a0f09da143c4df8a670e7e17bc477811b0ba6173c4c782f90f52287451d8a81073611d41f5840d05721abc45182b3062e107c3498587033609940c141f7932a109c0d58737055a226404b84c6835729d44498620832b348c69c8d171a4619946c883671b4a23ec44f8dad0cf6266468b81d30b56342c6de81951451069625b84a108ce1a4c15d8387070506561a6842a8223165441c81110fb505ce186897b09c222443f9411b931e024c2f4811a819f108c6e2862f175e1d4c4cb81ab019e1dac4c78173132a34042d184ff133236940158427055a16943f98271032a159c39f896b184606943478408834b1ddc2bb85a30ed6263c2bc8d17149a2edc29d86c100160a5c3a981f705e208bc4a385a30ed6263c3a986770de2069434786f90dee1e442c48561092d08be5cd845b142a0bac66282f11be200ac6a08cb105021a3c5108589092e1f1405883f107d613441178237044e36443ab85c101e6001c21588f705c107de24e83e282e706ac067876b131e0dac1758cc505ee0bc417c8357079a35044cb84231b8a32c43178baf149a2edc29d829700a626646d2816b09da1ddc0bc895502e62e6c22d8a1503ee0a5c0b5805302f2121c2bc8d17175e18bc5268bb70a761b040058737033e062c4e78c230fca161c1518d030612))))) (q (q (q (ReplayFast.packedGroup 6 0x2664499859109d103c651886d108c901fe4cc816b09da12244ca88e900fe1832039c999055d012e042804b0bc626640b5855709da21d40398a3105ea03c4448811904021b6c4c485390e5215ac08440f1810a01cc17a804b1462178c4cc816b09da21d44b8899501e2080408d86e1081a103c03c839b0222025c31d82df0d3a0a1c35681170921046e07886dd133205bc4ca410982121804292411987b620e415641178c0e0432088c5e30f5621d44b881170ad6002c0888490822f08042f1897108ae149439886010c0e251452941118c0e164a078c08500e60bd4025899506ae0f441ed88390d4611f415e881480e70abc4cc404b933205ac2ab84ed010a1eac4b88995131e0a3c10a817301e200ac34e804b1492224403982010db6095423382ad0a72122c27a88ad02ba10c2039c2f50bae1d4c1ed8a710d46235c00587f70349012e4ca8557131e08544cc80850f5625c40b9802b0d3a0bd4078828f02d613b41ab83d100e6080436d816108ce0ecc08b804b12720da415e86a308f901ce042899902d6263c0b985d701e21d4c1ed8a710016074c35186a1089e062c14b802b12d6046435186a1089e062c01586dd079a0d5c09782930ba21c3c1ec869d049a025c0b584ed04de1f1431d824f0222033418f84b70f2e046c49082e50f561f440398720825f1a8c350802b055a00040ec812f132d07661ac816b012a1a742944119932a25042d1887305ca04640b5824d08120e6c00082f10eba025c41183b10c75074e347845d081a0e6a0d2c5d70f5621d41ab84490f920ab43cb870f02220a52025c9990a861e3c0c581790f42012c34e4173855e266208bc21513321a74147816b09da045c3d040f186ba1b444ca835707a20f6c17a86a30a5a11f415e8814810b0214208888f132a05bc4cc40939332103416640858aae024c078899513320ba4175803b0912021405f86e10dfa28bc4ad872b064e0ccc41d81a909b9021601d899506ae0f4454b84df0a1211d404289b30a8502164ca835707a22a5c4fe850507d20cdc26e808509a6078a078c9950a1e159a049c557050a143c1868b9b1012024c59281030c56263c43f8cb1184635043bb8baf08b628544db8a4b01e2024c4c78a31055e2662078c22f01e200ec528899507a2155c6e289b3030a150c03c8939057228bc1ef85ef1a2e1b746f881d281e305cc36e84b3096e03c44aa81a50ea611ec42385cb0d420ab453885030f26002c3e441a5855e2662078c99901e20f3c15741739736202459281030c561ddc22d8a15136e292c5288d410aae37146f88d1703a5024e4ca8557133200ac14780bb02d613b414285090a0a143c1ab83d1012605cc15f81d9096e069434a82a3020e2754126807883b326644ca802b08d5074e68187a7092a331465c8ccd03a505ce4ca821513321a74147816b09da22b408b81d909d21e8404282b90711045e4cc816b09da045a049c02b0076155c14285050a12143c4ca8999012625540b9893d0c1220043ff82ad06d20de4281829b0a6105ce4ca8999005602ec1ab817283a7340c1018d911b4a074c6858a2904d606041c042bf807626cc0c28369089a14c45154093805626640b5855709da265404981179366061415f8542812726640b584ed132a0d5c1e880bb051e085442481d900961a741c788ad0f42206404283eb012628c408b4285932a0d5c1e8899909da0a141d5457592aa1e821f1c0bb01860f8c381875301650e063c1829d070115a64c785b90625159e1ab896b12e22a5c4cc80c10dc20b344eb4561820e0f022acc3030a65155e0c489988a5f263c43c83090a5e119c0ae82548a77014c0bc405180a20a3c4cc853b039f05ac0e7453b91d22664299816b09da12240c2820703bd017e4cc84ed139a013c299872700be172406f453393321a74166826e8a63085442142bf87c2085413780d3057d01ae4f3806b009e1aa2048c091133514be4c785e30561077602281dc8a431db400445018ad219044fc44918b96124452944f38b9e2262274c4ed02d61aa431d80f100d61a7402e860c89c30f344f044c18912012417689cd052e08da24ec04f139912463d985c4891f21f421382ad11b61ebc477448590fa0bd4406447f8ea6168c27f8427055a1cfc36a85a50fe511ae18284d7147d11964c783cd06ae1d4c17583ef09122404232816b09e5119628789711005112e3ad87d10f2e242a21cc99911a2263a211c6990aad0ff66da8db70ef2111453643f991a614c44f843f582ea05dc3518a768703193c1018495070109f613e856285eb1b6435083da8427263405d803b07aa084c45b82f50d3a17aa1e7c28f12a21ada09fc475027d0ec62e184b707850e1e49c81ac86df1dac1fc4349932e21dc3498a8f0b610b8e4e38a6a858b32ec666883e854326341ea82b9079d09f60c88021144d09de0c58958832730441318c0e8043008400f8984830305fc0c0872c832306440c9872c84d7005c00c8984840732c42ea41e3870e19220d8c99504060f1c4c140b383fe02ca042c995125a134c349808507220dfa0d6c96b1419069e15e803b0fce25ac447891b104e286439e869f0a8621b43aa876f11f21e642d085830a0104be49e844f0c11045647d8df10e4503f64b8875511fa14ba071c3d508120a1410740c787aa102406a40b384ee26640c480b304fa) (q (ReplayFast.packedGroup 6 0x3ee6f8862681e337c431240e381161632035c48900d503262608992818f003453f40b38bae24c2043c0110e8901c64728071010d029636d84f2813f14241084099902a2652046c9cd132501ee2e9842280cb1dac2e5850080bf1a8c0ab404b861e28e201ec999009600f4046887d1462172c03d803d011a172c2ab8a31009621f4032850f133205ac2768753084e21fc24782ad00be255c2b5810901910236032850f133205ac276804b007a263c1478427011a02643d7898903560ab42798097098d02664c78999009600f4032850f011a109c147816b09da026435182ad131213cc04b84c68133155c025803d133213b40b580650a1e263c147808d05ca109c50781ab01e20804233408d8da211fa042c971090901ee21387af00bd019601e89990096109c1728065009600f41728999017600ac34789ec80cb263c43e8a310b960ab4028805f050e026202fc5a30ea6251c4c4827114e219c414b822880a325ac423403d933200f424483030096251c1ea803b05d60144276816b01261aa421c887d010a01943f185e30982017c0c5869b0d460ab4466852d0f0e22e43cb87950b7e103c34e840900f6223444585a908ea03d40dd405f933200f42ab803b05d610e4028808500ca23442f184c10606024c354816b09da0f542448915052e2734046803d007610e4028808500ca178c48a876b052e012c43e899902d60f543d987b51206262414d8a1900bd0236477808d08220964297838e811b266424488ef11da11d407a83190a5e0c942df4085809621f418180930d5226640b584ed128e02fc06186e10dfa23a451784c112b60a6c395814b0f2e054c13a8073122a1a8c156852d07f61e1c45c88cf09f501ce14b897880cb012c01e843900ca1a8435189d280cb01cc2ab803d010a283c17583d5078200ec0288439011a0192033c0670dd102364cc84111122224c4ad85db065e245414b89cc810b012c01d82eb0606024c354899902d613b41ea8489128e0f2c1de840b010a05540c2889b0e56256c12c8153065e0c8c0ef828b06320c7c23a8473057a10ec2ce4073807a012c21c805101c501962a1832908ea0c62028c03d0a1e25ac4b880b3009626844c7887d05d60f5418189471332109c43f84ed02d6024c04280c713ae1aa44ad87750536061439587eb0f2e0c9c2ed8729071a14940e0879911160af418f403d8096014404f8557084e21f4156899902d613b44a383d50076023417c8a430f5e140c51d8379131214b414d897b08ea0af450c83190d2e21b401e85050a12019437086fd019a03bc4358441028e08cc06e406580761a5c1198134807b012c2ab8427011a1ebc4c4809f10fa14b42818671054a251c01d8051055a28645218379057a25ec51d84750d2e21b40f98a511962308c588860f059e18ac07187d714961e9c662898b1b2217bc3a582f907aa0c6407a8b9b11f223f414d87ab1a822fec0398b25133205ac27685770eee371405980fb0182030c37086fd14b60a84066876f1a022ebc2de80ef10d612542fa8683117e1d242a387cd00ca0b0414c89a70ac6058c330803d03d2279468586671a4a05ec6f880a5034d03ee2058187100d02963288584811b155c025842700a2027c43e83d501c60ab44cc88ef0d1e07fc1408079011a142405280c30dc21bf448a890b019a0a5c18f83450c3502960468509141e2664347807900760f5435f81ff04fe012c028809f01c601cc27680a50e221ec441083c1044a050c1fb86e8811b155c4cc868f00f207fc0258427013e21f4156805111de0f5404680c10dc21bf410780fb121502360ff804b084e014404f887d01c60ab4039899902d613b4388822504aa0a5c48a85e3011903ee066838681af016403c8318814b155c0258427013e21f4156805111de241c484899906d200ec1ea80e300e605ac27687e301fa0ecc2f18915052e1da40bc82ff014a12c4229863b062a0c6404b80290a5e10942df40a58096155c07e8427013e21f4156805111de241c48485e3122a1da417f899902d60a5c3f1836900760f5407184ed121622b43cb8451012e035c12780a512ae1bcc13a89130a3d038e2ab842710fa0ab436883f514ba29dc50c852d12f6150c23a803b0d2e08cc09a40739332012c2138051013e21f403980bb02d613b4071409f933213b40b5898f0176027c07140f1805626640e7869d07aa0a3c05d816b09da0da44778179115a1e8427a8275030a029403c856081c707fc388822510c5027e4c7802b133213b40258383042501ce36882ad0ed6296c50c82d507aa21fc2dc80fb024a03fc0808073141e10b41fa8a77078214b433882a505f205b40cd4073816618f42f185db0536125a028c05100e626644b8896b0a1e023406080998d1e07fc071408d80760f544cc84ed03fe1c4445b87b10106089418886e90c360ef404c8291013d01464cc850f12e202ec0284085881a103c063407380e621fc28783e30da202cc4b0804b084e251c1ea803b010a143c1f1897113320142042c2b10ad21cbc2ed86710b1609fc3d8808d0ca619543788715041901fe24a866080a30f5434788b700a101ce4b8850f07aa263c4cc803b0d1e1afc028c7c50279012e4ca83d106ae02144b8804b06062664244807301e2024c028898f022e0bd42eb84c100fe1aa40b584ed022213dc12841178ea6) (ReplayFast.packedGroup 6 0x294a056c98f0ed625c443d85cd0f9e1fc43f682ad148a23640ba856b12e61ca2022c99901c6264c0e7804509da02b4015869d0755038e07180ad008a26644c9836b05ee1a3c0e840e381c6265c44789930f5625a44cc898d0bae169c37388cb0ff2045429088750312216437589e8822b24dc4a48934815b264c4cb898d015a266407184b7062205ac14784ab00f6045449e888f0dba18243ff82ad142e29d43848352822b073c233861b04b604a2056c993133205ac147899701c612dc25584b3096a1284022898d079a0c1435c868f00561f14294800105720adc35780ad0d421a8c4d982ad0fe6113c0ee81150e3d02b625a84b3056e128425b850d0d7206b423a8269062e0acc28c815f0342107c0564115896a12843738115042a254a03dc50d0d36143c4bd830d112229d43f986db13122454281800b00f504b634d88ff0a8610440b740e3933201144c9802b08d5031611781950619025635186a1131a175c04a852d04e211f400082bd0451025614985b70ff61b9413780e312a5017e156887f0ed616e42e58a450b7605d42b587290bfa18f2022c9971326017c022896b0a1e26641338999005607fc2768095018a083a095c7590b960b0c3df89ee808b265c4ca804500be263427f8999045e174c51b899303110276118822b0379017e0228995131a345c02f8997084e13fc17282ad1a820a0408a812b0a1e14342848dc513261ddc5d78cb11b2226542bb8d01161e183c5cd832d0c562f9c1dc8c231496281c5f785f50b5e193c24a865f0cce265c0228da5133232e42ea873311f6056c3d68d1f0cf2342c0ab856d013a36f2095c995008a265c08a89991326099c015812b018a1a742768482813b308c4cb8b9b161e26346da8db70a6e1de44608441025a0f2459385cb0ed614ac04e856b13f104ae4cc802b04ce07fc04ac0b108261a742768507012a088c41841158fce223c49d896b1111017e0228995131a168c368875309fe017c287812a80bf26344ca804500be0b946a08a31164e308c2bb8d011332264c133802b132e14746588baf02ee26646c88b0f0c1e2e6c196862b01fe11a43bb85f5142a26dc52587a7092a265c0c48dc5131a0fbc662811503fe0a3c2c784ed1676152c079834682ef0c1c062869d09da120a095c997084e251c1568aa514e9017e27f87530da20b640ba817700bd045668b85d50cc236941608181022903ae54f817f080501164cc8993051e07fc30d84ed02d6131c48e88df132e073c4ca898d084e04a434d88ff043e143c286897b061a1c143f984110a0a14241a28a0f133205ac4c6802b0d1e14a43e288a309ee1a4c01c8045125e01b422a812b01d603cc3d783d70386105210fc9931332073c4cb84ed03fe237c0b5891d051e186c094820f831200ac133854d148d04a6130899902d613b401582810d1e099c34e826f0f8a228c27b869300720114497820f0a120d1403681290a7e11e42388429019a0c6a107c68f03fe13b410784cd12d6087c10c8697037e062c3ef41dd83ba264a09acd1702690cd621381f286671b1413a42df851e11644c741fd810207f416f41d183a20c143e243299b6a36dc3bc88c110390a765f38993161e183c5d7816317de084c14e4323884e14f20ddc9930912204c0dd854e83d336d46db8779064623040f4404b8096264a019c033110d05ce662817283c30a5c147895103c10c9e1ca88e2864b264c4cc849d0a650b0665c8ccd145205544cb415781fa187c0ab850f02c10a762d7877684bb25c421686a10581057e0af825c830309ac0c0829c84e7008413942998532263a191cdb509361064233431591c622a417f43118dba173c400847b0ba21c3c4c780970d290c3e6018bef0096264a0adc8e314ca19e407e830b01e2187c6c8815a85ff18c41ee42f194e60442174cd17021109760a8825c813b290404e874085bf08f41bf864d06f50b364c7876b0b9623742b889de858f0dbc4c742c18d46294a15fc98f10f21c1a02ec23d00ba1ba2157c5cb13dd099e3478266854b25c405942a3842610d2139c26b04e623da14dcbe717f612b414d42a1879a0d541e0429b886a26aa14ac5cb05290a663208a22852b1dac2d6428592d61bb4350873e83bb07940ee4091812209d2127c76b142d07ce2e586a3055a118c0f9424d868208ce01c88bc845f1d6434d88d884232f9c544821084530d7c13742158b6e038a109cb0f0b322632108c4ad0b6908361628d0a83e7165c4da41e9800620720f1c4d709da0d5c4de41df99620cd20eccda50cf1074e471885f072a282c30e41c181b613820b9c35b02e506ee14b857c835702a440740e78f62039c42541a79b8a187a0d2cd910ee5055e07d815682ab345c101873311f60e9c685815483370f543e283c482f720d4237415d933205ac276838f115a057205cc0b907f105ce05c87a482ab364468b8da51a3e044447d87ad0cf2056c0aa412f8c3a04ba0adcda5133236f46df8db51b6e1de46d4844502b500f601e899682db263c05d851482c71ddc4fb416181e20c2a0aac0fd02a9055e078819680971ddc02541158cbe1ccc333811482ab065c30f80f0829732c43d341358b3634dc1c9412f9a6a0dca092c2c71b75046e3438dba823324143394117913e19ca088cd251a7504266918662820318d431c40ff8bf218da07ecdf10d01))) (q (ReplayFast.packedGroup 6 0x369443c8095131a04d402f8993012601144c78879131a0414287802303fe17344cc84ed09ae1ff41e682e5076e00cc0aa805d03de0124122808c826b0b944ca4095998a1ff41728a09132a340c4e881691b22135c2628411061a2e6c3bb86b903be14142848cb104ca0bc43188367012a261447b843f02bd02562cd8135012900ce1758a3f145e00ca082c02313322634022898f0b9a13b443c897100531eac3fe88bb08ee2652011c997111e25a40ff898d008a263c2e68993133221e43fc80230966128425a85a70052128425987f9008a263c43c896900be26342e689991326024c12c895b0f2e0edc0ba87d9132900a63ec87ab0dd600241ce83b30a122654031885910ba0454376891f0dde00a44aa876105a61cc43c98885057e29f43e94029931a01144c787d9132a1fe44b482810f5621e40ff8999132605ac27681c108361e5c014818b11da11d40bf8251104900a64c9841b0f2e2634022898f0fb226543fc8969133205ac27681c10d2621e42e687ab10b21e8426e8297021a014c15f85ff08961ca43908885063d008e4c68045131e1fe443c8997111e25a42e68993133213b42d3868f054a1f643d586eb132a21641e684d70756217400481150dda247c3778023076a1f14040835f03de0af404b847d105615ac453837c804707fc4ca84d70d72265c44789931332008c4aa878f082e117c23a896d02be0412011c999081a017c0ff899509ae1ae44c68281132605ac2768045131e07043498023132628bc0c5805d02aa114c01c8319068a00a41488178804713740ed8053021a1b142ff82750e52008c0148793110a0c720bfc4f7068a26ba0bac1ff132613b435c806b0122247c517855f104904160828274822b223c08a879b134d00263b780088123264c349848909ba0bb4029833280d7264c24481ff02d613b40358277145e0a5c27c817900920242035c993091207fc03582ed052e1b2c28c4161809607da08dc1d1061502ce0f181a7039e065c0e88d910235017e02f89990312264a032c77300c9017e02f8045131a02cc4cb40659b72074202fc99300ca05844cc840700be0a220b4cd17038505860b0899900be07fc0a44161932e26340228065132a05844b2898f0b9616e43b5864509fe07ec0d087030c86252c3dd87c7067a05a44784161808a2ebc1098b0f131a263c3e18b250096183c31589930eee05fc4ca81750aee35040328d01068603fc6d28c2307a6172c525829d045e0db43278b9b02c207741f9807f1a2e1ccc47d83a702fa238c68f8a05196221020d0c98f0b72148c3e081f882eb26344ca804502ea263a02fc05f0a1903ee33388fb01f50256190817c80bf308c587860f131a01144c787c3164a012c315850f07a62f9c1dc8a4b140e172c1178b9b0972193c02f8d031a2e01941a1816103ba0fcc0d0899313321a3c0d28357079a16e426b89970ed6369443f82990e06277c2be87c70f76191c47789b3037608544d983b7012908566a082150e6623ec1d3817d11c6347c5028cb1108108561ca8783075a08ca02fc98d008a263c287805f132d066607e82f1033106964ca850f131a01144c7805f132d05864c98baf02c105f6532867901fa0c2c07881a5034d05d627f82e102ea05f43508552833323ec10a830a82c31ddc1e441179962066207dc7ad022e03ec0fe816080bf109c02f4065932626640328188842b1eb40fe80f083b3347c08888fb0f5a076407e819701e207f40d38a9f064e1dca043c301098632ec17d400d801a021a0b1c60f02c6264a108c993149a092201fc03f1b32202a107cdbf042d069e6df81a681f736f407d41fd9b7a069a0f1cd991b51077665d880483a337142bf40fd9b8a03f20e7cdc50925042627881088387197408441a1892a04220cac4f10cbd060632e866082ff28544db41778c2e27c20b9c6171a19056e5148d0c82af143c2e582970e8505560fe8994829707fc0f1406b80d6264a06ac3d501a9031e1518992818b10d44c940b9852a263a04fc487013d0196032898d132e0114059c98f0b961c0c2b585210ed625ac37385b910fe223c12784e70d42120416689b50a061baa032c045131a263c5188064815b012c5d785f7146602cc4c94065808a0194611829c80cb01140638b0f0c1e2c944c6898f0f86012c3158baf0bee28cc4db806513e605ca032c1551332056c05689971a822c3c3078045164a26344c787c3009618ac5d785f7146626dc4c98dc5198a143c0628c2317360194525877706b60f2416280b905d2055c68184270295055e4c68045131e0a541bb8da51a160bc447d83a70cde055c6de8d910f59056e0ff814882ab01140638d01092a0554611829c818f2c3c3078b25131a263c3e1804b0c562ebc2fb8a33136e264c07f8129018d05564c68045131e02b44ca8997084e052c2bb8d011a822c3c3078b250f86012c3158baf0bee28cc4db89931b8a3314611812b14962e6c10187770792198416281548297143c02fc4ff00bd04a61b6814a81c7292c503814a818f08443bb40b395121dda056c7ab008a263c43d898d0b9a26644b880b30ed602b44ca84d7018e01144c6898f0b9a25c44c980ad132a135c1e689990d1e265c05987ab0e0619ac029856b076e038c4d98094818f02c410082af0b72118412e4095818e0252071c9710b9a236421686030dc6) (q (ReplayFast.packedGroup 6 0x2f9c06384ad1356077400489951a0200a46c88033052e15dc2e58da510fe080c0c6870700fe0ddc333866f01fa065c07881fd0f5a23ec68b8732806726644c9857703fe05ac2768da504aa119c27c8263130a02d41f98a9f00fe199c33780fd0066345c399403391f61eb40fe80f1032e143c1854029932600244ca898d008a263c0ff85cb133205ac276896b005200cc011850912d60a044c98777001226542bb8d01161e183c4c68045131e1f0c592804b0c56017c3eb8c2314960a745fd8baf17ce031c25689ab03ba2604327899909da05ac48e81ff1a82369412a846704c609cc05a83f30a9a2a7c03f8b9b010e32c45028a830a2e18c447d88e3074e299408c81fd039e0c2c0e88db91b221dca019c96b001226540ff8045131e26342e58999132605ac27680291332264c3478777001226542bb8d01161e183c4c68045131e1f0c592804b0c56017c3eb8c2314960a745fd8baf17ce031c25689ab03ba260432784ed02d607fc0118d411b4a095431d846709f2098c4c280b507e62a7c03f854d1736021c6588a051506145c31888fb11c60e9c53281190166277466282eb011a0c9419b8060805321fc21383350f461a9437686ef08c61ca42b585fd0a490026587860f131a01144c787c3164a012c315805f0fae308c525829d17f62ebc5f380c7095a26ac0ee89810c9e264c4cc84ed02d624740ff85cb004635046d284d7010a143c28285090eee1ae404a8b9b010e077c43f8029008a263c019887f00be2fec6118be7164a2c3c5d789930eee02142878023012a2e6c256898d0f86077c662808703fe135c35c860f009618ac3eb8a4b053a031c4d581dd1302193c2e58d411b4a002401f82970e0e2a7c2b780cf02b60bc447d805d004635045f38045164a2c3c02f84ad18462ebc5fd898d131e1f0c4c98777010a143c04a8b9b010e183c025862b0fae292c14e80c7135607740ff84d70d72172c43f803f052e1c1c2b780cf03be056c17888fb153e26043278da5066a340c0b482ff074e299408c81fd039e0c2c0e88db91b221dca02ec1ad0e8223f447c8cb10e9e1554355818111c60e9c532811903fa073c1858d9100c900a60b78d9100520a5c3838a9f0ade0172014c99302d60954014827300bb033c0ad82f111f61eb40fe80f10616073c33781690ccd00fe04284b30a1e00fc02f81ff1332264c31d80970d1e135c1e6835705f21f14149808100ba205c156405d911e1bac022898f001221fc4cc816b131a06b41b488ef11fa106c1848797114e0df4223403f804635045f38045164a2c3c02f84ad18462ebc5fd898d131e1f0c4c98777010a143c2828509012a2e6c043860f009618ac3eb8a4b053a031c4d581dd133213b40b5891d03fe095413980cf0066077c0ad82f111f609842598cc509ae1ae44c0864f1b4a345c0e183a700ba0cd44d98d030f420bfc23c8a65134a32c433c838b007e069c1078125023501761a283cd035a11d4270817e8067017c0ff84d70d72008c04285090a0a143c1e68993133213b40b5891d008a263c4c685cb0912024c1758105052e00cc175805f1326024c0ff84d70d72021428485050a1e0f34022898f131a172c4cc816b09da12cc12c895b00d61e5c493891f10fe0244412818b04a206b423a817e806705bc01983a310fe01744d9809101b60b2c2178339087a10dc089810d0c8e039202ec1ff0e82114c141833b135a1462019c4d703fe13b4019805d048a07ba04ac095133104160ff8999132605ac27682550d1e247424482eb011a0c9402780490e4e0a8427b83e9065e0aac21740958a9a04b2042c4d7161e183c4c68045131e1f0c592804b0c56017c3eb8c2314960a745fd8baf17ce031c25689ab03ba260432781ff0b96008c6a089931b4a26640a48d91012a0a5c0828b9b0eee1ae404381df10fe1c1c54f856f1a2e033c0ad8084820b1a6c16f40959332017c276802303fe22bc6c88b0f0c1e2634022898f0f862c94025862b0fae308c525829d17f62ebc5f380c7095a26ac0ee89810c9e172c6a0899302d6369423384f9130a02540ff854d029102565cd8777010e033c0ef887f0052056c68b808585e223ec3d681fd0386347c333866f039e065c0e88db9062a1dca014c99302d636d40f484170a75008e4cb8023131a01144c785cd1332017c4c9816b09da021417a875312e226540148105012a0804258849f0f02255c0f080ff107224cc00586a312060ab4224852d079a255423e87a112ea214204ac98d008a263c0118105132617340148085132a25c43a982f510f21eac1e683b300f6025414b8157057e245411b86db0d460ab43fb852d0d9211f40e382bd053e055418f4095931a01144c78023010a26544c9805f020a00a44cc897100f6142428283b3079a025409a4155932a135c4a182a9045904d60b584ed04aa265426b84f9043605bc1108225068a028c270803903ca05fc08ac1bf0316114a082c08506ae2652014c98d008a263c4b88879012a17344cc84ed005103fe3a98993040e08240f08324812b265c3fc8045131e21e44b48023131a173444787ab0dd62164432885d0dba002408a4023961e0114592898d131e1f0c4c9805f17f62ebc10981610c1e012c31587d7095a16d45f380c71516308c4d581dd020a143c01180ff06da193c4cc84ed02d624740ff89970b9a) (ReplayFast.packedGroup 6 0x264c37e800101a2033448588eb0d4626cc49581b90bda25dc3a681c5039610a2049c997006a265449d888f001200ec02b8317057a13ec18c80f504fe264c04a81510123002401d82e50121015e1ea80088083345c2bb8a00806b00d4004803b07c20b941df86bf076e1b1c0a58998806b04d4004808909ae265c447896906ae00d402080f90f56264c02b8019003a054404a85431366024a02bc0090292135c044877d04fe0d5c01a804101f225fc01d80b680830f44004403580120f440ff8149026a002404484d706ae25fc07c827f014e0dfc28d8275006a263c020878902a61df404c82bd01ae25a43d58997111e1bac43d86fd0e2203a402b802502b211d40ce84fb11e2092c48b8955121221640ab81d682b30524004835700c5035e1ab81490012022426b8997111e080448c83d101320dfc13f81f108ea018e04484d704fe029c3be80f912fe018c01d82750dfa035c07440418292030c2e68040807323d401c88ea816f02dc1ff4041932a022402040e787aa039a07cc0f906fd04d609a899882af21743af415586c626c20a4c065001104d64c98188825f1fd44ec8784825b259c4384125932a34042bb812e823b13dc13f84ef0cb5046e01d83d5109a1ef419f41138226264a08cc0e90c8e037a08ac8d90e86067c3df411393320622088c017003a007c32d410f88221bd204ac8ff0129015602a805901d104164cb8095035903fe4ca83c7135103ee4ca84db047e05641bf40f981f20262020c041013103961ea826f0f8a00c407a40a3807a2f9c59282110e26028a020c37f0082146c3ea404f964a013a071c07907cd0326276895e818f0aac1f5810e818b025c0fc40b3895a2fec5f38a4d017a20a405940b58772038a01ec03d001102ce081811c814b0bbc462855b0cf9028e0c98910812b09fc23a803b0d2d024e004899304fe266441b81b70f1d024616a88210b01023605d8896810f00d44e0407b88ea00ec07a830d0f620c6403d8696810b269449684710bd9020600489990966103c0cd407b82a2160203ac9b311d901ae4ca83d10131019e1ba8d171a3d019601e899280c3065c287830a80bf265c44a863280bb1dec592898f17f6281413e8264808f047c01b8341008d01462bb8516809f17dc0624045945e06f201fc9eb113900e64d9896c801734040148d1f0222002c019c8fb0065002e680800a80670e9c0be402390820992005c023031e002a014ccc50419008e680899511c61234005ccc503a5002600489990312264a004c99703fe002c4c680090ea6017c5878045131e1f0c592804b0c1e308c4c0862b0fae292c2e580231a82264c5fd8baf042605846d28777113a193c014829714e21b6436d887f0e0e00fc022898f131a172c014829710fe1c1c0c6837700121d4c53886db1326017c148828b161e1f0c592804b0c1e308c4c0862b0fae292c5fd8baf042605843bb889d0c9e002c0118d41133213b46d28357079a364401c850f0a0a01ec2dd8b9b055a158c21381dd1a06013c004898d0ea601144c785cb00520a5c53886db004600e42dd82ad084e340c587860f0f862c94025862b00be1f5c6118a4b13262fec5d7821302c21ddc44e807b1736158c0ee850f0016364443f8707031a0ddc4c0864f1a8236941a1803319622102027ccc5141200cc2b788f7099e0e44136806706fd00fe4ca8d010aee109c1918cb1055a2e6c2ea85bb0ac601fc4208d9104ca199c68b81d88073266400584ed041500ce0678a0502d20bc407d402980be2c3c4c68045131e1f0c592804b0c1e308c4c0862b0fae292c4c98bfb175e084c0b08777113a193c005800900463504014807b1736158c0ee8033161e183c4c68045131e1f0c592804b0c56017c3eb8c231496264c5fd8baf042605843bb889d0012008c014807b1736158c0ee850f10fe266431d809709da05ac23382551302193c00585cb1a8236946c8803f198a282401c8577014a109c15685450f5e15242b58cb1065214940bb863f030215bc33389e50cde05cc0cc40399326017c4c68009005201ec4cc850f0016283c1e6816b09da095410d84f9044e0884112816f014600e40f281150d2d00ce4ca8d01006500fe4cc899302d613b424482eb011a0324027833702ba1a743938a80805301144c7805f13262c3c4c687c3164a012c3078c23130218ac3eb8a4b17f62ebc10981610eee2274327800b004635040148b9b0ac6077401f8999001613b4105403f932a3404019cd91006500a602f8999132618ec04b816b09da09540058009008a263c4c6869b044e05242f58995082202941b88322801726340048753008a263c2e58999132605ac276847b0dba25ac35b8051050a1d0c4b182ad0016113c4f18029097e12f425480ff10fe109c2818793132a22143e483cd00ea15d2014c96b001226343a98045131e172c142847b00a20ab402f86b7133213b44c9816b04aa089c11284270a0626541ab868d079a2142004c05f161e2634022898f0f862c94025860f1846260431587d71496172c0118d41175e2fec6d28be7053a12b4063864f1356077400489951a0215dc0148d9100660a5c01f850f10fe080c0c6870700fe0ddc333866f01fa0c2c07881fd0f5a23ec68b8732807f017c4c68045131e008c6a087c318460a745878b250096183c4c0862b0fae292c3278bfb175e)))) (q (q (ReplayFast.packedGroup 6 0x46008801306c60352043c087131903960aa800881c723f4434407980f20022000c1ff0002139206bc3fd001103463708008818b263c43f89cb150e0c4a01accb1006902de1b080090dfa26644c9868e814319bc04d81fd00c3028403040b19102213c1de40a7975e264c01e8a2c814b2ebc4c9803d17ce0b9a032c0650011028600080f0801700040054033800200ca04dc00101f902660008a3e812300043f7408f8002270a045c001016101de00084c480db0004153406b800205ba02fc00111550166000841280af000424140458002132201cc9990312264a01ac9e50249000e04f881b0da500064cb8003006a04d44b58045124a1bb4377850313261b9c48f86dd0402015c00483d50076020402f8135006a25ac02b80450dce24942a68081001200ec00186ed0dde140c4c9820107aa26cc1568001133213b434787390dfa00e402c813f0f1d017e47688ef08ea266407a84ed02d61ce427b85191216218c37489950f2e03144c74059933205ac27681ab071d00e6041807701d1000e09a80030a9a265a001c999006a04d44b58045124a1bb43778503132600241ea868f132e01e439c80030f2e242c01c4003806a011449286ed0dde140c4c989990d1e00241ea899700f21ce402c86fd124e000c00489b3055a00b444288b908120262001c035008a04d4004896b124a1bb4377850313262664347807907aa265c39c80590dfa27544408003123e246449388ed020a0da41348153071e0af42f088c30391016e02d899280b304d4281896b00020ab447688ef04d20334485404580120194022404d87d626e2022c993026a00244cb8059127626541ab87dd07aa27142a6803b00ae04b426c877d0dfa03a404d894305761a4c026815115360112026c00907aa265c02c893b138a26541ab87dd0076015c09684d90efa1bf4074809b028a01e401a813500120f542a6803b00ae04b43be86fd01d2250c4ca82bb04ea04dc140835713ea12dc2848a5701f6021429f819d0099016609a800900b2020c035805f006a25ac4cb888f126a253c0ff82f307aa00ec1408081012226642a6899302ca05ac213806d011607fc09a896b0012030c05d898f0dfe0ab408286a5043a186a036c9d500da109c045896b111e24d404786a1055a176c4da406d931e00ac04f813d0c461a9c1cd83eb08121284079810704c20d1445180a1125a01b2047c1350012020c447805707aa25ac2a18827127201ec30a808e812705942ac4091806a020400483d50e722662040c00900f2024c207899880b3002402c8079012612943be405981220a04040805900d6017c0ff805700120f54052803500120f5439c8998814b02942508509047e0d1418f40a5826a002401a83d5132e24e4021896b111e24d44a781ff05e6015c1dd85510786030405f8881131e264c0b280d501c600043cb8999071e0b241c68543136607cc1a480771161024609a854d132d020602c806b096a259c25d84a706c607fc02b823f0476054c09a8997111e00d400483d512d60a043be8093063e1bf42ae83bd12720d141f886330a8607cc4c74059932e223c0ff805700120f5415e808112ce12ec25383630476054c27d847500761df404983190dfa039407480590239020602f803512d6265c447893505e6020425084a5057a00241ea80930776024434d86fb0d6219a2048c05f006a25ac4cb888f126a0bcc04084a100121294049899302ca035415a81ff00ae144c15e80a5132e223c15e84a1094a024c4c98017012211d415e8057006a25ac004816501aa033415a82750f3a26cc226841a814b09d4121898708ea0242049c00900f205944c94091801200ec26884d509ae128401a896b126a07fc02b83d50e3603d418c83bb0282024c00b80911366264c17181e70e99024e18c80f50af609d417188a5136619a430a860b09f902460ff896b14b60a5c3a6899281030af40ff8997111e015c01a800907aa08ec11f815309f611d401d82810efa01e407a817f0a12133406889f480d7265c44781ff00ae00241ea899509ae0d5c044837f00d607c423a806280bf00243f3899510b601e400487e7132a022401a836507aa135c1bf8057122e248c035803b025a216c37e80e90136051415d83bb096e08f407d81f1014e032c29f847510ad015e004827e806b1eac09a89970f9604d44b48997111e015c0a9800904fe00d44aa87ab001223d447589b3036d00d63d5813512d2265c447800900ae054c01a89b311da02544c94035826a002401a89950fce25a44cb893b111e017c49a814904fe015c0a981ff04860bcc01d81b7037e23b447a8993039a0794349800501020af402b8009029209fc0a9899313321cac0b588ad01b610342528a9b07aa09bc17b831e810321b40fa8235048e2234052405f826a015c377800902a6265c01a89950fce264c200810480af015c0ff800900f20ed41d483a10022053c4c989990102059c35d4057826a002413f8057006a26544cb888f12761f9c4b4809308ea017c29a84fb057a0c7c05b89930f560c342a1804313321a8c15684ed02d6118c06d80910176263c1cb88110bb902de3cf815f1325024e4cb8035132a24ec004803b00ae0c5c15e86fb01261a444c9409380ae002401d831701ea024c4cb8035132a24ec09a888f057a1bec004803b04fe07fc3f389690f56) (q (ReplayFast.packedGroup 6 0x3d4055831904ea0af40a8811b048206d2016c0351325007e06185cb0e21002e0058075131d00766d280328017266403b806500ea002413f808307aa00ec12f81ff09a213b44d1814f00f201f42e5802d00120f544cc8da500ee019426881ff1346053c03c84d71a0209fc4cb8c2309da2f9c03a8b25149a02f4041803b1962345c1ca8361081a015c287801d01d20edc6a0800b13321034066801f001201940ff89a3133201dc26c82bd11160334276840d07aa134403e899700ea01a446088c3084201cc4e5406989d6264a00fc41b1325002e51e82fd036606a45cd8bc1003e040c059804d016a01bc101800b11e62ebc22d402d8dfa03a408c806900f621fc01686ad132501ee204809b04dd00b602980f70562094a00ec06506c22664276840d00ae14240ff89a3029e01e4140803b003a04c40998059005a01ec417407d80ca07fc4d1814f00f22664276828104fe020c01d801d0d7e037c06e855d01a204c4099836100ae0164284882f08e201ee0668319028e053421940778012019413f8076803f00542138075001209fc04183d50076007c00e876b0b72264c2a0868f018602fc05b870313be1f142b5873b0f7e22c41f285b90ed6005400484ff0c0a0ab4486899d13b501de0ff811080eb002401d827f07aa0232038c577152901be2ea807e809f345c027406785ee24a202ac00904fe25b402a807d145d016629f805880c7047c09d866a80bb02241f080e880b70544257405989c6015a027c195021215dc0c1404d97f61862025c30d133210440354039882200e2022c90f014100e603b8998805b11c45014015801201944ca801502a208e200ac99506ae01940228009036208144c9899510b6005426b803904fe02241f0803b06fe03e437e87c501d200b44414045808a265426b804b01162662025c009132a0194044827f002a216c01d83e109ae011407c807104ea264c07d8789065600e414086fd0a1203a409c80cb010a06cc031404586ae265201cc993001206140c3899506aa01941f084d703621e240ce8062804b01140a48025132a012a01ac2970ed6186a012c04500720094208887b0f5605240ff897104fe044c4cb899300762664276816b006a013413a86930996016c03e869b14ce0da4485804f03b6176414b80590d9d016e13f804513260094208803b1332013413a815f00b626cc054405b804a104402284f703fe265c01c811314ce242c3cb8993133200d40b584ed10f609d414f82510fc604bc0bd838d04f1016646487010d89013e4cc816b034628bc06980cd14790136041804d054a0ebc1cc80de809b07fc02c839d076e0b9441040259326265c4cc80450292012c0128994809707fc26b8764804b13b4022803902d613dc0ff82510f5625c438b803502261a24186827f0076009413a815f02a202a404a8074804b00740418073004a07ea022c9710f56264c02287e310ea044c42c868900961f8c3d589710086265a025c081007603d423a88f113322554276816b03da036c18f404388222664276816b115a0da434d80d9008501164ca808909ae0d5c1e880f8807326644c78993006b02ec276814903fe05ac147809f00de09d401a84d509ae2654172827f05aa04840af403583fe1d92013c8ed118e23c2012c73b0c0e037200bc045001200e44cb8999002e07fc01c8997133213b44b8899302d600241ea88750f561a6c35086a30fee26cc0f2885901fa25b4012899913261a6c0f289b300120f54022841100be01ac04e899505ca00d43888087076e19ac000402591ea1e3c497802709ba263c14b8053004a0434464860704a2087445840178f5625c44c9836911de05ac1ea814903fe00dc00b82810d1e01e40258411081a0344087859f12da01ec18c8a2f05ca0a9402d807d01f5012e4c9868f00f20a040b583d503fe00dc035806d1216265402d82e50d7e0c7c0668529145e22ca022c00904fd00d61728526805300ac0b28408804726640ff800100b20d8c049400183fe2664276804509aa05ac16b800900020f5401180c911be218c04f80bb0432088c1a28511115a031c23c80ef009a26940768122804700e401e8999132e308c0ff82dd09da011426c8d91011e34040b580091b4a2fec5f384ad020215dc68b8b25149a02f44148a4b02520b440118b251a0215dc68b82e501c612646a0866701d602843d688fb0e66080c4888713175e0842011cb1101fe1ccc0148999184633140ff808f1a022fec2bb8067004606445028baf19620412011c999132e07fc0478d0109da00245fd857711f6019c6a087ab12e232c4011869b175e2e6c051877700b9008e592898f133205ac0048bfb06d22ebc45680a3144e035401140298f5a0d9c5888be7131e265c6c884ad17f6028433c8db51b6e1de406b8061088a069c3e68773175e308c592804b0e2624446628d011a2e013c4d580291a3e00d2082c0a30ef503fe588803d17ce2c9452680bd1052292c2568bfb040603fc4888171061d03fe588803d17ce2c9452680bd1052292c66284ad17f6080c48887130096049c658856f083903562fb80d481d7263c3bc846d0cfe272c3b4876f00e6269c43380ea81fb09fc0f28a4e81e3096c2f9409b801202fc33a4015801e005407f406180c2026a026c3f10099016e1a7805a8127024c00440e781ce263206ac03d0535) (ReplayFast.packedGroup 5 0x44282800500da004c28780150aee00346808d17014e308c0528829149604a41688be7198a005c6a0804d04061ccc0198041140a32c43bd4013869a0d444c286b309f100464c9800500020052007c113002e350400e40059332103c03c80a5175e264c089801500ca26644cb8009002e004c28784270aee0344207840b00620a1c1ea83bb0946345c00880b11b2236940ff800d1a022f9c6a0800b184604f400d86ad131e2c9424d876500a6084400280b507720b44525866701421eb447d8733040601343b585b9001d006608980150aee345c0068d0100ca2f9c00b8d41184602d41dc82d11496199c1018044802700240328999132e10340688da5082200346808be7198a044c005801518460c345cd827f101202f416780b50772292c00989990012039434e802f1325004e59280191366264c5d7805b0eee116c4c2803f0406015c0098a0519621dea00cc0090822044c01d83d50016150c22980f50632264c04a80550b65004e08980171a82005402880410065003e163858b018900364cc800f001a264a007c99900d6103c03c400d822600f4004808909ae0d5c1ea800b002e006442d827f00760a04006800f018217ec01581870d5a27ec36b805d131e016c03380530a1222040a18647003e09d440f831305760e1404b808503fe05ac12b400d807a002404484d706ae0f540c4827f00760a0400b80230026081405f81ef001a1b5c11f805d012e1424440814301e615044c7829702320c4c0b5850b12de014c496847903a9008e26b8098803302440258996802f265c4c980190012005c00a84271326002401d899902d613b43d589710016178c2f385e512ba263c296853906d2150c4978475012a054450d8274802f009400b80630499006e206869d145e24a200cc019132607fc4b8801500120b9421380170186178c2f385e512ba263c2968543051e266404a861b043a1c4200bc009002e009200cc149014a20a42568be717f604046118a4b06da26644c98489006a01245d7800902da21ec3d58341006e26446c88da505d60f541a181ff12e2002c00a8d170aee1f8c1728b111962159418c81630f4e0af423a804d0e32013c00c899902d613b448e848903fe00541f683e9073e0e94198806900461b7c21784d5082201ba00cc3390f2e0e3454f801911e62104067873306ce02843d683751a3e281468084d706ae00e401340198032006c3a485f70bea2c940d7804680df10ec2d4403583fe00540048025084e1794156803480d30e7c1d2808a80af15dc03f40358bce179429685e3131e175c061814912e2002c004885510a627244768475007609fc1ea80e105d6))) (q (ReplayFast.packedGroup 4 0xb443338da50772292c662800b001232c41ea898b000e00241ea8c2300ca12b40078911000a266402f84d503fe01b40898001002a109c008899317ce002c473849b153e14dc01f803702e2000c58880b9023e09fc30981e5005203c41a58058800f02843d688fb0e660fcc1a880210ade02bc0b8803f0026008413584f706a2001402f84d503fe01b44c9834d0d66044c00589850002002405c809f051a23dc0f5827f000d004e588803b00070194002805f09aa07fc0368001175e264c5f38009015a17d43a38b25173604ac001400f80ca364408980171a8200542bb800d1a02345c0528be7184600042138011016a0b443338da50772292c662800b0032126c101873311f61eb40078773008209ac08b4011975e0b3c1088163164e04ac588400f8cf2069c030400193260054002800f0a1e0002007c0051332017c26a8baf132601945f380111622308c0b1804d001a34040898015002e35042bb8d17014e02944148a4b02520b441018733001e010400281ff198a002c276806d00262814658877a80232ebc4c9800503fe044c00b800b002a0024008850f141e2664276805f02d6195c4cb801b059e08441ea830d12f62c9c592853d0176188c06488630fd2042c10c82230782144417c804280373694089800b00ca07fc4c9899909da) (q (ReplayFast.packedGroup 3 0x544cf898f196200143b585b9000e0b6c2e5890d0c0a109c08a400793260024000899906061a3c45b8532800b0004175800907aa044c00b8a0f078236944cc83e90a0a14240328be7133e2c946118005009a2ebc108400580ca364408980171a82005400480010aee345c2028c23133e2c945268be7017a20a452587a705a2199c0ff898f0baa01c447d87ad014236d46db87790a6e10ac46084430f3e25bc13d8763005a272c0734003933200240008113002e0f5438e836106c6000400489930d1e15ca000c99718460194256800f122226646c88113002e350400a8577001a340468b80a517ce00042138011016a) (ReplayFast.packedGroup 1 0x68009000602fc000899901a2264c0494003932e3404001850f00020bac00483d50226005c50783c11102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840008090000800400000000000000800100840200004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840008090000800400000000000000800100840200004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840008090000800400000000000000800100840200004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 77, 86, 91, 100, 115, 174, 187, 204, 207, 215, 230, 235] 0x840008090000800400000000000000800100840200004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
