import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22e454889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1a626c49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x10c15d) (leaf 0xdedb624c)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a473869)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63cc758e3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe95cb252)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13623c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x122894)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1422741081d)) (.fork (leaf 0x15629451883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x103e003fe)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c437851) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17a2c45688d) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148689510))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe3dc037e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc8589310)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f725e)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb8569236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf0dda256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11318d) (leaf 0x141852))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd7da8248)) (leaf 0x10f1bd))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x109e0c416)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x9611421803) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe0dba372)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1021f43d83d) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc4d82302)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x72064)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xfc5f13e0)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xee1cc33857) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb4561234)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2744688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd45a1246)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac668cb)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422644a889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe6dc6250)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d638c5586b)) (.fork (leaf 0x15224444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x121812)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x101dfc260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1ec3585b) (leaf 0x126645274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbd5732e4)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227c4b88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4778d1)) (.fork (leaf 0x12223c46889) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdbdb035e)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xea1cc32863)) (.fork (leaf 0x1111a7) (leaf 0x152874))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x10ce12422)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdfdb836e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c54869)) (.fork (leaf 0x104a07) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f23c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb255d2b8)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xeb5cf252)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd259d338)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xde19c17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x105e04262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13683c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2b45282d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1288a0)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14624c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xca58d240)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x14227c48821) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1005f925e)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ce31c53867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213425845) (leaf 0xba56d236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12c828)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac6786f)) (.fork (leaf 0x19e27c4788b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd9dac248)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ce2dc53827) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c237c6789f)) (.fork (leaf 0x108a0f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15a2ac5282d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x144858))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc6d8623e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12f8ae)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb6565234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10a163) (leaf 0xeedd63aa)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd5da4346)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d452825) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe7dc8250)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xce595242)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x13a2540e815)) (.fork (leaf 0x14227448821) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x102dfe3fa)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xbf57723a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e26c4781f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d8aa)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63d479873)) (.fork (leaf 0x16224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdcdb2362)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x10de14426)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110619268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xdf5b736c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23a473869)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x87)) (.fork (leaf 0x17e27c4781f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12e8ac)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e639c718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb155b2b4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762744d893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xea5cd252)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15626c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd159b244)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xda19416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1318b2)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021c428831) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ba354668c5)) (.fork (leaf 0x17a2b45288d) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe45c1380)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f63b47586b)) (.fork (leaf 0x14622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x120890)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf825e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021e43a839) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10114b) (leaf 0xb956b236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf1ddc256)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2444788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10a60d418)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1121ab) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x146685286))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12789e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d239464869)) (.fork (leaf 0x1021f42e83d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11f88e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e899) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xfcdf23e2)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb5563234)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x112a23)) (.fork (leaf 0x1422744681d) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xee5d5254)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2744888d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd55a3246)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2a452825) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x132834)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1b235c6a8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe75c7250)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15226444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xcd593242)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822844e891) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1025fd3f8)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11d80a)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf5de4258)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdc5b1360)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec558a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2744c895) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe05b9370)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1021f43d86d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc3d802fe)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5a034)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xfbdf025c)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da39452865)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb355f2bc)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2444688b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x123816)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x106605262)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1da2f45682d) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe65c5250)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63bc7586b)) (.fork (leaf 0x18628c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcb58f240)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f821) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x130830)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbc5712e0)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x149862))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf3de0258)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x114a27)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd219c32863)) (.fork (leaf 0x10d1a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x10c611266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021c43786d) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2b45582d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe35bf24e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021fc3785f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x102151) (leaf 0xc758730c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf625e)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee19c2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12b8a6)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da394668ad)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x124818)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xde19c27847)) (.fork (leaf 0x10e1a5) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x10960b414)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac738e3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x129822)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcf597242)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1035ff3fc)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d239c72869)) (.fork (leaf 0x1f61ec3985b) (leaf 0x128649276))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc05792f0)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023e460881)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14a864))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf7de825a)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1a228448889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12681c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10e615428)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b23544c859)) (.fork (leaf 0x1de1bc35867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b4558a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdf5b724c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e80c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb0d5a2b2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe9dcc252)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15623c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd0d9a244)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14227c1081f)) (.fork (leaf 0x15629c51883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x131832)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021c437831) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622b44682d) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe45c124e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f63b4758ab)) (.fork (leaf 0x12622c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x120810)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4c821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f73ec)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021e43a869) (leaf 0x13a844))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf15db256)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2444788b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd85a9248)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10a60d264)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x17a2d4568a5)) (.fork (leaf 0x10f1ab) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12781e)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a472869)) (.fork (leaf 0x1021f43685d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11f80e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfcdf225c)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb4d62234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744a81d) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xeddd4254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd4da2246)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x10760740c)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 24 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61dc39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac678cb)) (.fork (leaf 0x16e2d459893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe6dc638a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x121892)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1025fd260)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x126645488))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xbdd742e6)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf55e3258)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4748d1)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdc5b124a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239434865)) (.fork (leaf 0x15229c52889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d62b45588b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe05b924c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43d875) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc357f2fc)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfb5ef3dc)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21dc33857) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12a824)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x13a2444688b) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x105e04406)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de39c678c7)) (.fork (leaf 0x17a2b44682d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe5dc4250)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63bc758ab)) (.fork (leaf 0x18624c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcad8e240)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1005f93f0)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1ec3985b) (leaf 0x125643484))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbbd702de)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x10ea1b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12581a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20238440861)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x10c16f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2b45588d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe2dbe37a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0xc758723e)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f89d) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfe5f525e)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb6d66234)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744a81d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10c163) (leaf 0x12b826)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744680d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd65a5348)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x20230440841)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0xe618c29833) (leaf 0x1378be))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac728e3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe7dc838e)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11e23445883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xced96242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844e821) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1035ff260)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbfd782ee)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf75e725a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdd5b324a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722a452889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x10e615266)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1141d9)) (.fork (leaf 0xde1ac2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762b45588b) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xdfdb824c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c64869)) (.fork (leaf 0x102a03) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x4e01c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc39867) (leaf 0x138840))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762744d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeadce252)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1962ac45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x105603262)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x115623444))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da394668c5)) (.fork (leaf 0x15a2944682d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x128820)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x18622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc9d8c240)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xffdf83ee)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee39c63867)) (.fork (leaf 0x1021e434859) (leaf 0x124e42274))) (.fork (.fork (leaf 0x10914b) (leaf 0xb9d6c236)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf25dd256)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19e27c4888f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd95ab248)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x151872))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x10ae0e264)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x10716f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2644b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe25bd24e)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d239454869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc658523e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e891) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12f82e)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33857) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2844e81d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x107163) (leaf 0xee5d53a8)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd5da4246)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1328b4)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3cc6a8d3)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe75c738c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19226444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xcdd94242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x102dfe260)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23a4738e5)) (.fork (leaf 0xf61cc3585b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11d88a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d82a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224446889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdcdb224a)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e440879)) (.fork (leaf 0x1722a453889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10de14266)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744c895) (leaf 0x145683504))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe0dba24c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23a472869)) (.fork (leaf 0x1021f43d85d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc4581300)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x6d05a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xfbdf03de)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11a804)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x15a2744688b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x123896)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe65c5388)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcbd9031e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x19222424809)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1308b0)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3985b) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xbcd722e2)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14227c4d88f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf45e1258)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023c4778e9)) (.fork (leaf 0x11018f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdbdb024a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda1ac32863)) (.fork (leaf 0x1101a7) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c437869) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622b45288d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc7d8830e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f899) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf63ea)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1ee1dc33857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023e4748b9)) (.fork (leaf 0x17a2744681d) (leaf 0x148860))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf05d9256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x10f18d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x124898)) (leaf 0x3783f0600bd1742b04e03c))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xee19c2b847)) (.fork (leaf 0x10f1a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x109e0c264)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 18 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1298a2)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x122814)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xee15c1b817)) (.fork (leaf 0x14e29451883) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x103e00260)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf85e925a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13625c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x10215d) (leaf 0x12689c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x134838)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc061d189c907390bbe2dd85bd133d0b9e6f889311be50b966fc845f1bf50b86420883f02990b7e5d98bc885bb146434240c18182262213cc93f04f1058e4c581691392058a16dc0e702a50b5e2e685c4856b37740c68dde856727540e442af83d609ca156cda91b56221c44481528557054c154c7090fb10a9e49f894704b90206040852713110a666778d00852f357c0c58d60852737f41494295931e0a8417141938326381a149c1931c090a464a2893d133d0a2e29f850285130b944c7428591822902141cda9075e36aa140c761145e1d7a0c9ce010326380a13dc9890b0e283c2c44279928e267a13bc64b0c92053212bc257130d09d64f482e484e706240e3416982d2262a135c68914461a02134c2e3131d09763c6878f133d095e2b18a0f0ac1094e173898e849b1c3c495885284930e7c4ef83a0848b1cf438187608487262c082840102bd09064a6867e847f179c0a6423d82b2172c30285c483a307444eb81ca82c7058c4c5423b8d3208ca11cc98d0b96196411bc6d10dae267a11ac78314561e1a119c7910f16054a114c4d70f221d92111c7ef0445089607587d504471fcc0a940c98a2a144c4c380b3018f031c064814e81d71f4407587d48443388c71941bb8376318210fc1bb18bd08760dd8c5c843306ec62d4215837631620cfc19f16e9084e0cf8b728423067c5b8420f833e2dba106c19f16d9069e0d38b668417069c5b24209834e2d8a103c1a716c1080e0d38b5e835706ac5a4420183562d1a0ffc1ab168907ee0d58b4283f306ac5a041f380162ce20dbc1b715cd07a60db8ae483cf06dc57141e1836e2b82046c08d158d06be0d78ab683bf06bc55a41b383662aa20d2c1b3154d068654c81a1034a2a2a0eec1a1150d075e4c285ea83a726042ed41c5930213720e1c92f0a26198a0e0c7b9131e0c3417141bf854604ea0dec5a50b4e267a0ddcc550002315a0dac68b0d1a1a3c34881530f521eac4cf415f82be262a0d6c847109205320d5cb3d02b22cfa0d3cb5b16ba041e4c5810683472d2c4e38b4c824f2ddc0938b78833f2da40bf8b6a83372ca45938afd13822bfa005caeb001606a40db8b2303362b5c5738af7001606dc0468b2303362c945858b0d15fa2bfc5798ae503762b520cdcb1516262b344de8ace801706f40df81b715d206a456d81b5159606bc55e81ad033e068c0d381ab0336002c7188e2f1499002e0058a5a8337066c53441ab835629ca0d3c1a71501068e0d18a90833f067c55041ad835a2aba0dfcaeb15f506f60db81a9011a2c3c5888afd15fe2bac57b8ae715b206ee5638abf13722b020d0c1a114ea055453b41a1834229e20dbcadd02ba2b7a0d4c08d036a2b22046c1b7037606a40d281a115362a7454a8a8915162a1453c808d14ed06ee0d98aaa836f06bc55c41b5836a06cc0d68aac836b06bc55d41b39546000c55241af9562055c55941ad833e06a454f419f8346067c54741a3834e068c53f41a78356069c53841ab835606b47178e2d149506b60058a588357066c53341a9833e0694546419f8346067c53e41a3834e068c53741a7834e06a47168e2b149106a60058a56834f066c53241a5833e068453d419f8346067c53641a3834606947158e29148d06960058a548347066c53141a1833e29ac0d081a31c4e389452141a3801629420d0c19b14bd067e0cf81a11c52389c52241a18016294a0cfca610337260c52e400b92fe293a004c00913f6002a0ccc00913f2002a0c9c00913ee002a0c6c00913ea002a0c5c00913d6002a003c00913b6002a002c005135e001a0bfc005135a001a0aec0051356001a001c0051352001a000c001134e000a0acc001134a000a0abc0011346000a0aac0011342000a0a9c9851302266a0a7c98312fe26620a6c981130a265a09dc97f1306265209bc00b12fa0022099c977001504ae4b8800a823f25bc005411392be002a088c95d0015043e4ab800a821b23cc005410b91de002a084c825001503fe39c800681eb1cdc00340ef8e6a001a076c733000d03ae398800681cf1cb400340e58e56001a070c6f50005037e379800a81bb1bc400540db8c02001a06cc5ff000d035e2fe800681ab17ec00340d38bf2001a066c5f7000d032e2fa8006818717cc00340bd8b86000a05cc5bf000502de29d8006816314dc00340a98a6a001a053c533000d02862978006813f14ac003409d89fa001a04cc4fb000d025e27c8006812713dc0034091898a000a047c4c10005023625d80028117001c25c80048113001c25b8004810f001c25a8004810b001c25980048107001c258800480fb000c256800080f3000c254800080ef000c253800080e7000c252800080e3000c251800080df1254004406d88ca0022035c425001101a6194800880cf090c002406584820012031c2390009018611b800480bf08d4002405d842a000202dc21300010166105800880af044c002405581de0002029c0ed000101460758000809f0244002404d811a0012022c08b000900f60448004806f0214002403181060012016c063000100a60308000804f016c002402580aa0012011c053000900860288004803f00a4000401d804e000200dc025000100660028023000d005e002801f000d0056002801d000d004e002801b000d00460028019000d003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8221c3c007071e0e4c633838718f90e4e1c98c8a871f0e3c64c41bb986e06ea103cc35040d07ee61981fa842b30bc0f04007889208540038c2d078e30f2003c0071895112660b84479806110e5f6844197b2109e5e383f9976208365cd8203824e2e1a0fccb2d03b9049e1c58127041a080c5a78b2b03f1049e0938b7a87172c5c110caed1601069654281a483d32a0c0d241b7844206dc0f48e18836f06dc710422184420e2c0f48e16871706dc70f42b5856a376c1c58dd0856b0ad46f24395872a37641c58dce872b0ad46f143898712375c1c58dcc87130ad46f0438387060e346ae4383852e35aa10fc21f071a356a10fc2971ad1087610e838d1aad087614b8d648433086410e8387190908761c98c9284330e3c6504211842208641c38c8284330e4c6484211871e327a107c20f04220e1c64042118726323a107c38f19390826104820f070e31fa107c393191908261c78c9a837706ec10483c7188908260038c52840f087c10383c71885081e0038c5083f708740fd83c7188107ee0038c4e83c308640f083c7187d07860038c4c83bf077c10881e716a608220efc12716fd07760ee820f040e07ec5a841dd824e2df20d2c1e107060e240ef81a503ba0e521e0c5d913190dce41d85cf0c7e105a18ec823063a26221b8c68b0d1e1a4434683710e36054c273878306c60dca1bec68b0d1e1a44346815306ee0df21aec3a3064a0534274835c865f346468d832f07810c6e49583cc862b263c152830d07690ba61748315063503c60ac833701e603c21abc1570a7e0d5a1d8c15506b90b5e0ac82d68583062c3fc8826857b055c145428f87f206341d8828f084d013615f89df058100c60268031057910ee01b804f057910e616189bb057910de0e489d1039904564c686611412197a07ec17f075a03f40b680f7022902560ae8094886b19744c644318cb62632000c0010df510b60c688f4885721544c841998332125a057c0af130d0bb6176898e85d70bac4c7442985d2263a212c563130d108e2b08986884315944c3441f82ba14f20ebc10703ad10760c5882686f30de44c8441b82b203c2059c0b3130d02ae0558986815b02b44c3402b82aa00aa0b2c16513150e061c0899086f70dec4c84419831a109a0b0c1611315105e0ac85c4882b215c4c8441390b22642204c6591319101e4288990880b16344c444038b0e26221fbc58f13110fa62c4898887c7162c4c44009801212820e9c99101f2030c05c81d283ff1a3413541e783fe079c5988b3316522c9c0cd83e303ce2cc40cd8b2716522ccc2ce8b1516322c0c57581b287c7261c0678b1316322c0c57581b283cf079c1f183e903ce2bac0d98b0515da07841c1838903be06941ca81dd150626cc54243e983ce2bfc5818aeb03650f8e57e8b0315d606ca05dc98903ee010c05d424d849a264219ec33d02750f760048473094102fe05f8988872b0e5454b42e785ce37da1ecc2e71be9079e0f38b1e87130e24561438387062b421eac70f101e1f421e9c98d0a220f464c6868f0cb90f3617d870f0fb10a36665828d19990f2e5ff869318010f2668c87f51a350f1e61d81f518710f166068bff13b230021e1cccb0f2633321e0c7fb133d0b8e171898e8097012c27589888773144440783b784660df40a9416782ce262a1dac2e913c20b8a1d9c52504810eae3a384d30ec10e8e302860b029907d60fa86ef13110cb60ec81c883e706440c7813a8357103419641a982aa13220d3c73f119e1da20d1c5cf0cb1067e02a805d027502362f2868d0d05002e0d183a3033e069c0d78b590356002c575808d15e607cc0cd8b06801707cc0cd81a916162c840058b3a8747049c5c141a3972a2e4c1d181a317090e8e0d78b550416084c100c127170106be10083a303ce2c840d781a916190e8e59b81e7163a2c4c58a8b351652270c59341e7835e2c2457581b383422bba0d7c1a1011a2bd20d0c1e707460eac0d781b3072a06821d5c38915890e8e1c18ad2872b0e544c48a9309d62a521caca9300962a52003cc47000e31221c9cc87000a32221c7cc950e86325a1c6c38d1312354c18e8d50871b35444118d528717372446c8dca83d3384c0cc8e14836f386c0048e1c8353023457c81b7070606a456b408d83d20e2c1c4808c87170e0c56a4389957e263428a8ac0870f31ec1188c78870b263449685d70cb10e0e5668081159d0dfe6628cd919b6332c6668cbf13ce32da1bec7090ed10dde4058809133d0dd6347868d0465085e000824b042d0dce3cf899e86e31dfc3c484e706c6054c3cb899e86db03d40a940e78f121e0c07384e702a50d8e3ca83628437238446688c0842f086c10b436b931a175c4c6892d0db2197a1b2c65f13190d8e3cd815286bb150426784c886af1edc284850286a714fc2a0814c86a31cfc46788c0869f262428c858901621a121a6c98d125e196a1a5cda9076a36aa1a4c98d019a030c32d4347867e1a6c12e43438cae26321a0c98d0cbe196c50286de867f1a743508232865f34644008d1a837f0a7c0df40618572018415f432d845e0e62195c835106e0532194c59702a50c9e2b48986864b1d243a5814c8097012c4c5432387560eb40a7431b9046262204fc9890b16027c2c3431790a62642189cda910fa36aa188c7fd1006054a183c1ef02320742182c2270756)) (q (ReplayFast.packedGroup 6 0x263428880a7069a02c406e8347133e0ddc16045819b2a0a0c2508da11b660e9a2bfcd41101e350a1d4cc630e2231920dec3a90379007e4078224803b103c1cc805b0276007c00e815e8afb04640ec81ca8af71c3c42d457991fa23022bbc9911066233c2e9824c848315dc12043b3929a14941d98577819a1a122baca41123515ce18e830d046a139c4c4456f84620ae41618081007a19fc19181070739153e345854e8adb054c1db8709055328043b341338d1e054c3488375101e15a407281330f11028604080a1057e054c3fe82a88ad703940a985110faa200c161823081cb1c2407287d880c3263c4c4830d04d2018415c80c700b6030400e81f28a4326343488569104214844c44037844a1a3c1ba80368ad31a3c3458153076e1c2446988cb0fb21fdc4cf40a18a2202843ea44e38d1a138a0d3c189131a05fc34681d90d0e0d242f28305004502ce38781a68047263428a85130ac202bc00d80230165159e38480eb0fa6202c40480e50f122384473899e8acb2384473837c897726340ec80ab0ac202b402284310bae0f0408c84ba816707cc0a7805b087500de0a983b701d61c2446b85150a261d9c3ec803b0ffa076408c84df0166013401b84b88257238c26084c881bf037c095899e8ac700d40a745618a2a144c05540e98a2a02aa071cb29164e038c074814e86571c3c19585d30002157e20b814c8ab708b418040d781ae0d92205c1f108160022098c1310ec2000401d83a303b205cc26f4559829a172420b45578dae0d922aac6850d1e1a342a9c15304461c643f5454f8d22267a2a6cced1a7233f42a4cd111a4d151e5a680f91695151610f8d788a8704bc0e3453f808e12fa08fc98f05ee0a24128824b03e5024e3c8898909ce0fa43c180930b4a169c470811f133d14f611981530e321e2229dc5cf029914e66e9840f1ba90e9e254838d0326118c1058293036d06f61d3899c812726241f480930ec6232c0de453783b20c1a29ac79113160764183898909ce0fa43c180930b4e1694470899f06ee234c3b145338d1e054a14ec611053a1852298c8e1085914be0f8899c8a5b096c12a81f28a57263c21489e3051114a626b852791ae148e3b18a250ec9100e4c484e7080514860ec83068a2f1a3c34245058466054c38581a68a070e9c1fd83a08a031c2c3d3876489ff0c5c06b8412839b071c4e781cc837b234c0de44fd8d1a1a1a27dc0db01a61a1a27cc8cf05571c3c04cc76101321da2112c22504461444155432789aa165c19344f78e1e24e43e844f589b223743b044f3930e203426c84f1930e144c36a842489df26240f780be814f1024053836489db264419e841489d724e41ea44078ba6225c20344e5929613041ba823309c7179434344e187320ae4083808104d5043e087899e89bf05044e28146835313440d444dd8c0e180c0a644cb89a606a219bc337066a04ea264c15304661c6c3c444159322104c20a870b0ba6054a076c41501da0c5a263c5d30861131638280008987144421a80b70fa9130628c868f0d12285c342433d90f221ec0a9433b86760cf225fc02f023600aa25ec0f7028904f609e89cd027d12ee0a384b982da05c40a744b784be098409d44b5907220ec0a644b38c6a2632258c71f000112be6948d0d19e233e2256cd831b3d08766b98d47043912ae68f8d32890f33d4687445b99ea342222cccd119cd11560038cba88a7329c65d438f994e330210ac215071d113e6028c18889b301460f444986422fba223cbdb17dd110e5ed8bf4841b08345e44127824e2e8a220cb891745109e0938b9c87f32e245ce4387870e116c6904387870e11646854387870e115467b43878412114c674420983c2113c66941e1800e113465e4007870e0784104800718d50e1e1c38ca883c30fe40f0844918610fe61fc844718350fe61c58443180d0e2e190844117e10c8617f842717b90bfe10683f917950836101820d1769080e0938203173d049e0fc812717150a2e3de850702ae1904290828a85cf23b4270429d92aa17c2102c96d0bdd0676102819c84cf0c841334221890e0bfa109c487053906ce10981b3160506860d0821283bb068458c81dd07162cba0fcc1a103f2088458d42b5856a0b9a230c46105cd119615a84648953118423244a79b4e36e2252cda51b71128e6d38db6894336946db449f9af6364224ecd7b1b1d126e69e83828933345c69644979a2a34b224acd171a55124e68a8d2a892333bc681448f998e3372246ccc919b9122e6648cde8913086465943c7878e32ca23ac3c7196906ee61281ba88e7309c0dd447197fa3042237cbfb182111b65fe8c1288d72f445f341e783ce2f02234c1e7177d002e5df800b1751084e58c81f88343084c0d08af084272bb458241b79c1206da105ce091c1d06be0d78ba6840306bc5d241e7835e002c5d541df83be2e320d7c4690402084c10581e7035e2d5a234c1df1721119e0ef8b8e836f38340db41939bfe064a173cdef05cd11966f682e687b337ac1ec44639bd20f6215acdc7056911866e282b4872b370c1ca438d9b820e521c4cdbd07110e0e6a78382843f353410f42979a960a5c1c68d58852f0a5c6b3445b9a0e1166679845599ca114e667844f997211361c38ca4843331d410c43c798ee0862108cc7304210e4e6388210841f31b4107438f98d2) (ReplayFast.packedGroup 6 0x31c1ea89911296117c17b82f905e60c14132894b08be263c00f800b018e0f544c8830505ee203c4c8894b08be263405080370ad609ac3c481d3046503364b280cd125e2632066c98f05ee203c2ba8433131a018405082450d0901862ba8433131e0be4179817f019a02044c58061081604e214dcd190622346a132c98d081e102c40780a1006e09ac08383a1037a0794160401d881e0e8400e81e50379031e4c5898f04d209944a5840f11c2117c17b858f060a102c0bf880f05f20bcc4c681d90d1a138402d823102b61a2404082bf0372031c4c6868d127e251c2e882e706ca1b5c13c825d0ff610742b88786818f031c4c44265931e0be417981191296117c2c78305081605fc49f8947131a15f40ec868d03de07944c481bd060208c43c4879304ca15f40f78989131a252c08385e10692142c2aa42658d12020428f82bf04ca27240a5806d0ba20b9c1b286d704b909962be81ef1312117c2c781e5037a0c04118877f09d206b44c68119060a05fc28185550742267411e8151059e158c26f421389122f8c5d0848f17ee2edc14c8c0d179a30845ef820717e60e4c6048caf183a330c0fd8cd9041e33b46558cfd197e344466a849919d6126c2578d39043e35e424f85811b1635fc419870f119e216a0e2c4c505ae05320dcc40f060a0b0408c81e5037a0e840a584df00da006c01a8793053622b4109826504c5056e08383a1037a0794160409b837a117c28183a1133a054416884df0fb2235c38183a30af1025624c84af09361512036c4df006a053c167899d07da1062005c98f05ee203c17c82f3061a0c2c4c4832b001624bc4c6400b931e0c344c482f7101e007c5f583b90a32026c4c582c10102263c18689890a3e146433c866f00da2e644a5840f11c20bdc4078947127e0764614858f17aa2634600845f05ca0b5418583a9078615fc6788ca305f20bcc6828cb71ada2f146978ce3182a06e40f281bd0602156c1d082b10462052c0ad8d19175a002c235846f0376122424782990926126c04a82f7101e1c3c46780b30ec21e3401d81c50756137a04acd7f093a0dfc2e882e706ca0d3436b827904ba1e1c2b8841d11ae02521bfcb990a72263c1d482f70afe33c46518bc51a5e338c60a8b850a8e12fc0ef820103e62e845dd8de7115a2edc5e78dbb179a2f8c2c08bdf17ee362c5f98c0d1af23024610821f183a081c69c81fb0726349c1078caf1a2232ac67e837f19d90ee600f8d05131626344a5845f127e251c4c7830d1626262418582f7101e33c417c82f31a5e0ee44a58539131a0f2c5ea845f05ca0ea41e1857f19462fac65b8aeb1ada2f146718c1502fe15dc0ec81ff060a30a408385e10196030c1a480e317322ebc5a6850b0a26002c1008aff08d62eec0d9846f179e119c0dd8be3174212245fb8bb7091e30345e6829918422f7c1038bf3072630246578c1d198607ec66c820f19da32ac67e8cbf1a22335424c8ceb093633e42578d0d1a72087c6bc849f0aaa103c1cc83a1056208b40de8d1903ca348c0e58d37025e04b414b8dbb03e635dc6f3858a877307642b4826b020e0ee44c884eb081e0e840de81e5058113ae4c88107131a252c22f830b0232072c0f281bd073a08c42c6878886570cac497898c865725944c68139048a1a1428c809a819b1a14066867e848b1a442b441398aea2634271858f0d1a262c34286870a3e178407281bd03ca0b02072c4330602156c11881f302aa0902051c23304ba167c28c83e8813708cc0a983b701ca1e2444d40958f961da2036c94b0a72263c17b880f127e0764614858f17aa2634600845f05ca0c344c482d506160ea41e1857f19e2328c17c82f31a0a32dc6b68bc51a5e338c60a81190afa07940de83010ab60ac41188d190f121dfc3c6804b09d22e640e28d7f00da052c5d6800b08d611bc0dd8489091e0a64249849b093a025425f81f2812b06b43c6878f0b1e2634600894b19c6379c4b0827905ce025446c87511146051400085d50abd02565d68c2917aa26341d4857f19462f145c284df0a8e077c01d8201174209145dd8bb7029a2f3c5e685c917c62f7c20b8bf717e622dc6068c091b76308460e8581040e07ec6c58393041e35e46578cab043e0dfc2a6406d861a262422f82f305f20bdc2c7830b0afa07940de830104621dfc27481ad05620464182880f03b205fc4c68503074215544ce81510b9208f426f8417014600ec04d8035029e025403688a30ec21c441bd813907010b9e4c685d10da20d920e2c1ad01160bdc407870f119e0c6c27584c506561d844028513074600ec40382e7038902a63ec80a90fa10f5617b880f0a0a0c6c05483d48b1f2644419870f119e13fa2c6c23303a70f4c288834d142602e40e981d7040a177a1dcc8cf077213aa2c5cd8d0b0115564c6857708be15f40f281bd073a08c43bf84e9048305340d682258e06000200fc94d003e25344c7831d061a262429285551319007e21482250fce090400f892f1319007e00f898c844b203c112892f131908964a6857508662634112855502fe0ecc27185770102262c4c48305018d13be207898a818f031c2774545893a34e42c085451b15095612d8255027516264a6898f0a5615d4296898d05c6007c18783b31311161e0c28187027516163c18a290f09160e27387828583076408c81ca8163))) (q (q (ReplayFast.packedGroup 6 0x10a4181830b131607644a5845f0a5604640e581e5005e006c1308285119e235c4c884df11b2052c0a8813f07420da40cc81bc805f0c344c48d2f182a06cc4a5845f131610a44c7830d13120c2c181831d0a560a24697825f0ab60a144678991037a23640cc842f005d06ce4c581d90232072c0f2831d182a07cc01741ad823202820bac3f1131a00e42b0813f01f20d320adc561069903a64c6868d0ba20d9421886d501d104e62e881338daa070a098cd0501cb24fc4a3894b17d626341e5868d01b3263406388d70ba20b9c1b2861b019b1b5c12e8522818f0ea45ea817f01c6328c1e1898b0a720b946148b991a822f145c280a10a8e032c0ef80c904022eec5d080c7179e2edc6bc8be3179a087c5fb8bdf1a7230345f98d27184230246888207183a0e4c0fd8caf041e330c6558cd9197e33b466a8ceb19fd031e6a083c30752328c6148bd5178a08040f3846b08de06ec244848f03be2e845de8bcf17c62fdc6068c21040e0e4c6578cc319b233b424884930936127c2c08d8b1afe233c6a083c30752328c6148bd5178a08040f3846b08de06ec244848f03be2e845de8bcf17c62fdc6068c21040e0e4c6578cc319b233b424884930936263457588330e1e174c42d834d01b215842898baf00762bfc5db81a505fe2f345f08cf117e633f46048d11183a349c0fd8d39041e087c6558d79197e127c66a858119d6363467c8d771a1a0a5c6918d36816b36a444b8daa806308c41cc402f931a0f2c6f38bd519460f0c4a5845f076634140bf898b17d632dc6a08d6d178a338c1d4858f060a039420083cf114a2634346893f128e00bc2e882e706ca0d3436b80cd0ac100be4a5845f0b1e0c140bf80a102622634346845f076613a4017898d1296117c08383490bc20e642858231048100be344851f005e1c0c06382310ee200c421d80b50ec904c63bf803704620664180839906d2052c0a240e5931614e41728c29173236ec14288cf11ae35fc5c285470402077c0f38ba108d62ef42378bcf03762f8c2448bf7091e30346108207072632bc6618cd919da124405080c90926126c24e85811b1635e410f8d391a4e344467f8ceb19aa32fc655820f03f630746048bf317be2f340658bb6819b097401d8522816b00ec05a40cb975a05d45d740c99a320b4c68d40a1829e12e404dc03509bd00be0d68558801700bc00589d503b2072c08c898a805f076421b898a8017002c497898c8017002c4c782f7101e00bc00184f91322026c050898a8187082c0db40a183b210da04dc98f061209a42968575129a252c117845f05720b0c016803d04aa0c8c029839c805f00bc0ec84371315025e22f84510ae901865eb8bde805f002c4c78589061209a42968575129608bc22f82b9005a09540298399081a262a005c00b125e2632005c98f05ee203c17c82f300c2238c4c5840f001613e43c889910a5207641608119086e07c40f281bd005e263c17982f911c6262c0f881e5037a04640ec840f05ee203c22f83a10296137c01d8763113500be2ba84330ab60e840f9814b005d002e4c5800b03b210da017c02f09bd01864c6898b03b210dc4c782f7101e0be4179800b000613e43c88991058207c40f781e51312139c3c185850f0a0c744108819006e15d4219856f0e4e0ae44b080810d0a19fc345869110c2267c46580610ec501b63c8852880c3025c2164037929606f4118845f0601002e005892f1319002e01b800b063a263c17b880f003e15d40308433131a028434285211315016e0f781ca806f00dc497898c806f252c22f898f00160c7417b82f905e6007c01b83d51322016c4c5830504c9016e4c7801f001600dc4c5894b08be0c7417b811907aa203c4c68133014207642b5826b039607bc4c48a030b1a1e1201bc98f063a09a417b880f05f20bcc01b894b1316103c22f858f060a0c74205877311c205fc4c681d902b61a340ff84e10102016c02681b911ae0b9c2e8876306ca0d3401d86d7019209e440c8988806f262c4c6868d0796263c17b8947127e07646ea858f02fe252c22f831d04d233c417c82f31a0a2fac697811908160c142be81ef03ca262458981bd1406206418082310f0a1e4c3c780c30102147c026803707ae0e840a5813900d900de4c782f305f20bdc407858f08be0c142be81e50f2603340de8301046207646518d2f006e0bdc40782f905e620cc38788cf06360d441688131133900de6bf8dbb08be163c0f281bd060208c406387930ab60c1408c8c2917aa37541d483c30afe33c465b8d6d178a338c60a8579006e1e4c2c781bd08be0c140bf801b013627240a5896100da0b9c12e4037874607cc5cc8de7037a0b945c2854703be08045d081e7177a11ac5e7846f17c606ec5fb8489181a123c6108299040e0e4c6578cc319b233b467e8d110932126c24e85811b1635e410f8d391a4e346c16882d3133a12e41f68036818705fc4a5845f0b1e0c1407181d91852263434683cb17aa0b941d483c30afe328c5f58cb715d635b45e28ce3182a1a245cc80d30bc2032c061834902b62ebc5a6850b0a260f5c234820101ca2bfc6dd846b1776379c0d9846f179e119c0dd821282730b9c2e8855704f103360de88d90ea21f6416882d3133a12e401b40c7908e089201bc3fb0831002e00f800b019a00dc497898c806f262c4c7801f0016) (ReplayFast.packedGroup 6 0x4640f2801d081e006c20788e703ca046418e893f08be04c401d89610146148a00dc575085e10cc098801b018d0076671898f001614ac4c6802f08520c3408c82c1003a35fc00780df13120c7409b80cd131e10a41868b1315d6151c09582c10a5632dc18e8d2f129a117c6828305011e024c4808de68127046426f803b0786328c60a8c2917d626341e58bd5178a151c065846908d611bc0dd8b8503be06bc5dd8bcf17c62fdc6068c21040e0f1c2478441176e2f345ef8bf3181230740fd8211195e330c66c8ced092214e46a08d6d131a0f0c65183a90a46083c1198375195614442188cbf01f233540a28ceb07ce024a09bc57508660c1404784df00760254291413189be052c1d081bd07de04fc05ec36903310256119837505b9024e6dd8094811f052c0a884b90732057411882330f1100764c7800b085214ac4c6800f01be0c344c4802f1066007404988e7081e023c4c7800b0126239c4c6801d0bae20cc214800f061a0c7449f870f017a00ec074880b0501023e2ba843312c222ac38785d7011e216c26989f306020e841188107038a147c33f4093931a00744c7800b08520c3400789890512024c4c7800b08520c344c6801d0bae20cc007831d128e24fc4b080e9007602f2049c57512ca063c0c88961096e0a14049803b131a024c2b0861b070904ae0d0819b03b902f64a3898d0bae1c3c2b080e510b608a4218878b11160df200ec98d131e002c214830d131200bc29582890582046400780df003a239c20780bd081e239c08c831d127e117c0ad803b12c2028c0ba884f0ec902f62ba843312c2056c01d8092803b263406f811910660c344c480bd131a037c08c8833061a262418e8947127e117c1828961003a213c1e085cf025600ec3b2823306ea09740ae85190b3e12e413583e9028a075c27483e7040a0a143098610817b15d44b2818f032210cc4b084b7050a02f442783c1011e00ec09540bd931a007409b869106821a1c37080bd026105d618e80e882b7137c095814b06de0e82098c20503ad04ae26f813f029605441b383a0803b046418e801d09be00ec074c52304661e3c058401d803a15ea017c1d9005e10dc4c540e5931a26242b0834d08121a3c33781530806139c2a880d987d216a4056402f805e275406c8119131503660ec81ca805f2644017892d131900be06c898f001610a418689890a5600bc2ba8433023e25840ec898b063a26344b28991119e20cc387824d0126104c1e085d70076039447184c109ca039a072c2c10232051c0a8814b13221c3c4c688cf003a0e84072899106ea1a1c34281070a320e84203823281cb238444983bd01660ddc406868b0975037e1868989063a04ac2728572811f023c3b240938a46023e3c882330f1a1464342868f0d1a1a4434581530a02267a018c03b09b202aa017c98b03b2263c00582891322233c419824d078226342eb811901ca0b041e585cf17aa1c3c209894b08be25346828947127e0364214830d162626246be852b196e0c746a08aeb1a5e338c60a8b99011e103c049840f058226344a3893f119e20cc005852b08520c7408f802f0cde0dd429a8564805f04644a5845f131e10a418689890512047c01783a107320ef4116823103e613140aa801b029a00c425d40939bce22b46dd80df0cde0dd4049856481bf0f0c6148beb178a032c5a58b8503be06bc5dd8bcf17c62fdc6068c21040e11a4235846f03760ea41c98475091e2e845db8bcd17be2fcc6048c1d03f6083c6588cc319b233b4248853905ca36540668d6d194600bc65583a1073232fc1df83bd056233540718d1919d606842498cff07f2126c68882df093a349c2238d39089e087c10a8d7908a6362c22c8da119f6129468683a71a4636d469b8d9d052e35dc6c3408f931604644c6894b08be24fc4a38989003a05140a3826d079e00ec142852304661e3c3c683750a320f4c06f826b080a0fa40eb808f0539028e4c4877501450396136826f027d03664c8858f125a2632066c1e900760692018c51f06ad00be083814b0d12051c28c803b0466148a00ec16d02e2052c0a883a107320ef4118814f0f120574119400f9316263c0058429061a262414483b301b2252c22f800b005e163c4c7852b127e251c214830d13120ecc589830b060632dc1448d2f13160c1468281d902fe2fac6b68c15131a0f2c346800f131a1a3446b80e90ba20b9c137803b019a0d92007c2c102320394018800d001e006c01184df069a052c2ea801d07de04fa072c98b039607941828d6d182a00c421780c681b315d421981a70b1d02561728cff1a220252063c1f30ab606f41f78198806305d46718de7115a36ec063402f83b2262c0058289023200bc136826f131a163c074868d027e03e40ad402f805e262c0ec898f001614ac08c894b08be10a41868989076634145898cb7051235b46978ce3182a163c18280311316252c22f83050852263c186898907662c4c2958cb7051235b4697825f1b7624046f38130806300c4130858f1b76262c4a5845f060a076408c83b31a0a35b46718c1501ca379c4804031927e251c4a581d917d6338c60a81f3131a379c1e5868d116e36ec06c402f83b2263c005852b131604640e5894b08be10a418e8289005e093c1378285119e235c3ac899109be1e240a58151006100be4c7800b0512)) (q (ReplayFast.packedGroup 6 0x1b9c0e844278e1e233c3b0441d8a261072210c4d50ecd107638789390fb5105e2e58408870b263428986d50709103e69c821e880f101c4c843f3825a011c015419987e606620e2c7af125e18d40e24407867a174c21543438b9e105a0ebc073029901e64c68343081101ce03c80730c62075a060c70f09e902fe4c480bf136a0302120c241069d0836101820d05be032c5cb432b9a460a5e1958d37052d10164478daa85630ac41ab44039996279c66643ff89560872091c47d131d0486090812302750d0e50e834287ef2fac1e58bf318110e7e200839f13be0fda067c98715fe033a027c04f00990e8601a81710291018e1cc806307410f164c6868d003d0eee60783c517d62fca0c0c3bb133905060ec814082fb05f40c0899c87f70c9c6c543f788020e820c5c18b133d0fbe00182cd029d0fa6497840887ab02340a943c1931605944da8166830707d434340f983ee057a077c0f907822642056c3c319a902663b4809901de054a022c0ab008a02b20bdcbad175e05ec0c1814e8653165419443c793120f8c50583f680cf019c0a743b9876a25a2067c12b03f2033c58943a78a96181c27484ca835b05fc0a941a7925e06b20d2c1a70fa5008e1d381a500450e9e4c881a51b46129c15883a6876b06942c043b3834a1182120c57f09350876120857f04390e260d28388852f15fc14b43ad83d2119a10ac3a90429001e0f483a9019a001c660420f8752083a1c9c3a907250e761d48488840307a410041df83d2077a093c0cd03d2049a0d7c1e9035d07860f483a9019a07821cac0cd03d20ea422a438d83d20334224438b83d203341c54209819a07a41d4820919cd0e0e06681e9084d08360f480cd0419080e0f480cd040507e60f480cd03f104ae0f480cd02550c860f480cd06422fd21bfc1e708d50da60d284a8856b069415a4367834a11921b2c1a507290d5e0d2838c86a3090424f434f8482127210fc57f043d0d062bf8d3f07050cae1208d76864f09046bc431b827606fc11682b8804b04fc0128144862304a4096813a85ff053416787030fa10b96184826885bb0764092813e844b1c8411242d78fa628943ea42cf8f6a1edc0a640bd929624ac05e42c7858e0b3c4ce42d58a2a2632125c24b04a204ea15fc3b5131d0af6594859d164d0ac66d98db5062636546ce42a9931607ac14ec10502cd09ee31b898c84f31a3c28c868284eb1cfc460426b931e093c132c2f7048b09d412941e783d211a40f380cb172d079e10081e6848335b44258d6e83d32d2c0f48b4b01f22d320f4c99107822d320d2c539131503360d280cd130e136c0f4423f9026261a109c1ef0581084609283ff07c1081644b889502a507fe0b684bc83bb262428c834f0cfe13a411f40cf9652033c59341d7829a0b842f3823c83a726440a984150e1603d43b441c5929a15d20e1c9870b2e13540d98a05084106e628c851683670c9c4c341ad8e22144c3e841a7940e1f620a8c137140a05420d0c309063a08cc2b984c8833710041f041758a3e0af20adc9910b1e233c27c80c682a3263434684c6826f263434685d306c904c636986db04b9047e4c5804713161034082812d02bd045636e81190395035620480d5086903964c484e701c903a6019802a81cf26341a484fc81cb2624292827a81c30c2417140df89ce262c0f7898880af0e641d0822700ae053a06cc2330ad9031e11981530e161da205ec82b123502c64a584e281470aa43b4402f83d6150a005c1d90015008e6d184a7074e00766d9828280370944125858680031bfc000400b801610dc4c5400b80162754160898a8017002c497898c801f36746d7400b9316263c005842906160c0c017852b063a0a2400d811f0aea008c00788d904de235c00e408f82a2137a011c01b023e15d44c7800b0512093c214830d13120c2c181802f0a560c74136826f001e007404788e1127e251c4c68561003e1a3c345866f06ee008c0a987090fb61fdc4b08278811f00744c68285011e1454288850b006202ac11983a30aba1e24070876a811f24fc4c6801f0d1e1a2c1ba878309ce159c0a94089931a1a3c288801e806f2634368868b0229008e4c484e704f6036200ec94b08be0b0408c81e5003a103c098401b931a263c00d88d7058200bc46c800b08520c344c4830b06060c74295800f01be226c0f2801d0aea025421784330f12066411881bd060100760f2811908be0c14047814501ee06b40ae82330f1208c401b80bd0601006e4c7800b08520c344c4831d131a003c00d801d0046263c005801b08520c3400e800f063a24fc0444023812a263404485230d22008a049ccf91a1a348a044c98d0112135c01183750ac90226473852312c2028a011c03b0ac2007e4c68431142610d200ec98d0036263c0058429061a14ac00780df131200bc18e8289003e263400d800b0852003c18e8947127e007401d852304661e3c4b083d3142602c200ec98f001614ac214831d061a26244c6800f128e006c2b089610039007e2ba818f032210cc25b8305050a02543c1878909ce08c400f8301075a148c30b861b0046102200ec01d14260f4c21a823301ce148c294861f085a0df200ec98d0ac224fc4a3898901ca03a42048431010a02243c5862106fa039c216401b931e002c214852b131a003c06f830d06160c0c01782890582) (ReplayFast.packedGroup 6 0x12c2038c07100ed0d2e043834a8a0f0cc408e83e70335098e3a18262832b09ec0ca435590960d5225ec4bd131d0d0e41783428753141c1d443a78e820e9a0d1c7a70f4a153a002cb29164e0014071403384a200ca08dc1a3131900ce08d80328a3722046d5444d98121132221c69b02a50c5e4c888cf0e1e0c5a1c4c51b083d0b7e16f8442812733c4049421d863a0afa0a2cdaf06ae0e2410e4143828a26c40a145658076148a28bc24701c112f6150847b07b10ee605b87da8703263407584bd01aa145a0f0c98b1732032c0f0426584ca263a1bdc4931a220ee21a0c341019e084c57e423b9b0e0d5c6ce82b51b5e030e0c980c282631ffc09841b193220e044e2837a8263263411d813108690236505808c811f04640d8808e8ac7137c0a38939132100160028460828f137c0a380ef062d024e04982968abf00a4055455d861a10a22adc3931b410f661ec898e88eb0c1c4c543438c620d0a1c3cccb199a11d41c343c789ce0f1a275c1e304ad12fe0ec84be815b02b427542d1997e153203dc30d00f50b2668c8d1b05920b444ce44bf807212fa1dccd270482103c1fd83b88047349c67c840f1a1a0c9c1958022840f30841034559931e12142abc30d037e0afa1decda9077a36aa2aacbb709c115461f783fe8a9b33542754265848e0992070c0e1131d152e01d80390ec105f668c8d1b0a160b44164817c80f701ec15c43b7901a0eda2a3c30d057d151616f8be08643262458982bd0641150e16f8446835b346468d80c903590f6618682be8187030c149c38907b20a4a0d6c803035914e622382148a0724ac28145358e1e1272299cd9d19f2361c686832a83f730740fd42c385be2f845f94067858600f4033452195fa261c4c48b13057a0e321dbc233076d147e26a8762848b09144c743c999f6343467883c88687179c1a14471886a10c40f184708a331c3c4678518867f0cfc11d445993221c3c4678939062d0e561ca81e108b20a3465145198ba6216a229c45308b1094e18182528a2f08b40a940018e2e000203cc5d700f1068e49c81a289631c1c25843478a260d1a28ac80d0e1e1d8210ec2b507b20872285c0c9029e0b3668c82cd1a351426406823301650fbe68c8d1b01920fbc14d41758a1205d2281c70f0fa114060f181ce85d7264438682ea876f148c26a83b689fb24bc4c644f7837e09a2172c3b105c913d631a894b0ae90bfe40682fe84bb09740a944bd8c7e190417f44bb872a1162079c0f305b911c6077814481bf08cc06f44698f0a280c3c444678802262a231ccfb1a190ed627481a8875318cc0ba43878f32054a0eac1d503ca072a066ccf1019908760c98293018508362318292841308244c74023897a0e4c01183b508e107a625d8aeb041903362338aeb097611a410e83a9019a07a41c38d32877312f41dc445988ce1162003c4bb15d611a4003449188ce124214cc4670531049e5758126872b2bac25d8394871b2bac25d838c87172bac25d838a87072bac1c1420395d6080a095caeb02550b7e25d82de864312ec575832086ff12ec1bf41e78976079c5e88be8832712f40c94293897a0a4a275c46719d5139625d8bce89c312ec5e644cb88ce33b21a3c80d09ed097638d84c914061e1211dc34704760972187c30f04d1131e3468532883703cc20d4033806600aa104c30d0529078625d846715d6078422c840304111316425819a840b0ef40ae8204869f173c1a744c389762bac1c180cb05bd113622681fa897f0fc409f4403880632da25ecdf908be37ea1ddcbf90775035e06d80d689772f0c13d8bc48957263c17b8288889f0c344c4441387f63682175c99110f2104a10ac44f042907e64c782eb13ca10a2067caeb03f2033a254c4071985129e40685130f9d127e3a28747029912764c888cf082507e60fc812b057a2c5224dc5250fd5094e179825285a701d416941ad859a1ff40d6449983f6302460e42d385a6013221dc3d10875040e289849881e3040c07841fb88d207ea10ac4690429081e234820688e711a423941bb88d206ea0f0c46903c10e562348394841311a41044499925e1f420d6c1ad029d105e4c68513082d010e0f581c68057010c0154489820a0e9201ec2c3007a0ae206fc23501be132223ec92f0f5e246a030cc0d07760f2c030418383960acc0c143bd877a0efc0a7447599961e8c66644719afa361a0d2c7ef034911b6083823c88d718fc320814c88d330ac0f18c28835f06bc5cc8ba088cf338c1d88ce088132634496840888cb12d42af44618b4616a40a9416f82e605bc4ce4455931a24bc31a801e889306ac206822f13da0e6a20bc98d125e1b5431f8416888318a4316840885670acc0e5443b81aa054a216c1f503d61a121e4cd231a4a0f24682845a87630a944c741a58e1a069203bc07707460ec21a8c47108da2ffc6008bf713b22faa1a7c991125a0c5a1a0cb1315d604aa193c341064d083e1a0834e83f707ec107420184022eea0d7c1af17790c9e193835087270c9c6c6421987260ea410c8cb4883b0e4c6584407872632ba10fcd3b043d078e4c686dd03c6261a1a5c083080d08b6261898c844b203420e42178e7a08920a8c15113190456363811480fb0c242b9407380fa01ca0c0cda91b560d2c0c04065866a0a7c116821680bf017c032839a88570eb422041d183ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1584218402f821a03d408980db08860dda011c92d003603044b2870f0bae20cc42d84f90af2028c07a802301b6054c28883b880471c3c49685d71066216c00d802305aa261c017803102120f344c7403183b200c2017c92d12c21c3c2eb883310b603d400d80230a22054c448810d133e1c3c49685d71066216c07a82e702a5008e08687db0cc604440848236803700bc3da87b7074620cc468873f118224b42eb801b0e1e216c0858965121a25840118113067e148c05184d310121f1411c82ce804724b42eb890d0046144421840238f6a1edc419873f07462344486892d00361c3c11485d710b6008c2eb87c50861008e06c83ab01a6119200dc3b10f5e00bc4b3873f0f6a1edc1d1883311a22304486898f090a016c1c28aff019e0eb40d781e7121e379c277896512c230546dd8d051a5e175c49684ab07b2145c17b801b107a1edc1d887b5074612ac3a1859e803726245898cb70436262c5cc854717ca0d4405b801b17aa022401b8bdf00c20cbc1fb820703f6086420e8cc3091604bc00d825115fe23442eb868d0a9e0e1c01185a70b5a131c057870d01da00a442d824b066e0ebc05340239652130c011412f8b320dac1378560816f076421b40a78202092202dc90d070a261a017c57b0762029c46e805b105624b42eb870f10b6263c017823f0f6a0bdc12e87cf0502134c26b846b067a02dc2cc40a7820e262418a8154805f016c415898f0762175c49680a711ba1c3c42d8875049a078c36286d70da212c412284290e86098412f831d04520cf414487b50f6e2024148898b025e00bc25981cb03ea0772144c28109a6186c1a182ce849b016c05388dd105624b42eb870f10b60974126415582aa263a12ec70f11ba14443e2833d09ae0a02126c5d7096610220aac107089e107a053c3b1131e093c144405b814e09ac4c3805b13120e1413589870f6a1edc235863f02aa0d72053c6350e1e23742eb898b014e134c3a082810a461f141ba8598820f261c27986d50a26283c29740a78e1e23743db85d7125a0b3c25a858b10b60cc41d7846d073d016e053857b131e0ec418683d904d21d0c060898713160764097805a814f15ec4c783b10bae24b431e86c5106609740838989096215dc0e0823f0e86237438782290146216c3c580a6820f20cc3db87b509ba18f42eb892d11ba1c3c1d3824d10b6119419883af020e0e7c4c5425d84ba261a20fc98701821d0c134425d8c7a0e12111c4c70446107c0a941698982138c04a825c82cf262c0b389b702d1167e47188c08b3b2634497851308690526130825f029212da2c4c8e111ce153a0a4c1010291106e127858886771e4411a414982760cec20d40f782da03dc0a445838f22160a076c9910bae234407640af930e076405740778e9201da2c8c107020a19fa14ec98b08020a7229fc5910ed1050e07b816d0285066e08e819a88e3263c0df847088f3078c36381c8840308045d681af03be2e144e98bae85fb203c17e420988f2082228cc9390a3107e61d881f88913103424442e984b614fa10bc7b5042d006611f82e8802f006400b817a8553262c08c82a8805f161c01744ed932220ac49684ec82a3263449681508a1b14344c64211866211fc12c82108b2327fc3b2450d8a1a0f420f6c1ed0b0e071a0b0c9cd02c10c3e187898e87d3349414b40d787d22632053c0a701ae054a079c3e701e506d62c887a50369068e4c68435034610ea212c1e303b210922a3c3ad13162e645d0854680c32f7c5fc806080f3263436a8078807b0c24117803c8a6b14d44c8459b81de078c01d8625027d012e1e081651312012c40c87868aef263c1d882f703f106de40681b6828f05c401a814688431e4421042fb994615da11fc2fb047d16664c6892d0861164e0f68587039907e64c7830d03f108461f382108b23153c3d381b48a5f261c40684d9084501061848041008e06fc03341e583ca14ba2c6c54f0d0d030640680c08913117411784888b17264446e85cd107609322c4c12f08fe0f822c2c365001f3654141800e8a8f032c2aa4405880a36a228dc51b1b51129e1d880e080fb1e4403e42179086085a239c4070a8d008e67884730045004e0ec832d04f6060a008c0130021005651a84a68023004400a80a08b03336424845218a4215fe10a83cb131915f60df800a871b26341c683cb042915ee23f898e8af31c3c3b04577996e0f0c2294573805a0ae2104c98f096e08222b8c2f3037915be40684d1050115b639f83b688e72fac2394103901a040a2b5c98704ae135412e45698d26007a04dc50b02fa026a054c0a901321f62264c2330992139c11a4567883a330a10fcd25043d0bbe59482ef164d06de28787f30fb5064e0c981b68a3b0fdc0fd4461965211845934023995a008a20fc5110a3a107a03bc83500ed157609583f88a8f330c29cccd909c1008e6618cd90922124c01144cb898e10c2011ccbf09c21534688802288e726345ea83cb0a710ed6651838f871e0f0c2a64295931e0c2414a439d8e8215041da426b931e11fc135421988e608620ddc1bb0431082e0dd839c8327064c105449189961242272c4cb19fd13862658cfc8403080427241af835e139220acbb909c1043e2d685a30b5216ac087841488e3151c4c7401f803e11c228bc517131d12c62ae898e84a7094c4c740778f5a) (ReplayFast.packedGroup 6 0x54a061cdb306ae361c15a800f01850cee1198528863f361c2c24127824e155218dc4ff03a5045e08b81010781036e65180da8317160c29e410f9652043c59340c5880a03140c581808633115c1ee431587ca106a17ecca3196e0f0c23942ed91fe06e20d5c1010355036e65580da8497341425780591a21021e68284971a2233c404340598472016412540bb931201fc18680ba85bb004406482cd0a1606b425c81430f22137c46c8564855b36ac28d82ad0f22160c234881910ba21842c642d5861a10a2168ccb7078612ea01fc03f02c50a1e65b8567050d0b1e4c88d7f196e36ec0868567050e0a641bd40ad995a32fc05640f783b200e407b4297878612ea144c2c704dd0a1e1e1853880d701ac14b413b8ae6095208ecb850275029608e80a484e3252c0b4425b85be0aea126cba10511021e655808683ef151416f415588ba07da045c105081a0552043c23700bd014e04180870116014a124c0dd17ae0182110c305029d071e25b8506832f07d437381c682d71404286413b871a0bea096c80d0a0503166d488931b5502961f5813a80d734141e440698b020164124405f8a72093402cc403197d00ae4c68513125e13542688380804f134417f400985420a8c14f8049063208bc206896703de0c442428009020a040412a81bf050e0914034802a8013259c0f7829f05460c440528991054a24ac096827b012e1034024816b02da103414f82a312ce0c4402481ef02d60a840528991125620cc15284850aea071c0e5898d0012096c0cf853510be06aa004c05900121034117804906320a1c122802700d601bc27a805f029e2534062412d853e0a8c18881ef038e1212052c96705420a94096898d125e029427a8448825b0a7c1518967062207bc1528485038e09ec4c6892f012d0296206822f0546012418c8101014a095414340a582020a840df8255020a07bc1f9812d090a0914034c27100d2121412281c703960294037819505fa08840cb42cb83de071a0aac15513150aee15d898c84db03bc136813c858b150c5cc855c85770f2c24c429193122c4c15e83828513032c2aa42818196150a137c4b9058a0b2c0b7425f8216150a03cc98d0a2624e403c412b825610545cc855c84bb00a42a240158e1e24e400a834682270dfc08941fd83ce07a41a880dd03f9049e0fc8126849b336c270424b99b61392124ccdb092108e666c84e4821b10740864237883a3312114c407021906be0d78be283d306bc5f241e7835e079a0a4c1e9088d033e06783ac825704ac2154035823200d2090c11d029103c609080f081531d0c05441758f6e05d2100c485131d05f64b3898b131e12140be83410a8d05f660a8b99040205f45f281bb040e2f54030411386a2044a0fec2070375044e08981ba80e31d2c03841f982560eb2038c4e900e107de082844881bb2fac1e580dc83e71a3c04f417d83ce2f941a840f787e203da0bccd7d109a35fa0bbc17d02ee05e416441c9829609220b0c08d02d104fe40684d1084903e64c6851301ad03ce3e287c7075503061c5857e815732dc65f80ac815313bc1eb8284801307f418f800880af262c206810501f207dc024816080a72644496882b09da054c513834a8053032c4c5402589fe02a200fc24f0e1e0f3c1ef88af114a22d4240898d127208a40f180290452078c4c68939049e0f3c1ef88a5116a12043c8878b015608a40f1898d1272093c38783cf07be0f5c1ed826104be22bc45288b50902259c0e482b3039609ec0f981f5004603044c6878b0f2212040f182b3098e072c0fa81c904f6229445a808702ba144400f843101de166c0128281101e03cc22f894b11fe015c029800a81e715d404a81f91311030611980b10a32225c27d8249131623fc080857c8157261c06085150a261b1c26d813f01de072413d84ca8053148c3b4853f101e261c2cd803b062e259c4c383df049e07240558029096e008c079405380a606fa114c98d049e1c3c1e783df114a22d42408967004608a44c6896712ca25841ef8481067e08dc4c68939065a09ec1e98137046508de4c386350b3908a629187690a7e203c4c381d90076158419682dd04f603bc20441fb88be114448d40f99316012420680f88223044424f41dd8f5e069a0bac64b02e9059e4a8849a8277093c23b83e081e3161c078813a82bf064c24140d1882e0d72062c075058e031415d80d1089626720aac16102bd050608e84c507ce20cc4c8412f89fa1f52089c061040d02de4c58119016d04461a78990821b122c24684031985042e06783f8821308cc28f80c681f3262c08280f8806f10843c884d5006d03ee5d0855481eb11fc0e040ed85f215c206ecbf71819036e65b83c305a103664c8892b0a69034e4c88829067a054c385849c816f03ec0b68166815f139c19d40a7931601244c58101081a057a04fc50f013d0026208800881470f9423383e0813f16543f98388813b0c24176405b89a2109a01ac14f097200d40a04037944e1d8a018c09f07c602740a9402f88ba0c6a011c6350e7e24b406089870046203c40588090062008c49689650e1e20cc114870f0bae216c08680f5005e00dc2eb8511086100de0a9889105ce0dda018c5230a5200c4496898712ca1c3c2eb883310b6044c01b803b0bae03740ec8561081100de4cf888b098d00c601d85d703b2)) (q (ReplayFast.packedGroup 6 0x8d40488030801702bc156816919e224bc03684f50762002c00c82dd002235fc5ea800d91c6062c6828387196e0f2c5f581f903ce328c105848f0532124c697824100da2e1409581e901ba081c17e8549081e0dac042846117be147406d8cf904e20cac6c38377003a0cf40c9820d06ae0d946dd8daf114a12b41db83ff15fe078422d400592ce026c1008119065a0014028805d07b60154006809b12ce08046978005001e071468283c307962fac1098b1303f2079c60a8ca3041632dc2478b85025607a406e82070952160408c874303b20b74249804b0a3a036c655824b081e0c9c049803a801b00341aa404b84262c4c5c2812b009501460078b85000a36544b3809b0402263c16081f50232084c58989891a5e29044b089650e8618d40ec8c15125e0714028809b0e86001400781c51a0a0f0c1e58beb12ce08041098b1303f2079c60a8ca3041632dc2478b85025607a406e82070952160469781d902320b742498cf105fa1524207832700760cac6868cf901b6012c28e40519322233c00f870f028e36ec00582a5123633c41a38aff17aa35f468283c307962fac0fc81e71946082c65b848f025607a406e82070952160417e8351048226445ef851d036a10141de810f0192080c055400b9322290422c85cf119e0364497858f131e080431a800b11fe0b3c0dc809509d2056c2918019099a0b6c3c3404b97aa2f7a01dcd95050612844c782010ab60dfc6d98dbb067a007c0af8d7f063e0832008c8cf0556141427d8518801f0f2c5f58967013608041098b1303f2079c60a80051946082c65b83c3091e365469780cb001e0f6c6dd8b9901f607a406e8207095216040e28023132235fc14181b50a3a2f545ef400f800a235c4b3809b0402263c16081f5148225844b287430c6a24bc008800519e2026c1e58beb12ce08041098b1303f2079c60a8ca3041632dc1e1848f0532008c4c882831afe0714682806d125e3654697863517aa0f540d7849301ba090410384a105fa1524207841306fe36cc6dd833d02be08341b2800f1b0e0cac6868cf901b614745ef8b990499004648d800b05b2004401d85230f160a9c19f808905ce0cea022c01b081e1524166829b01c617443468133070500361ac835b04ce0674131800d0329006e6ca8360802324bc0ec856105ae01b449788d70c6a02241e284550466054c291837d01fe188c298400592ce026c100811904262c4c0fc8d2f14820f2c5f581d90196305401c817d04d62f540d780dd040e00145c2812b17be2fcc0e28d05008a006c4c8801101ee142c5cc8cf10aba0b1a022c09b038a34144b38c150402084c58981f917aa06bc06e8207196e00145c2812b17be14742b3817d073e0f041358dbb1b2a34bc0ec811919e20a1c1a8804512ce076401c892f0402046419682c11482074401c81d9023212fc04784df06de0722022c9911afe004407b82830482142c1c4401b925e09b40e8400592ce0804109898f05ee094401c8119065a26240ec892f0ac200140cf81570abe105c03882fe800b259c0ec898f05ee00e42b0892f0402084c135825102320cb44c48a4112c2259431a8005054a06fc0fd81590202014400d84550c6a24bc1e2844101121d0c2eb83850812011430e80a904360e64031854f046212e41b1804a8037264407b83f1060a0e840a7804500e205d417f4005813618d44978967131e08040ec82f7007215841e281c51a0a05f460a8213162607e45ea81af01ba081c1cf826b1b7609446ca82c103ea262469787430016006c3db87b5132235fc06880f705062bfc1f78005075a0b121b0c9911afe0a0c1c6418b903a062a18bc567078106d665b8ca30952036c18b40ab87962fac5ef851d050e15242078413094a0d0401481930a86083410a8357195a02ac2998db48357361c6d9800f067a0d94106815e81e7026c49788d709ea01cc167873f09a603cc4b289610a4606d422a413382662bfa079c8d701e5025e15281bf012e06aa1afc26509090b166788bd505320b12053c1ef014d0c5e655808704960e4a164c37108a90ad66c38377003a0d5c15a42c597be124c28e8241050e0e2204dc967013604644c7843d079d09b61b0835f0279074613683168137074423d898e8133346468d809b10061f040bf814311b202620e8c73f12ce076408c83c9121e18d44c782a103a2002a138c3cb17d6121c22982c5042902be0578161099101f603e8270831b0b240c6832e87af36ec1ab43d59a360a6c3e183c4879f11ec19643cd8dca1bb44cf406d8e7e01b21e4c9670a6e262211cc3c304710f061e18580877302041ea43af819603ea1d6c0cb024d0e2e10383ac86ff12941c543699b0e0dec1b4801d06820dfa1d6c2fd071312842a48341081e104c1c442b5841a0ad21d5c20d03250ad60c982b5074f0dac14143a39b0e0da21cfccb70786123a1c9c241081e0e36250841307170d041c4cdb306ff064c1ab820c86f70e4c25143778726368a1b5c3fb09450da61fd8da286cf344c69443519a22125a1a7cd111a51079e0f3846e8697079c1a843419bce0da219ecde706cd08366f3820c866308fc2428428855b1304156402b93fe00aa18cc3fd0631045e08b898a81ef046407b42d585aa263a045c08b1315008e4688022862b0cc42008314858f379c163844d17aa150a19dc73f0676) (ReplayFast.packedGroup 6 0x203423c82e50a2602ba069cc1513160464165802b1afe34bc0688bd5018f2bf4067898b17320ebc0f480dd040e032c02985450a3a328c1a5820b045232ac11b8069010e09044c48b1307962fac03a8215071e092c20782b50143261c15e83cb17d6328c57e806b020e2e140f040378402261c406898b130e18d449688cf0e7e00dc08c8479026e0284063408181022622068c9911066009c4c34029994632ac65b84a901b6092c2078d7d07860f2c57e80cf17d6079c10582290b02021c1208987057a26442098029002e0d040c9820d06ae36d46ce8d8700d6041c08e4099824e151460a82bb01960262064c98f0612096413483b1068d016e02d82ce804f264449683470a26203422c87b70b9e127c0138426805700ac4b340bf914a15b205cc1a30a7d00ae0158119131500ae4c5802b0246010a015c123005607340f7898a805700ac08c898a8057263409188f9122224044c4890f130e02fc0818513101a1c2401581b30172054c0e781f501cd00ae4c3880d0a26283c23c802b084502fe0dc81f502d501f6467807d021102e60f18513101a243c497813f070102c60f180af8056095a046c6351296023405840ab8c6a05444c8408381061cfc31a894b11c60582054c1970981028623c850c8137144c047409997aa0b7a007c119001d02264c8870f1066233c088880d132224e438788cf09f202240db831a81270a0c6be4091901a1c3c46784f906da14fa047c90f025902264068835106e053402dc49f00b502164c38989057a2c4c57e8bdf075a262a033cd0d06ce087c0334001829a0c94000407580a60a02028ccad015a0142008c2831afe00444c8404f931201d402780be8103165c1e3407d90260b52036c4d90a4d011e08c8247008e03a2033c4131b660fa411d4063931e0024187405d835e0d2a029cafd0522261a028c2390079012e00c845a808b341467c8d0d06560fa406482cd08b605ec00c403f815a33e201ecd0504960d441c9403b86160c6201ccd8706ee005c1a081930562083201ac06501e100c639f815a804b26446bf82830355006e6c48376803332dc14b401786d612941898d9480270dec0a24011892a0cac12083688017253423e400592ce00140f582010581001604d89670c6a00140058011132224b427a8201131e0ec4109851701c20b04184833113121d0c0fa8053119e130415580d28023026c005894b000a259c08c8201131e0b0419681d504ca07c449781c501e613d41d884a70a560be4179840d01da004401e844b072e07940b783ed083209f40b2401185e60be40f881f506120ba431a81d90232103411780ed00260204016842d0b220cdc34983a501fa112c050801103c9004e11781f10232013415c826f089607941f68143051e00d2008c16f07da0a3a005c00501360714117892f081a18d44b381d9023208045208213131e2624174830906be0b0419681f50016259c04d820114820714002898f058207c408c81d5065a0ba4497840d0c6a004422581fb07620b9429582f905e603b40b781e507da09fc20c4011931e0c241178449020206fc09d82e28017264429a80230e1e233c0a3800b1322233c497858f131e290431a845f03f606e41d883310e7e13e40e9400b80160efc03381bf00aa025a005c967023208044c7832d058229040ec8301073601540a581bf0ac60cc439f854a800b026c31a8967000a002c471873f125e13d44c7820107620b0410982e303ea01f44c4400b81360714682800b170a077c002896703b2046460a82010426263c6978cf1162604ac12281e903fa0bdc39f80dd040e0e7c17e829906a2004404d81c51a0a259c0028cf1182a002c5c281df0402084c589812b03fa07a406e8207073e0a644c7824505ee0bf41a8811903aa094c16081f105f2060439f823f03ea26246978a41125e365431a81d901961c3c27c88cf028e06b42a48b99081e157419385450a3a036c67c8d0d0656156c1bf8dbb0a0e056c1768024802326446bf850705ba09046dd8549081e006a007c171001d002e4c7800a801f07bc01f400d88fe141a005c967000a032c04d8c150402084c6978b1319e2071412282f7004601b44c8850707962fac0fc81e71946082c65b83c3091e0a644c882831afe34146ca86351b762e6407d800b078632dc6518beb0796079c105848f053205fc00b829b01f6124c0f4824101ba0e2a005c1e901ba081c17e81b506a2147412080450a8900163a1809b0c6a259c0ec811901963054100896512c22904109898f13122c4c160832d03ea07c4002894b11c602c4260800b00aa003c0068967001608044c782131312046419682c103ea001402a863501621304471874304a206fc0d082be801b0ab40b481a119e224bc27a83b108520cc417c815b013200446bf8bd50019003e31a88e312961d0c0078635098202c4471898f0e8609440df81a1057d003e03681688017026c31a89670402084c4c4898f058207d400280b10982238c4a58b13023229044b089650e8607640658c150016259c04d8201131e0b040fa8635000a02c4109898911c6252c520896112ca1d0c0ec81190072093c17b800f0136263c17b803911c6259c1008213131225844b281d9125e158427a82c907620872007c92f0ac213d41d882bf063a0dc41a6801301de02e425f813d059e0fd427482eb050a))) (q (q (ReplayFast.packedGroup 6 0x8c1e18cb7182a328c57e80cf00162f5402e820b091e26340c481af01ba081c254858107962fac4eb827b130e262404281070a3a2e1465580db010e03441258215081e0bec193806b0ab6129401289911afe0a0c06140258a2620344b0815100490036008890f11f2002c0c78191131a09ec4c3896112ca263c25b8029001a262a014c9910156203428980258a1202cc0988224804324b4026400f8022243c4c689870a262034005843d087e10cc13d898b001e02c4183400f931224bc406898b060e003c02781e30b3a0f4c349803101fa0882008c201002207144c640119316002c0128187030a263c017898d0046261c4068961004224bc005802504f6144c4ea898b022a10d401480d51b7634bc06583c3196e30546518afd019e2e641d781e90696082c2478bd500c2081c254858117be34140838257170a1354085829b04b632ac06d824b00b200446868cf119f100a60598965067d0086005827b131a261c4c78025030e06144ea898b125e144c40684b70042070408a80d5045a02fa010c00b004a06140c3898f096e262c024800b04f6263401089871312085c406870f0166233c2b780288093264428340298a260dd40ba853b069900866ca898b0196046401183c3196e30546518afd019e2e641d781e90696082c247800b004a2f540308207095216045ef8187030a27544c6892f130e20344c780490e7e262c082845d048612dc0e3829d080200840a08991006214d40b684f902ba081401440499b76012439f8987001609ec4c6898b004a27544978513101a13e4059878b022a10ea024c9911afe0a0c0178107170a34bc085825b036900be4c480bb061a01fc0174039881e0c9c01c4029829e089c1cd4025804a26340148965001609ec4978d2f09ea008c471873f130e25846dd83c3196e30546518afd019e262c5cc83af03d20d2c105848f0492081c254858107962fac6828513101a012402b81ef022a2f5406a843507a62f7c1ba86910d1615b42b5851d00da232c58a8cab01b62e14177832f049601640f084630021015e4c3800b04f62634012892f005213d40248d7f132234bc6dd8c1517aa031a014cd95130e002c13d898d004a36ec01183c3196e30546518afd019e262c5cc83af03d20d2c105848f0492081c2548581125e144c4068d2f005207bc08a8bd501aa035c1e98bdf006215b428e828302f206d2014c98b004a34bc0658d95131a36ec01183c3196e30546518afd019e2e641d781e90696082c2478249040e12a42c089891626014c08385450082147417d8cab01b6021c014806b04960a0c0544025804a262c011898d130e002c13d892f0a2613d445288b700ae252c041839d0ada0b3c2f3827880af26240f7811501aa0f4c2b640259316365401183c3196e30546518afd019e2e641d781e90696082c2478249040e12a42c0898d07962fac49789870a26002c13d80cb004a26340058057130d00964c88d7f05062f545ef851d1956036c043824b041e1284697840f0826009403582fb042a01d42a181ef021604545c280d50a1a235c2b64057925e144c406827b12c21cfc27c80b310661e2c1ba843b069a1b4c2e782a700b6246a01cc039012602a2008c40f00222642026c1510a1a01f2020c98b01962e644c38989057a2c4c5c28c1515fa2f5406040238046259a013c0590079008e4c6800b04f6261c4c58023031224bc01387af0aea117c4a480d300ae1034082822b13120e6414583350111009e011800b131a261c4ea80b7030a262c069808b08ba08bc4c780410912212c19a80268047263c00580230a5a275c14a4023931e008a024ca41125e144c38788cf00b6173c1a1885b116621ec048868f0b31008e242800b131a032406c8d2f038a30546dd802d0092002c4c681c5130e12140168989148224bc13d870f119e008c6ca80bd1296023402d85cf0bce0d0c42d827911660242011c965090a26344c38961125e262c289880d001609ec38788cf004607bc39f811509f202e2011cc1513162bf40678b99075e07a41248207019226340e280cb00462e1408585450a3a328c65582370696082c1148069010e03641418d2f17d636ec4c48b130a420ed412580a917aa0282024cd7f17aa031a016c22f0612262c08c81ef014e012400480630a5607540e5816304aa01bc0b9802d00f6013422b828881b3261c4c689911066009a02dc80d0f6e016a064c0d90192263a06cc211131d03264c68991130e11fc06440d393aa047c2c340d195fa261c4c48b13057a052203acb9900ea262a057c0cb04bd002e0058966812b33e404a400b8016263204acd0d081e0cac04a40a9881e0256193855b06fe080201bc98f061213da005c00b148100ae39f88a5076d002e01b802b0c6a002a01bc201006e262c0f581cc806f34bc01b80af1316263c08c82cb01a636ec6518c1515fa033c5cc83af130e262415e80531626097428e8cab03d203741038cb70952036c125840f1afe0f0c1a5820b04521604043824101961cfc015863507962fac4b08d0501a207340cb8bd50142361c1bb801d01b202344a580a911c6025406f846910421c84156836b067a064c10683651b5e12b4066800d10d22e140908261047a055c1ae40d99b2a0a0c250802481a730546bf802b01a22f5406340af9316263c4c38119059626240698dbb04b2) (ReplayFast.packedGroup 6 0x762a283ba8017002c4c6400f872a0062000c2e1000100362ab898e801300244c7898d1316001c001800d125e001c4878987003a26244c7847b103a18d403b81a502a20ca40078222801b26444b382a108a20ccc23d811903aa0afc1858303056e0c040de81db088a0032007c0e5010207d400a4009931e00744c4898d12ce0f2c012899117aa35fc6828dbb19e234bc0838d9505062bf4067801d1626261c4c482bd001e07a45cc838304ba0eec60a82070696008c010849900120a1c1a882410942001c23d898b196e2e1402080cb023202b41578cf917d6012c0334025931a001c04d89868043003c5cc838304ba00844c5402384320e7a010c0cb05bd007e1b1879f0a9d00460088986803b001c25e8002802f18d43468138802b144c2a0835304ee045408d401397aa2bf45f583cb05a1001e4c681c5000d004626784f0801f0eb44c54007800e259a006c2f50331001e003898c801332dc18b40079316000c100800f1322263c0328009000e0b2c1ec82a30621001e004892f130e144c4c58003001e2644100898f062a36ec69782831afe305457e80cf17320ebc0f4834b1b2a26245898053057a09741dd82070376001c0838988800f2e1402080cb0232004c0868cad008611e411b806917d60f2c31a8bd501aa0f4400383870a9a009a004c98b0006003c4c88201131e0c546dd8d2f050635fc60a8afd019e2e641d781e91b2a00541ec8bd5054600245ef8061022633c465b8207073e0a640068003131608040078991131e00541ec81ef00ca0a8c18881cb04f6261c08a80f9062a290400886290c3204d408b84ef04e900365c280cb0066042c16f803505762fac1e58567001a085402840159316000c00789910402263c18a8dbb1a5e0a0c6bf8c1515fa033c5cc83af03d20d2c6ca898713122c4c02982bd04ba0eec10381bb002a041c4c44015970a01040658bd500260434656823700d200544c58003001e2644100898f062a36ec69782831afe30545cc8d9515fa0a340aa8beb19e20f2c02f80070a9a00f200accb700a1004e04c898a8023263c0198558801f33c44c385131a5e263c4968201182a2bf4067898b17320ebc0f4834b1a0a365400183cb0c6a003c5c280cb0232042c2a283bb040e06ec00882cb13122c4c0208321057a12640868cad053208dc02f8351002635f4141831507e236ec021847917d62f540a8800b07a6001c1f783870a9a152404a401399e2305457e80cf13162e641d781e9001e2e1408580cb0a8a0eec103834b03760f2c4c382010232263c00882cb0642126408682991a0a0104656823700be0d446978d950482004c4c78987061200741d88346802732dc056824b19f2103c6868413002e00546dd801f130e262c08c82cb13120af45898bd50025005602880b50029007610082bf0005004660a8afd019e262c5cc83af03d20d2c0078b850216032c2a283bb040e06ec08c8635079633c44c385131a5e263c49682011a0a3654001801d1afa0c541f88dbb17aa054400582df07de12640868299092600844c7800313160c24023801100aa025c15f4021996e0a1c2a480390656343467c80ad008208541ec80330a860a8c01a8bea803b305457e80cf13162e641d781e90696003c5c2810b019615141dd82070376046431a83cb19e234bc4c789651482258449682011b2a000c4c3801d03de0f64186802d0066072c08a8bd507620a7c0ea8cb7073e11c42c981db0b3a07ec14c805517d61474345840b0a86159c062821500a236ec00f83eb0335007660a8afd019e262c5cc83af03d20d2c0078b850216032c2a283bb040e06ec31a83cb19e234bc4c782011a0a36544c389891626010419082bd093204346568299046e017c1a88241003a262c4c78635125a08040018309008e004402a8097057d007665b80ad049633e42078d0d0826005c5ea8151002a36ec00f8012802b32b4056824b00a200e46d48dab06560efc1f7401393160464697898f00062bf40ea824505e20bd4009898b0802341467c8d0d182a2e646ca81811b660cf40af820d06ca36bc6ce8d87065601140bb82a917d5004e0f8803a8023000c4c5898f008e091c01b400f80f2261a005c16d0ad203f2001c967130e002c4c680110006003c13d894d0d1a275c4c581190a26167449781e30692060a007c003004626340058011130e004c007856d11b2234c289880d0e7e09ec217843d0f5e07741bc812f01de1fb44c5834d01f216240f1818b060e2622009c987001609ec4c6801100061a3c04f89890b3a078c009400f8006261c00a898c801b262c5cc80ae8007263c0068011121e23e4480800b087a10fc219842f131a06244eb827b130e003c16a801d0a262644409830d01d60b5c0d382d303620e4419184390572000c40183b8803b1cfc01081e308e9004e183898a801f003c69789651b76004448788f91a0a008c1e18cb7182a328c57e80cf00162f5402e820b091e26340c481af01ba081c254858107962fac4eb827b130e26245898085057a14744c58b991956036c04380cb049602842078327004a041c4c88d7f170a361c0668377003a12b40098282801f00440068217001626344c3890f120206240c7819104f622dc1048989011a0ea41ce814d0bce09e4015400d931e0034186800e801b003469789651b763654008890f11f2)) (q (ReplayFast.packedGroup 5 0x2400389610c6a1ebc4c781c508f6254439288e30232000c4c3881d03e614940b387ef0fda1fc425e800b103a139c07287810f3e0f32005c553098e02342168272801312f44c440019316002c0008003131e091c0038073130e24bc10080631312003427a87b507620b3c1a98011001100364c783090006091c15082688003001c00580730006261c4978201001e001c4b08965130e002c4718073000612f44878989075201c419281d700021c840068468801f13d41d882cf07b201c44c4400d8c6a005c49786d50a26143422a801f0875002e4c780070006005449784f50402002c12382e480170054003800d0402000c49784f507620f644c4808d130e0af40208b131316032c57e8b99005e033c0f48b85021600741a58c15040e08641e58beb0586126408681191a0a34bc6788cb7050e00d40108d0d069e103c193800f0032009c6bf831306f600940c9820d0056006c00183f10c6a24bc06589870a26004c005845b0aa100664c88d7d062600c2007c0cb170a305457e8bd5001d00564c7801508f6000c12382a1061209a200acd0519e2262c0658afd173200bc06781e9170a042c00e834b182a081c10c83cb001a2fac1618499021a0a1c0108d2f131e000c25e8041006a34341a7840f064e32dc4c38989057a2c4c23d81190a26001c046801507e200cc6bf8bd50032003c22d83a3074e008c1ff83ef0536203426a84eb03fd008e014802d004636bc1414033811e261a00ac987011e2642006c98f000e000c0068247061200e449784f504020ec4134400d9316032c57e8b99005e033c0f48b85021600741a58c15040e08641e5898f17aa07dc24c810d000e07ac08c8d051a5e261c2898cf100060a1c4718021001a262c4c781eb023211ec139400d925e18d427a820112ca25841d887b7001a00cc02080351a1a0d3c2078327002a045415981d5057e10d40ed831d06161a2c3368371031a22cc192832b06e635fc0134015800e24bc27a87b50c6a261c4c88d7d062600540a8836b004a064c106802b006e0e8a01cc98b03d6046423d8272806f0cac68d829b0f7e070a006c98f131202ec01b8185001900de4c7898901760b2c094800c801f34141f4845b0796003a019c119131e0f64019829f03d9004611f8010806b32dc01f402787460e9c0128193004e0832018c36b0746009401583aa804f00ac1414009931e091c04e4007931e00244c5800700060d1420080a48013263c003847b00620022011c023004e064a018c0070006263c1238294805f033c1d7898a805b36d41eb402b9b660f5a014cd870959009e6dd8292804b36ec1a040239b760eca010c29906a1) (q (ReplayFast.packedGroup 2 0xc4c7824f01ea13d2005c987131226344c58003000200244c7824f116e22d40038201125e05d427a87b50a0e261c4c6800713220d0c0a6835309d206a2004c0091322000c000898f08ee093c0928339014500264c6809b130d00064c6896700020714004898f090a000c12382948013262c00081c50006) (ReplayFast.packedGroup 0 0x4c68001000a262a000c00b001226344978001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80808000420a000008040000000000000000080009000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80808000420a000008040000000000000000080009000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80808000420a000008040000000000000000080009000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 84, 87, 103, 174, 183, 205, 207, 213, 218, 235, 243, 251] 0x80808000420a000008040000000000000000080009000000810200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
