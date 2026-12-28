import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce19c31847) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x18628c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a472865)) (.fork (leaf 0xee1d439833) (leaf 0x11562326a))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x128820)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235464859)) (.fork (leaf 0xde1ac3184b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d459893) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd95ab248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21dc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xba56d236)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023f460881)) (.fork (leaf 0x1822844f821) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xf25dd256)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1d21c434867) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2b45588d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd1d9c336)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb255d2b8)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10f1fb)) (.fork (leaf 0x13e25c4781f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x2023846e8d9)) (.fork (leaf 0xda1ac2682d) (leaf 0x110619430))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdf5b736c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e43a869) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc357f23c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x79072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda19422825) (leaf 0xfadee25c)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xce595242)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xe618c29833) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x112a23)) (.fork (leaf 0x1be2844f897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdc5b1360)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfe1dc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xbf57723a)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x5702e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x12d82a)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b44682d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63dc79873)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd5da4246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee39c718c7)) (.fork (leaf 0xf21d432855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb6565234)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee5d53a8)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10c145) (leaf 0x1da394568a5)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3545a875)) (.fork (leaf 0x13225c4a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe2dbe24e)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23a472869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12f82e)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x10b139) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a452889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3945686d)) (.fork (leaf 0x15226444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x121812)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61d439833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe65c5388)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d459893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a625c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xdb5af24a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc33857) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbd5732e4)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7)) (.fork (leaf 0x15629c51883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xf45e1258)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d21a433849) (leaf 0x107607262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2b45288d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63d479873)) (.fork (leaf 0x11518d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x123896)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1d439865) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb4561234)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023f4768bd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce394718c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2d452895) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c64869)) (.fork (leaf 0x102a03) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x640a813024043084)) (.fork (leaf 0x10e1a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xfbdf03de)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c4b857)) (.fork (leaf 0xd219c32829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xda19416825)) (.fork (leaf 0x10d1ab) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1181ef)) (.fork (leaf 0x15626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x122894)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d239c71867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1298a2)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0xda1ac3284d) (leaf 0x134838))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c440871)) (.fork (leaf 0x1e62dc598a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdd5b3364)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc157b2f4)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf85e925a)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x124898)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c53867)) (.fork (leaf 0x108175) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb8569236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc78881)) (.fork (leaf 0x14227c4c821) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf05d9256)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d2394718c5)) (.fork (leaf 0xde19c2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239464869)) (.fork (leaf 0x14622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc8589310)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1101a7) (leaf 0x160eba572))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfedf63ea)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce1dc33827) (leaf 0x130830))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668ad)) (.fork (leaf 0x15224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xcb58f240)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da39452865)) (.fork (leaf 0xea1cc31833) (leaf 0x13683c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394668c5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe5dc4250)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb215c2a853)) (.fork (leaf 0x16e2d459833) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e634c59873)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12581a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce31c53867)) (.fork (leaf 0xfe1dc39867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbc5712e0)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd219431825) (leaf 0x12c8a8)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21a433829) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2444680d) (leaf 0x140850))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf21d439865) (leaf 0x138840))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb355f2bc)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12a824)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfa1b43282d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722d452895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe05b924c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1021e43a839) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc3d802fe)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xfb5ef3dc)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x13623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xcf597242)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1d239c728e3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe7dc838e)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc59893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdcdb2362)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee19c2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xc05792f0)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf75e725a)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21a432849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12223c46889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd65a5348)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11b806)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f899) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12b826)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722644b889) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe35bf24e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x20220438841) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc758730c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x18620c21803)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfe5f525e)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3345686d)) (.fork (leaf 0x1922a444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xcd593242)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x14227c4d88f) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe6dc638a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba3546685d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762d459833) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xdbdb035e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11d80a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x4e01c)) (.fork (leaf 0x1c62ac51883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf55e3258)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xe21a432849) (leaf 0x132834))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2944682d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd4da2246)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de39c718a7)) (.fork (leaf 0xea1cc32855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb5563234)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeddd4254)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce39471863)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x107145) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12789e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1021f43685d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xfcdf225c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21a433849) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b45582d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023c4778d1)) (.fork (leaf 0x15a2444688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd159b244)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb155b2b4)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe9dcc252)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1da1b435865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdedb624c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e43b869) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11e88c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x73066)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf95eb25a)) (leaf 0x1b235469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c23646a859)) (.fork (leaf 0xde1b43584b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc71873)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd85a9248)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21dc39857) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb956b236)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f891) (leaf 0x148860))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf15db256)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da39471865)) (.fork (leaf 0x108a0f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc53897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b22644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe45c124e)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x120890)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x19222424809)) (.fork (leaf 0x1171a7) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xff5f73ec)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ce19c31827) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xba1540e815)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239452865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x109147) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e29c4b837) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1288a0)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646a899)) (.fork (leaf 0xd618c2582b) (leaf 0x133836))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e638c69873)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd9dac248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee39c63867)) (.fork (leaf 0xf21dc2b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbbd702de)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844f821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x10a163) (leaf 0x12c828)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433849) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2b45582d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44888d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd259d338)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb2d5e2ba)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xeb5cf252)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x202384688a1)) (.fork (leaf 0xe21b43282d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a895) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdfdb824c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021e43a859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc357f2fc)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xfb5ef25c)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c63857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x15623445883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xced96242)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61cc31853) (leaf 0x11862926c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17e2844f88f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe7dc8250)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xea1cc32863)) (.fork (leaf 0x1762dc598a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdcdb224a)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x5a034)) (.fork (leaf 0x16a2a4528a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12d8aa)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 8 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21e434865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1da2f45682d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd5da4346)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1d432855) (leaf 0x139842))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb6d66234)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc778df)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xeedd63aa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e639471863)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644b889) (leaf 0x146685286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe37a)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x2022043c841) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc758723e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12f8ae)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c69857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x121892)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c678c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe6dc6250)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbe16c2b853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a626c49883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xdbdb024a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc33837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbdd742e6)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xf4de2258)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21a433829) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd45a1246)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239c53867)) (.fork (leaf 0xfa1d439855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb4d62234)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xed5d3254)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12781e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x1021f43a85d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xfc5f13e0)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c69897)) (.fork (leaf 0x1d21a433865) (leaf 0x131832))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x15a29416825)) (.fork (leaf 0x1161ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023c4778e9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd0d9a244)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe95cb252)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x116a2b)) (.fork (leaf 0xda1ac3282d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc59893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12689c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e43b875) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x11e80c)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x72064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf8dea25a)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646a899)) (.fork (leaf 0x10c169) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b448831) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd7da8248)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21dc39867) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb8d6a236)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc70881)) (.fork (leaf 0x1822844f891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf0dda256)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d2394718a5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644a889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe3dc037e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239454869)) (.fork (leaf 0x18622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x120810)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x15222414809)) (.fork (leaf 0x1111a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce19c23827) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1da3946686d)) (.fork (leaf 0x19224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61d439863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12589a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x125643274))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbcd722e2)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xf3de0258)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21e434867) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622b45288d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63d4798d3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x123816)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11a804)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023f47d8dd)) (.fork (leaf 0x17e27c4781f) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12a8a4)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e639c728e3)) (.fork (leaf 0xe21bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe05b9370)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a473869)) (.fork (leaf 0x1021e434859) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc4581300)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2402803004003004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea19422825) (leaf 0xfbdf025c)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3646b857)) (.fork (leaf 0xd219c32849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14227c1081f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1121ef)) (.fork (leaf 0x15623c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x122814)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be27c4d897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x129822)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf7de825a)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d21a432829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x1822c456891) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x124818)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ce38c63867)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb7d68236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12b8a6)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e639c718a3)) (.fork (leaf 0x1de1bc3582f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe35bf37c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23a472869)) (.fork (leaf 0x12622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x12222408809)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x160eba296))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfedf625e)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be3646b857)) (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23bc738cf)) (.fork (leaf 0x11e23445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xcdd94242)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61dc39833) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1a233c668cb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1111f7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe75c7250)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x20238440861)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdc5b124a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc33857) (leaf 0x126645274))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11d88a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf5de4258)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21c434865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2b45282d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd55a3246)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xee5d5254)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0x109145) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea3945a875)) (.fork (leaf 0x110197) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe25bd24e)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xc658523e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfcdf23e2)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee35c69857)) (.fork (leaf 0xe21a433829) (leaf 0x105603262))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023c4768b1)) (.fork (leaf 0x19a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd1d9c244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14685c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xea5cd252)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec59893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdf5b724c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021e43b859) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc2d7e23c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0x7506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12e8ac)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xda1ac3184b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63cc69873)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd8daa248)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb9d6c236)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023f478881)) (.fork (leaf 0x14227c48821) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xf1ddc256)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021c437869) (leaf 0x114e22442))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722844c889) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c1380)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x18624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xffdf825e)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28740d342ab981630820fdc9d50bde07ea150c55d0d190a7e2f8828e8537298c2d94299900a276214bc9df075e11bc14242958426275a149c43313d50a464ea89830bde1a1c3478563015a0a3e4c181e3051b232c54588ce85171844144c5d90b9d0a1e4ef844514a21122142c44513bd022604180890b5d0a0e71e80f31c7d09fe51682128467275c11a823284fb0e8c250427b9aee0ccc6bc42799c0e382447488eb01c909d60728733100909c64a58a8112a109be1ac8a4706a9088e11189de80fb01f44e7426d9a92357a078cdbd01e236fa12bce5f04ad099e168835484cb1a444ea425d8746126a120c2411cd1095e1208e668497092c4ec425591ae23544f6425392f625cc4f642518f361e5c3c5424d933625ec38589b484970bec51b82fc8493381c20d8e08848f394c25a8e54848b1e2454787868483398c07a8e64847f197c32e80e0845f1f54117423b8f5e24043c5423794960d5a119c9d703a2081a117c7d301c1088e48683a3088d085e3d687af13d9084662c81fd18b5083e3d08a8f0f3d082e10a89d68397072c4ec420983c604ea103c21113ad07fe4ea865703f7260c343406580ca155c4ec406180be01844af89d883f327544c2868683ef03ac32785d70b9d07c62f880e083db0cc419680e283d7244c0d2c1a513a107a64e987ad0f5e19b433a895912aa27b435881e78d5e07820f2c7a315161e9a0f1c87510ee03820f0c7b10f5603920b4c9d703b205a410841df8a461ec43c641c5905e07120eec2dd05be037a0e5c0c51002071641980e480c3018433641ad93aa133403b81ee818b27643fe80c5100106ae16382c301bd06a602f80c883473a1474a411f823e32fa0d0c11f1979067608f8cba8337047c65c4199823e32da036c06d179d065e0368bcc832301b45e5418d80da2f220c5c06d178d041e0838bc082f7041c5df4179820e2ef20bbc107177505d60838bb8821304245d1417382122e820b8c109173d05be0848b9c82db04245cd416b82662d020b1c133167d057e0998b3c82af04cc59d414f822e2c7a091c123161d050e0918b0c824b04945804137824a2bfa085caf1026e042c5714141826e2b7a09fc9c70a4d04f64e4827e827726043a788c682730b4c06f41358b7616f44f641318e6a23643b4412799a61d4c66a411f9966000465a411d86e20d6a086c1a113a101f62b5807d13a904265cb80eb1731041e5da8bb7020b274409889d50be5040e5d28a1b174d01b65e180ef1789002e0058b7d16d5002e09c806d02662d0c0978b35024e2c940918b15020e0414084810d023a040c0058e931d222a92005c00b1565040e0818ac0823b0474565410d821a2b62084c10915d104160828af8820f047c583406d826604bc08b8123024a2d5c5ac8b4716822cc45998b2916422c3c58081350216041c5708ae315ba2b440368ace826b2bc4576813482732d6c5b44137826e2b340738ace826f041c56841358b2a273a099cb3701da2ce2097c117024e2c8a08bc12f0266045c085810715e62bd45768ae115c62b745688067159d04ce0928b02825f048c5884127824e049408f8b04824f048c589412595f6000c57e4123961203a4585411f820a045c57b4105821204145734109821a042456b410d823a0434564411d823a047c7488e8f1545047e0058ab0823b040c55f4117820a042c57241058212041456a4109821a0424563410d821a045c7478e8d1541045e0058aae821b040c55e410b820a041c56941058212041456241098212042c7468e8b153d042e0058aac8213040c55d4107820a2b0c08381091d123a1c54d410980162aa2083c103156d041608281071d163a2454e410780162aaa082cab90207272455a400b938a2a9a004c00914be002a07bc00914ba002a07ac00914b6002a079c00914b2002a078c009149e002a003c009146a002a002c00513fa001a077c00513f6001a076c00513f2001a001c00513ee001a000c00113ea000a075c00113e6000a074c00113e2000a073c00113de000a072c9cb138e27a2071c9c9138a279a070c9c71396279206fc9c51392278a06ec00b1386002206dc9af0015036648f800a81af218400540d590ba002a069c765000d031e3b18006818b1d7c00340c18eba001a05ec75b000d02de3ac800681631c8c00140af8e3a000a056c60d000d02ae303800681531814003409b8c06001a04cc5ff000d025e2e48002812b171c00140938b8a000a048c583000d023e2bf8006811b15f4003408b8af6001a044c579000d021e2bb8006810b15d400340838ae2001a040c545000d01fe2a1800680f7150400340798a7a001a03ac53b000d01ce29a800680e3145c001406f8a26000a036c5110005019e287800280af001c286800480ab001c285800480a7001c284800480a3001c2838004809f001c2828004809b001c28180048097000c28080008093000c27f8000808f000c27e8000808b000c27d80008087000c27c80008083002427a800a807f13b4004403d89ca002201dc4df001100e61458004806f0a1c0024035849a0022018c109000100a60828000804702340024021810e001200fc051000100760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801300050036000800f0005) (ReplayFast.packedGroup 6 0x62c0ba8ba9170a05b20acc15917a90d9e5b7836396922d7209bcadd026d068e56d813682d7068c0b583631cf505ae0b58e828347068c1b383631cf10d9e0b58e8085070a0c71d83671c610a0e1418e4487070e0c71c83671c5d0e0e1418e4286bb0d7471b83671c590d761418e40868f0d1c1b48dba868f03c46e441a183420da46dc41a181e2371a0cec19d06d236d20cec0f11b85066e0cd819d024e337a0cec37b19d9066e1b98cfa832306440cd812719b9066e1bd8cea83230dcc67c418d831a06440938cda83230dec674418d86e633da0bcc179031a049c66c418d86f6339a0bcc37319e9047e08f8179072e328a0bcc37d196105de0d08177072e32820bbc37d195d05be0ce816f072e327a0b7c37d1959055e0cd8157072e32720abc37d1955050e0a18191024a2eb40bc414382b22f620a0c141031a05dc0b78baa828305645eb413782ae0d1c1ae8143026e05041c1431d9c66244c71a431b90e2176c327840c863321644e7430b8d2a1a6434d869706361d14072852f0f460c2c18e40b783c203943c780b70f490c5e44a8897062e1e7c03a8318821f03ac0ae8129021d0e466bb8d7905da0e42224c9d702aa053a1dac36b07690b961ad82e484ef000413b43a181d60e8408a810e84fb2784256827c851303ac144444781d201dc02c444581d2017c15f8058825703ac0ad812b021d093642c8266801300241264131800a04c2221c9d30cea2994339443f8aaa03b435b88430b09022604489ce8877127c4f0443989322782219c4a113c110c634789d4885f1a2c4ea442d8ce2274a215c66f13a510a634689d4884f1a244ea42f785ee2762212c0010e4d03ce0798922884700143b440f781ee13ba066c0cd1399108637589d6883f1b9c4eb441d8ffe276212cc00104b1106e03e89cb0ad9106640089d8882f000c2a3441581d6043a17ac2f513b10be617c89d885f70bec4ec42ff85fe2762073c0e900b1034606889cc819303244e640cb81962732067c0cf139900960738024834f069c4e84413889a277a208c44713bd103e22489de881b03ac2e741f383e627520fac1f513a9093e003824e8817113c4ef440981ee26aa203c94b13c110164a789e08807251c4f044018dda275a1ffc66d13a50ff64a689e087f725244f043f98936278210cc21913ad085610a89d687ef16bc4e743f581d215321f8c5b3139d0fae2d589ce87cb1bbc4eb43df8b5a273a0b8c6e513ad057e00484f0824b05c40af8b8d16b627345b58b7116be04945a280a7168d057e0af8b6a87bb27844c18657059d0f6e1d380de87ab11344ef438387062bba0afc15f16e9091e1238e5887a7091c72b435d86ba2c6a1a3c34716550f0e4ec8739109a1ff21e0c9d30aaa0efe4e986990ce10ed64ec83710e7220121d9c0ed0aaa211c2c243b198b21a7462d439f9aee20d46bc439d8f1e00bc4e64399800a038a1cbcc9902c6325a1cacc6718d2316462d8c4d146231121c9cd250f66349a1c8c83d13d90e3e03e8077071b1a1c4ea438b86aa283c1af438983ba128a1c3c533139d0e16164835a8677078419d80e4852b25644aa89ec84730ae41ad41f993aa15a40fc421388ea052c228416382c61c344e7416393ae08e44ea8711139d053e4eb8221052904ce4eb8221042604be0ed81d901bd045e073851a82131c1434a868c820f274c33a8a730ce1040e2ed866c817327542f786970d1501b6197832b13d5002e081838500da041c0918bb30212058c0a7800b022e04bc0998b93172a2d6c1c38b4517022c5c05c89cc870f2c7c5998387168e2e0c594858b139d0e1e5a08b2f167e2d545b28b6b16f1053e0a78b4f16b62d8a0b1cb5b02c62d945bd800b17290e160ac8bdc82072fbc5f6838502062f7a1c2c123175e05ec0cb817382b22f6a091c173070a057c5bd812302c62d9a1c2cb9102be2dd45b5415f82462d6c5b1412582162d2a091c10b029e2d42085c15f070a0e1c09181250706042a1c3c35d16390e161a38b2c8707273c575853315d90df66528007194d0dee670800519c50dce677876f19e10da64e78daf10b236c21b3ce29059a38aa123c2471caa12bc7294247848e27821b1ce7501ee39da0b5ce7d001239fa0b1c14f16aa05ac1a3812f1661053e0b1836306ba053a1b1c347165d0d7658b89d3163201944e6415997a22f4c0ac89de83df07bc4ea434d93a625741a5c5e30cd90d1e593807d16510d1668f8d331a6a34946938d1914863442152c0ed01c509de13b82a504b10cee3998790866b212c42489ec86531a6434b81e0863b1ef44f6431b8f3e1ea4297830b01ca1edc4f6431981a6039218bc7a90f460304188c52f01c90c2e3da830a861f19cc4e9430d9c0e10bc704430b8f760392180c9d5139e15742d5808f0d190bf64e9895f0cdd0bce17786b1042d0bc63fd89d885df1acc35b81e085db35dc6bc827b108a2762167c9e1128e2a444a74139859e04e2175c49d13c100de18f8037064505464ef846102a2111a174c09d0142037a173c3bd0776037a172c859139d0b8e3e087c301c90b763fe89d885b712b41d184a285af381c46e8e0885a7210442380e4859b11744ef42cb8752111a102cc59040a316a161c6390c6e27b2160c25311a10ade72d84d91cb9091e7298e55048e25844ec42b593ae1c1c32b86ea83d727440f584770563)) (q (ReplayFast.packedGroup 6 0x10b2150c9d503c20ca415045bd83c21ea20d1c5630719042e5ad810a826f068c01781368b77341468c45b3828e16b22d8c9d900c60cc412545af980a06dc60343439aee0d0c6bc45ad81c613942d0c02b030d15fe6f28dfa84d3276439d89c504d10b4e0b9817a811730bc61b40878116021a05ec9d903c2039405e87a8855335dc1698d7881170244045841883f310a404d838c83971cb4212410993aa00fc4eb80a5130a277c08481cb13a504261ad835706320ab415789cf025e07e42bf856913a610a434c80e50ada1d0c41588371222243c456840712aa27544ac810913d9072e1b589d912be072c2d042a385520a8c06f45ab839a073c06f45a98f462a243d245a78a5e1e8a2d2c7b1139e215429781e48b47148c48685408b4327542bf89ce8b3f33041318cc28b3b367c1bb8da08b37330439d8cc283970dac1bb81ca8b1f085c079458b8e72224a2c2cc590d6a316a2c1c225043e27aa2c0c5d1081915fe4c2856903f2026c214457d8632079429789ce8aaf128426a84af1b2e12dc0d085568aeb1a542ba403f807e275c052844913bd0a66072833b0e660856530878e807f00fc4e84087810e10a205ec733017a0a62043c9d90aaa021c20c403f93ae27840ed81d9014a277c0b084dd042a0a14208838b06ae11cc234803f06f227ac25e84330949144e4ea86970a2515ee03280c881f32e0c5c080f901fa038a2bcc40d01c115de07281c50e8620aa2bac69b13d915ce6b78d8480b7016c07345719b0a365a2b7c161040d15b60f080e50e861ea22b5c36b06ad156e39a878c8aaf12ec6eb83eb0aa337a42a6cdff1c250fae2338369048211ac0b9825702f5020603a808107d5152e01782448a931a640724547847a27aa2a2c35b14820d5a2a1cc37189913c627889de8a831e2c541878c8a7f154c1fa453d8d3210a229dc099088514e634c8561085114de052836b06b514d628f8116815b02b4054843084eb0fc453483de80f71e2403d8790839727640e581c50aaa09d2109c45b042514ce4ec873912da0b72294c56507e908564eb821f045a085225ac971096a2762293c3ff01160c3a27ac4f513a90f0e4ec896d0785149621c84cd13a9147604f80a301bd146e37a85090de11466489840e83eb0f2c1f4843283e707cc50e81f48a2f075c0ea84dc8a2b27544c184f506520784289c5ef086114460e881be830f060450c81868a1f2764130832d05fd143608080ff13d5142e27889d08a13184c30880e08a0f148408b4505820a17c40f94503810a023c1fb42898c220a22280c91308ea13fe07281e10e8a1ea227ec86910d6038227dc72f084913e64ec8555085a024420c44f788b213c227ac55d0d3209961328a75085106fe05284e0837306e40df81ec89e7236446d80e48563274415881a489e31044514840a87b70e941ed42318462090c4f54149804e028c0a4802489df04640c244ed93c2133421c84eb83ae075406f44e984be0962273c1af036607b2210c221045610821dcc12908290ede1dc83b701bd05f60be8a2102fd13960d781b301c5138e25684a289c308d411081470435137e2c383f486ef0ddc42689d889bb0ab415780de89b721bc43880e089af190c4e944d59b0a361c13d84d19ad635346ab44cf939a034450180ca899737846fb419d9ba236940ce44639afa364222fcd531ad911766a98d66889f34ac6a0444d9a0234521becd011a350dce1be83728897317c63a439798be31ea0bac17518910dee6198c4886cf30cc627416d82da30820cccbe317f9027604e8bf682f32f8c5fb4157824e0e5c6964127824e0dec68b4127824e055c0bc81991991049e0938d0282af0d9c0ab846319190d9e1b1845f18ed0d8e0c5845d18c1062e0ba844f189505d60ba844d186905d60b6844b184505b60ac818b1819056604e817517f102760b6815917c90166074809d00be073c02c429f808e010c14f428b81d621c432e828a8507216c294426b934615ba0a0c4e904d5042e0858b7102820d9c5c4416d821605b41b18b72848f0a0c123446d850611b2233c46708d913167028e188987380c70c44c19c0a385a25dce031c2d12e66ec8dee896f37646f644af9b360d1a250cd751b15127e6b98d8a893b35d46c4449b9ae6362224ccd491ac1125e6a58d5e8927348469b44919a4634da246cd231a7112160cd8d0c823f320408f447f9906047a23ecc5718d511ee62a8c6a88f3315c6364477985230fa005c00b1831065e0058c168217065c0858b4c832f2d245b0416b9cda05aa0bdce6b02d505ce7358e708247048c600414382462ffa005c1230016300a092c14317cd048e23b8173032e05ec0928123176111de0a18bea88e3050c5f4416b9cde05aa120ce610481091e728824688db393c12343d39c9a0f4a235ce4b07a50a0e713828288cf389414143839c460e0a1b4ce2107050d7670e835c868f36b41a341a19b560682078cda901e20da46db40f181e237121cbcd1306f7049c67f419b99a2066a0c8cccf03210636665818c86e7331c0bc412783320dcc1bd8cc5024e335a1bdc37b19c90dce1b98cf2823f325408f4177992605da0b7cc8f02dd0df664581568333118c0cc837d19120e5c64d437d86fa32a2231cc7308bf317422ecc47089f30c4226cc1f089730240c5cbf502eb05645f0416d970e05020acc36702b2) (q (ReplayFast.packedGroup 6 0x15f2285c50b13bd149632589e10c9a18f429244f78c92154c26f44ef93be0a7427b42bb886e173213bc3a50576097c13b42198432275a20cc41913b1028605084ee8ab3191c2eb86110819153e32485590a9e137a0ccc3730331109e21389d48cb3192c1fd46458bae0ffa320c9e10f8e26042ef46399b2e068205ac0b501bd182e2ed840c87570eac1d680de814f029c4e6447188e212da0f9cd8101e3182c6ca80f0803b07cc4ea401b803a006c07c89cc8c6f1c1c4e745718ae20682231cd251486349a0cec463033910ee4f083f9149a10ea25ac4b513a5033606689cc8c6b275462183b10c673134631455181661372108c6090aa10816102821113d5173e22b85ce872b31a41ca8c4318990c3615e84cd05b5086610c8a0d040d0a4e7038e09061a0a4a318cc590c06316a0e4c2210301071e0e381c913d5173621a80e311d21732316cd851c26365c6ff81a10c5718246f4462993b209843124627864628e4190462593b20bfc50182f88c471c1c1c6406580ca273230fc6571306254a30cc84709e61856001833d01c5184e4af83fe8b9b000c072434d869a274a2d2c2b513a9167e08d81828a8b1bd437c8180869b192c1a642c986d60b242a240c78f2201ec06380e483a716940e989d48197260c20140c981920084065459d93ae02940d1444580ee111212ec9e1095a09720a9c15302fd156e0858b6a8a0f162430985310a0d0bd64ec82f5148a0bda257c2630b6a109218ec31d0b9902de18e855b0b3e34d46a38d2f016d04962ce8bf313a22f7c2d7812517f6303a1f5c31d07d511c62ad84ae833b167c2ad819c86bb0c741ae40f18ab603c21b9c59d08e10d8e2cd8372831b166c0c641378b3a04dc1b18c7a8323166c0c844858b3612120a1c59d0285183e2ce81248247167409141278b3a166c09b812682eb167409b81748317167409b818a82af04dc2ce859b02ae350204ec1370b3a0272306c1370b3a0d8c63a41598b3a04dc0ac410b8b3a04dc0854477801611da233c31d08cd091e18e824688db0c742364383863a0e0a1b4c31d06d112e62cf84b8896f167c25b41a18ab606821a3c55b1b3a0d1a305c59f1ba918262cf8dd684c71cec13189d88c0f276407085fb0e5a0b72302c395185a30da301c6b90d6a0392300c37f06a917fe4e9863d0d32041a2fec0e509e61d14466441d844205540bf40cf92260a12066c0cf13fe03320e5c74b0395106620e8a83083117ee3e687cf01c117e64c185df92b6177a19bc337007300e407145f793b20ae40f6824a867f277c23a816505090cde19b833f13d5019603289d284730dac11c45f593b20dac12545f393b2353c13d85c68bd713cc433828c8bd3275c32b89d7056a1c1c53b86e48bcf275c0b08235043105b609b859d17e605b22f2c31d1c02172c262846d06d21766120846b04ae05aa213c42714f20e322dbc31905ca0d7c04f84dc8b6b1dac3b680e08b4b19144e9442f8d32157421745a3853a0db411bc23706b1065e37a89d2801716740cb800b0b5e2fc2005c1430015167e4ef8dcb075237322cecba502362e9a09bc1371399166e2cd859f13b1156e2ce89cc82d739cc0b54557814a15aa277c1530891020e4e989d50d320efc0418428860306bc27741f1939e27542ae8301071a14c40f8453d8b62143c07145398e521d04212428f851e233a28ac53913a911260138024883727542ae853c862f0dfc18c81e10afa13fa161c9d30d2e1784187429987fe02ac216406b90ae04d442882c3082d016e035805a851f0304463402993be275c0528029089109ae25e823b894a128a01fc5b70b6a27b2014c9df13ae02940148a2d034500a64ef80bd007e275c01489d312be17544ec85370632273c27a85150afa13fc4e8891302c2116c1ea41a393ae08840aa820a81b7277c0aa80d588b6104205ec2a7010f0dfc1c5402993aa277c01f89d7014a176415382ad055e0a7409789d30052021c3d885230afa260c29b835b080e0ff44ec83770a82168c11d890b017a0134209891301aa14bc4e740d593b227540f285a90f4a036c45a899d08620e344d0869b0d2a09ac4f680d510a210642a9841a817b05844e840878052275c4ef85d9055a0abc4e9829d025e0a9c4ea803f014a0a644c185d5080e02f429b811d13b2021c08440bd8baa27544c18319139e13d405e84ff062e14c445681a3051d0a664eb82988a0307842ad80e48533277c0aa829908de274214cc9df0826116a084c1e1053100a601489d0817b14540f240b79a8a35746b785568053275c052802906b6277c2ec82a7016e1ec42be40b793ae0294014835b139e0c644ef815513a600fc27a85d50a02104c22d403b83c2039439a8790805327442f289df0bb20a741a4836f06ca275c11080a502aa082c4e982a7047a08b44e78109016e1ec4297845b07aa244c23481930f4a27ac0c287530052137400f831f00760c9205bc37706d6277c22d83d51226064c0c084f5005e02f453180b68213277c2ec82a7021216922f2c9d3007e17562ea89d48bb317644eb45df90ce101a2ecc9df02aa104422d45d59306144a10ac2150f21168e3d885a28ba301a402d45cf88a627aa2b7c9d7046a15ba2e6ce01098a0fac2e5ce131c2a09246f88dfa838730140e18c068b93274c34c85550b89171e6ab8d6b1b0117164e9842b14de) (ReplayFast.packedGroup 6 0xdec15f474d9ad61d2669787011aad1c564ad87148ae335bc2b8819c8e87358c628808b18fa1a540d08c4d18c6124468e8c791a6605bc3778d05093202de68c80b68e8318b41f5473f9aae37946b581f28e7b31e40b745d99c260da42ec473b8166086a398c4bb0c5615362a683ea8d2310d421b80e28b3735646b5859b0d223602252c4a50cee19c4396c227030103d637986f70a8a27b407a86708e1b17c430541178ce603842988116877310b4215822b0e190bbe0ea83b883cf0bbc0f3472b81c21c9e2b284f68e4b1134227472385a200a2390c83308310d661bc83588cb327844af86588d4b278416286a48697274c4b6834a8e3f316434e8c5a89f313e4072471d82c6086238cca750e31040e4b681028e370d0c071833d9aee0cf46bc471980a2015432746159aee35e41a1861505511c5e02780530c9d1c5639c82dc8ca31cc43a5842481830304385464f89e6234414687450bde0392303c5ef0519180616a860087ef0fdc07244bf8c9e1944303423b897e08ea389cd77067235e2388c8e111ce27b2386c11b03091c2e3d28a630f511c263dc80e4843b275c10e86c5845a082a348c27b1a990fce47083f288d711ac12b4677894a12a44f542b785a202f2108c677056e08420b5c2b702d5193615b8690833b0adc33b819c823f19dc15b811e863b0adc18e45e5856e179205bc677056e02da0b6c6c50c9a05b21f5c2b707d5113e33b844e826f19343628136893319dc24c426d8cee09b20bac64d0d8a05d20c5c64d0d8a062a04ec64d0139183632686c50c19056632681588217193408542ab8d8a0aaa23bc6c508ed002e362800b18523102120c2b70481095e15b82568e0319dc6a246f98d8a309a378c6c518491bbe33b8d4687ef1d1427f8a630f490a6e14d83f68ddb2154297856c8dd72154298879e8d0b041c34246e993c2129425e843285e71d3c46841e785e6079c10b43f993c210cc51783f88a931a5c2a446e7822a1052342c42d088612d4342415782360ffa093c6c50cee1934093844f08c6055a2ecc2b708da1762372c5ab037d001e00389ea8daf1b14326809d0b5e0aaa295c52b0a691b3e1cb816e8d9b27844ae865888c7118c68842b7856e396c4c58e5c856f0adc4ea41bb98a60e520dcc1b9037601b2364c07d07e11a7634e820313a90ee608a83b88d8b306c0e98c1c8d7b277c23084f08c0b27546228c510c091ade4f084ad058a0fe235ac9e105a21334175443993c20b1412e42eb93c20bac21c465b9b02196a359c3db08211ac63158dfe857f112c1b1405980ee0afc02c46ad864a282419346ab98b2080462d46a993be0e8c277455b8ab619365a280a7168d117661c8c4d08b9074e0e9864d13ad1a9e0d08d1c8d4b12b41d1825d145e10ca351c0df0d4301dc18f42eb94a60baa1dbc569105504ae1db812a8d3f233454688ce86b30d941ac4153804e054a016c02f005a1e3a34dcd33068a349469384cb1a0a1ee4318867982de318c63c465b81e237921dfc5f301e10e861df865a82ef04541f7412d825a0e820b7c67902dd047e33c847918a6047c633848518fa124c0bb826d0342126c68e84711a6612ec6a3866707d50d8e33c83628d2b19e40bb447f8cf211fa349c679023d049e33c812682af19e40ab43f580ca0fd432889d286430c8c19083190ea61ea2348cdf1033637fc18e84c51bca0fac6ee82d71c2512ae4eb8235040d129e25384ab0ce11a3e25580f68d1b27844af87c7080d125e1538475050d08466828d1f068a12346a384971ab6126c6b784711b0a12ec31c821107d505ae6ab8d71094211c425d8467048205ac12b846b06d2384c6ff862b0c72361426a839f1ac5022e63383950762022a345c9d30652110a19dc4cd0be22752063c1e10676148c2a0408d811a1fc43f680c687530ea44ef46898c06274a2f3c9d70bce28342b7463b980a18ec60345858b0a274a265cd250f7e349a22ecc65185a0dea169c8c7152a23220cec6791be20d9c6318c7902de341468c8d2f1a8a355c6b58d8101e2066c6ff84c506f6112c1b1844d089e11740ce8de71bf638541b4824704820b4c12b83d306ba383c70882d71bba132a343ce071c1223ac15d468582360fba341c9d30aa619441ff468184560ffa33fc64f0ca20382171cd2505c6349a33ec5f10819100e16a84028cf712d425684048cf3321c1158c848247048c5f98bfa8cef34f416a8d3a8577381c15d8e088ceb274c4ae83fe8af3136c2bc45bf858a15aa2dcc5b90b7e03920d4c9cd01be14740d4464d8c9a274a339c5870b120382338c1b5036227aa337c76f06ad19b60b0821a8cd7274c4af86430b8919a609783ab0829199e6ad8e131ade37fc6c286390c55198e5ef8199181e30442d78bf102f109fe4eb80a50442275c13f820a8cb70a6407246498d321a5c18b460982c608d4214459b9b02360c1cf8d6308b9070605285a2837706ec0e081ec88fb1c1c0b8447988fa11e462c8c5b18a231145188c428973274c4ae8526896f0294053841e80d714bc0354347868e12e20c6c347096d05be0b7818c8287050c60941238246305225cc6090971066e3048dea832306442cd819b1a1d17e60c88d0a8343064468440b59b320682059c0b3016908ae11589cc89f313e44e9442f885e27520e5c76b0395177e2ef89e08b9b17e44f0457d86fe)))) (q (q (ReplayFast.packedGroup 6 0xa843bd8999133613fc295851f10a21b042a0878f11fa1fdc2ba868481eb0b446b18e490c9a1ba435b80f10a1a04bc093859a800f358c23a83931a2233f44e98c2d0b5e2f7c30789d517e62fec3518c370c6a0ec4621846f02960ab415787990ab60ba41bd86cf1a0a34643b181231876314463386950342347469986f91ade1354005847b090a124c24c84a11b1a18e41a3843d08e611a46a687b513aa11bc4c188671a9a11d43b784af055a10f416889d312da11cc0a58d8d0e72244c31e84f70e0e13d430f85d501ea11d46888c2d0b5e2f7c3078bf317f61a8c61b846f0ede10f423984690296244c0038c6f03b20884052866d0326061408a4007895e274c4ea84f701d60384383863d09ea358c1c98cfd0c6a0ec46168c4306f61b3c6828d190ec62f7c30781231876314463386950342347469986f91ade1354005847b090a124c24c84a10c720d1c4b682bf033a11346bb8d7906860cf4227834109ca166c078864d1c92260c30f85d50c9e0a844cc899b0c2a147c2a0811111fa0614114800681eb193c1508999133613fc18b851d10a20d6c1e1811d06ca0dbc1da808d0f1e0e7447e851f01ea15d43cb47b59aae39246b5864d08ca03c40698d808f4713c422d47a18626099a3cec9d505a617bc4c4874f01011e6e075851c824f31bc09340d39aee35e41a1833d01a6089c18085ac8f33275c09787748f2f03842ed830e8e4325b439047778d9e1ddc09b47938a3e03823c5c06505f91e2628e844509b91e1e4eb859d02aa155c0b187750ede074c01447218aaa1c823c1c753064904ce0a5859d0266067c22444ff83c213fc29781e48467275c05982328d7b0a7435e475d8c721d7213fc9d702aa09fa3c0c5f91a391a3e114868e8eff01f4192476d825e088410d475f8c7a152422147198b36198a225c36708950bce4c1864e82f72604179417382e605ea2f2c7190bc9071626682d88103273c42a85690e0e20ac0e280810ebd1d5631a873c8ea32e0c2dc8b808e57042c0bc47159a3a1c4e69986f08a1b2e0c2868b808e1b274c61683b10ea11bbe37c8d6e85a726243a782d28cd335c46c2437d86fa0e4c3b1447f86fe099a009c013001e19a2095c1d9001e04aa0c8c47f03211a4e3498190890b11fc24242418d2612120b9c24102e5126637784988df31bbc6ae46f18dde356a0a1c1430df1048e09186f88d2b31fc34a462798221bc226cc98b09b22752252c4a9094911f623e89d6877317141dc43218c4e0c8220cc41913b1194638a89d8895f21a43284497892e277a024c049009612ba1d6c3ad0e1918fe435863e8a0f1db428342898ca621ac2f882888b37166c2f943638e260d8a388c6f3042d117e6ab8d711b0a117c3aa47018dd61caa34fc5f10c450eae5c18b81075603e229dc09b0a751a763888e088c4727542b486228d23236c2f6869e8acf08ac110841e8207040c4e9453f8ace14fa306c60d06c5199e3488e0689f3238470444cb98de1cf222ecc630d9d112e225845c872f071427984f901c90aee25d8d3307d61bbc333416f9be2132c69986ef1ab635bc6c28639068e19340788d811ad6355c3808d2f1a3234140b7839718b2316c34e82bb09760fac7098dff0c5637744b6888507fd04de09b816e8e63361439847578bde07123a3c4ad087508461b2836d06de33f4108454d8976153239bc2ab06cd084614982108e2730b430646638c721d5a27cc7470e6e108a1ebc065088d001e389800707210f3e1e783d7030706144ff8182824b049437844bf8cc61bc2225c77718c50a661b1860d0896040410240c593a6031425f829909f10f0e1e1835a8a6701dc29980e681df2e0c5c080ef01f11d6e1bc89ea88331554423841885470a8c3ad477d8ea61c2a101c49304da310c62889d50762319c6ee8df11ac630dc31a8c7f0d2a068468e8d330dde356c6b784a108e21d0c63c8e071c1205bc47584371a0a185468c8d851a5e18e4101446588ca12a41b7822901ed11f6339847c85df028c17744f78ac613da2e1cb83170217042e182528e671ccc3d5878e8ef713d428980e48173299c05c47799316260c175c9e105a20baa3bbc3b118890a967038e0904f210dc21a82a4875700142dc42ef8a3a0eac17740c18e8a0304468475d868e0672396c8d90e8a2342386c14505dd07be0c981ee8bfb27840e882ea8bcb015c02880550bf9080e32687010b8e03c2100cc5918b618c41018201073117666ff85e5098a37946ee82d70bb11c260d8872c8cb7066c6ff430b8aea2144185416b82d6355c26a8e071c1235ac31c843711d618ac30a865b0bc918fe31f870c8997349469384cb0e110ba65ef89d117e616bc3ae414f93ae0ba40a7477593ae02940a747739a321d8a080cb8302022e0231bc637014e02940b843399aee35e4069c339068227aa05bcd11072602da036c2b900da0c9a060c0d301811da611689ea8ecf31f434a46a3981e1bc2350c1390d450b6616c86a08ecb0d941ad47639a5e1c02077c0ef0b711d8609a84f28ebf14bc3d0475d82f20aaa3adc2d1010d14ce032853289a313446c041c79aee35e438d83410672071a348c6911c111d5631c8d810ea91cc631c87308e8334cc24d86ef08e2356c25d8d6f0e811d661558c38827b00dc18f875302791d5e1a3875581e219321e9c2ab06f5095e1e982568ea3) (ReplayFast.packedGroup 6 0xc0400b8d4d0e361bc424d8d6f08e2361431c862b1bfe13141f58e131c12273c44b870a80e327544f089830cae177c6ee89d312be101c1fe8d8d1c36391c37086cb0dba1b0463785d5078207842ad831d0a7e16a403881e2863b358c4ea89d30762310c5ef860f024630b461d8c5118ce002c23d8cfd090a34441c984930ece068468e8d33093206643518c370c6a1cf4682834106390ed64ef89d11452118411889cc86fb27441be846f13bd005e00b83b481e70abc07943b5802a00642d6437d86fa277c4e889d7028e0e8c22d80db03fa0abc3cc89cc86fb0df44e889d7028e125c4ef8e1b139a16bc5ef855b03321a8c4eb81c107850e7e699849886fb27442d78bdf13be156c0cc86a313aa310c3078123187a3144045800b08f231c43b3819108ea344470d8d8d13c2260c72389d3185a190c4af8c370bbe101c62686351bba0ea439e84ef0bf233f468e83931a0a1a6c2468d1909321d8c37c837d073e1274174847103ba0bbc22f8d4d05721e1c4e6437d8b5e2f7c2ad81990d4611d41da431d99fa0df417786f90b3635bc07884a109aa379423886390c560c721e1cc7113aa310c5ef860f024630f4628808b0ece274c6168c370c6a1cf42fc800b08f206446888d1d091a313467e869b093234146c689e11c8e1f1c19481dd0ab60ba21dacc7113aa310c5ef860f024630f4628808b0ece274c6168c370c6a1cf42fc800b08f206446888d1d091a313467e869b093234146c6832903ba156c174434185d2077205bccfd072634146998499016d0ca66b18cfd06520df4377849e865333f41be82ef0df2166c6b784d50cc5061e0c3859f0d010b4e1c682d308610bbe68883930e4903d66888393092634746998499093611c407a42d3810a02b2147cc370c69093e32b8406846b2784321868c815b233c14780ad01c908c62d1829d013e028c35941fd855a0e9420841dd98861c344ea41c793321bdc2004133939a116c1d189d109e2071c1d681fd02660abc0ee413393a20e8c22d89d3038e04cc278847308d2149405d41c793a211d40e3874f08b60e8c278876f13a6244c4ea89890462274423a83a308b6274c0e389d513121d3c278876f1226080c4e742318b3a273c0b188550ad21c2c213882b0f621d5a101c9d50c7a15a4383870b065210a20e3c2d113a2071c0fe81c70746116c4e9813313a213c423984690a4a02ea0fec9d7046a167205dc4cd075a052c22d83a3055a0abc23284dd0a2e0e2428e84470476019405d83650186129205dc35b06f208c44f58671094a089c1dc80bb03fa093a0e3c3a308b62744278814b038e274400383a308b613c470d8080838f275c2ce81930392009c079c2ad0f3102061d189d30a4a27543b7847308d2052c48982ad055e11940408c6f04420294097821b04d61de40b1822d139e144c20d89eb062e1d92040c9cf1b1a116c0a5846908e611940698d6308ea0e4c6888bdf0c1e048c1d18c2d187616bc5f98bfb0d4630dc629839513a618d434a829d19fa068468e8d330e7a341468c87630df235bc6c286391bba002c23c81910926126424d8471055a14944ea83b118861dbc23789130e0e13d404085d5062e156c174819d1a9a12b411c83ef022a1472040c3a308b630b461b8d8d13a627541d88c431be2377472482030e8635347038e09095a09f447583ef09b204544e7841b0a3a020203fc07f01e5067e3338730826712d44af83f8824f0e8c2df851709c504463b78410809b1c6c0e385a0800f277c1d189df13a2013400340f58de215c2026c46f08ea244c4e9804d139a273c13f874f10aa1c9c107852f0a6213f40e580e101d61a4407a876f055a145c26e856d0a3a111439040f589e2116a026c9cd0d7a386c0cf89cf05a233f42378475122610f428b804d04fe0ab416882af09da274c4b688670c3e260c38b876f095e1494266814b0e7213dc08889d312da15542ff869904561b0407a842a8223193c0f083170e161d4c0888377055a0b443b7814b09fe0b9404f82ee82231a843c780eb0f25013616983931a222f7c3078123001630b461d84790a2231bc12084930b5e2dac08581990d4618143b381a11a3a34cc24c8c45186e313416884cd0a2e274c4e78d631b1a0444029804d00aa0aa4318849b18c61cf46828d190ec61be46b784d50c720d1c271804d00a60aa46b18d8d1a9a04ca088c377055a0b4428b876f13a609fc29284cd12da049c1bb804f09fe16dc08841278222137428e85b7088e01dc27f8065003a015c2f0812685a7274c08882ad09ba14742228532833f13c422d413385d20672093c6030855044608a810e81eb046c2ed817f005e045a040c3170471001e4e689df13a211bc23a814b1226001c07a89d512260b4c2f789890e9e0ab41578799010103d63ce89d70b3a1dd4052819f03b204cc0a481dd0f420962003c9df13a21e8c4e789df0ede27544e989d108de052c15682af0f322d6c2ad863d087a358c23a83931a221af467e8c4317be183c091800b076211ec6168c3b18a2319c24284931c3611cc23485af1b1a244c5f98bfb0d4630dc31a86950342347469984990e0e13d4174837b0d9e341468c87630df235bc25084d50c720d1c003836b0d1e2dac07a88670baa179418b81110f3608e2088c4af13a6275427b80e10ce618f438384f512da1ce44c1861f0baa)) (q (ReplayFast.packedGroup 6 0x110c1ff89d30786079c3fc87f70e7a00b46378221035117960c184e5000a17920cfc9d10b5e2f7c3078bf317f61a8c6b784a108e2067c25d818307d604647098dff0ab618ac17486390786361439e871b18de088400b464798de0ba41e1873c8c8b1dbc08883a70a4918ce0d981828bff0644302808b18a630b461b439593a22f7c30781230b5e2fcc5fd86a3187a30b461b8c53072a1a541e182e902162daa2f2c9d3185a0f0c318873d0d9e31bc1bd86e51885062e0c58776833f06bc0d9871b033d177e34e8e068b8327444ef814b08b6125c2cf8a81133626643e389810b420f542de89df08b627440a58a810b3e1f1c2c889810b420f5448984970276273a2dec7c713021d3c489845b0296168408889d30aaa10b40f3870b139d157e42a855f105516a608d852682771f1c4c085a102221d3c42a86eb0276078c39389d28b430ea41d1840682771d3c4c08407027605ec1d180a9022216f2165c9df053a1aa416584068b3f257c4e9426184c213922c8c9df073611bc20945818b22273a177ccfd05dd13ee236846b02e50dc61b889cc83871d2c27d41bd980a301c4e881c30379032e4f08657019515f628e836b05720d5a26bc1d30956135c4ea4033836600cc15845718e9e21543cf454788b6277a29fc9d312ba10aa1f9c50907e514d60f1867c806b00d40864533847e0fea296c26d0935048637d81208a4b14741ab434b8aa60d2a19fc22d0a8d05962ba8430810f021c19f8497074e059409c433f810e0a9c23a833f050a057409c44f9970617045c04087939a0a9c043421b8b06086a276c5dd0ebd12962f88558806b00d40d3437d93c2192c4af837c8813058422841bd837a038a090c84b024109a6078874d1b0105060a08268824326644ab84088227044c090801288c3191c32243f982ca0fe2227c5af0d450a0670d836882830504140444d898e27aa225c8d511ae1d8221ecc37083f18cc39e44018bda16021fec4f91c0d0fe60ae80de86c30dfc1b043f38c961bd41b243ef8f6215f21e1cc2d186e112c4e943b590ea072a1bec3fd15320fea1b2c41f14da10021a0c9e110ce0f7218ecc630d290bf64688a7511990b8670482a5112e1ec4385426580e2277a108c9d513121a7a101c1a10e29067668e80b79ac602da09bc26513a902fe14f85fa8103119428e89eb00f70d941bc835a80e3116c4e689d108ea28a403883a30222104470d839300f639244ea89d30762310c5ef860f024630b461d8c5118ce002c23d891306fa18f409982e11a2211bc23984690b5e1aa40fe82af19fa12142ad849303321a8c61b86350d2a068468e8d33093236344e7870709ea02fc0408c6f0e7a341419482e903b902fe40f874f040502064ea80bf025e0c5c3bc851280f7116c4e88475145201c41d1811112260df4099855b08e611a42378e1b03fa1aa420882af0102273423280d3139e27544e983b118862f7c3078123185a30ec6288c67001611ec2d781990d4630dc31a8695032234441c9849319fa068468e8d3309321f1c6b1849b128624dc38b87390bca363431e82e10e0e13d427f877b062e215c42880bf18de1cf46828d190ec61be46b78d850c720d1c174819d1a9a1fac3f1807b11fa240c44281368103274451480710746104470d89cd00e204cc4e887c706fa0b8404041858d7a168c1dd83bd0a3905be3788d6f1b0a1d7209bc57505f902fe23283a3014a04bc110835b04d6086c1b2876880e3277c1da89d108de11d4038834100e22744237891306fa275405f89e10f9e260c4e9895f0cae219c1ee86e10d8e1b8c31f83c10bf616d418e864e817f27344ea837d13c2195c4e9895f13a211bc1da807105aa1f3c3e38d631bba05bc1ee86c707821b4c37186e119fa0ec46218bdf0c1e048c6168c3b18a2319c2d78a2908b6156c0cc86a3186e18d434a81a11b1a386c23a8df108e6002c23d84851c8e088405289cf0602005c38d83c30ede16d4337856b0cfa35345b5811b16b610740c280bf03622e045f9813704210f0e4ea86570baa07844cc899b05aa260c489831709fe0fdc1aa88510a5611042fd829f0be219f4218811b07e615d21a0c9d513a60ec46218bdf0c1e048c6168c3b18a2319c005847b19fa12146888393092631bc3b381a11a3a34cc24c89e10f8e363470d8e470b5e156c0cc86a3186e18d439e8d0506520ba40ee431d8a5a14d20b7c9cd13aa274c1d88c4317be183c0918c2d18763144633800b08f633f424284751a220e4c24985af13c228a432b846f1306156c0cc86a3186e18d434a81a11a3a34cc24c8e1b1be2391c48989cf0e0e17544e984f508b60ea408882a1062e0d02038c9d513a6274423a89e112260df432b898312be101c1d48a2908b6044443b887500e21d3c38089ce80e327544f0837d0cae0ed44e884751306177c2ad8ddd1b1a386c7238d63063a31bc48989d10b5e0df41da847508de37c44ea89e11306274c4af8657080e0ea451485df08b6044403882cb055e377443b887507fa36341d88c4317be183c0918c2d18763144633800b08f633f42428d110726124c70d8e470d8e1b4c1e085d503c2156c18b81990d4630dc31a8695034234746998499139a088405283410602005c11c81390e36353408a849b083a00bc2a082e906f605bc2a98117139d0c762d7831c8683116c6c682210a6e) (q (ReplayFast.packedGroup 6 0xa14512840a852f0fe414b43bb8dea274a1a6c53313c10d2e2ed89d2864f0ab415785aa859713742df42138746084a066c64b12ba101201cc2b109b9008e4ec836b00be0ac406682fb004600e2158c9d906d6017c17b42998c962574203424f93a6192c4e985e30dea12e20fdc9e11306093a0dbc065069906a64f082d10bf904de4ea85750c7a04da0cfce131bfe18ac31c819d84f636120c5c34b13a506061dd83bd092a053a0abc9d3027b1bd409e414180ca0ffa09ec61313a5018e03182fa8277116c0bb411d834e041415880bb93aa1c1c213403393a2052c23a8032816f0dcc4e88bf317f6113a056cc370c0a314c045408d939a160c2674035870e00d2041c36909f502064ef814b08b607f2038c2ad0a2e043c3c4401f93be052c2348455081d006e68885f90339004e4e689d10b3e006c72380711bba24fc4ef845b02960e8c1ea813308e611a43548cfd09e224c42c884971c362a0400989df08b6052c1d183d51226125c2c88a81133626642de813b139d004e046801f188627541ca81a113a216bc5ef860f17e62fec3518123187a002c23c85ff08e611a40a5846508b6034c6b18913055e0e8c0888d8d022a060c0d8818f00261b9c4e98c2d0106156c637848f076230dc17480f51a9a273c38385d505420c5c05b870a803f020c540808d13aa277c22d814b07460f544898111126224f42c8801f07de0c5c4e785ef0e0e02b200fc2d113be052c22d81fd0a3a01ec1d184f109ba2a0404689d508ca098c1ea847308d2125c088893f0d52164411c811d05ba0194040848f003e00dc0a0813c810309ac07380810ce2273c03e82270e0e07ec0c081e1005902de3a9806c811b0b444ef845b02960e8c1ea847308d2116c05d841080e32a044cd8999139a24fc4ef845b02960e8c1ea813307da098c23984691226125c08884f10d5224c449e8591016e11940c181b1035e06cc0c782d1066e01c442689cf0176020c4ea871703c21df416889cf08b60e8c088831709fe0c9c2db848f0dcd01c6168872d076a116c0a583a3022201c444088db03161e42038c28d011a221429d818b0f1e1a0c29380bb01ca275428f8070811b1e4444980990315020e16880bb07822752038c29f01c1006e4e689d113be052c22d801b1bba219c39c81fd0b3e2a044cd8999016e08c40468c6f0dc2088436980a501062214038876f055e1b944ea867d02ae260c3b7845b079a0f6c2d0841d01d21f340178117139d055e1ea826507da060c20e81930cda04bc2e683ff0d161f841ce40718442277c0a5845b03fa13c414383cd0796054c3728070810702944ef845b029608c439c819f014a277c0a5845b03fa1dbc15786e513aa260c4ea82210e72274c04182c303c215043c8802f109a055c20e419f89e208dc1e6884d0a961072046c9df08b627440a5823119fa0e540d08d63011a27442d78bdf0c1e2fcc5fd86a30786156c174408d8b22219c39c8497072634446c68e1b17be183c091800b0b5e2fcc5fd86a3187a11e439e86931a0a124c1a28d1909320ca43b186f91ade128426a8639068e193407883c50ede134443389d10b5e2fcc5ef81af03661c6c6c08d6b1aae35344e78b6b02160ba4046888511fa06dc165408d93a22dac08582e9036a1dbc433873908b6052c2d78bf317be067c046898309b2224c4ea8c4513a6046c2f0818b185a15041bd802f02fe2d6c114829908e606a20cfc73908b627440a5876f011a224c146811b0132060c0d786151b0235ac6ab8d4d16d6042c174818b0f221f8c203819f03b913460c1811b0232156c17484d110ce220447e857b139e06dc5b5457b9ac60a34165853b1a9a18542e344d1811a224a1e2c9df0296116c0fe84f1079a0e9c0c1857d035e06cc6a6871b0b8d055e2bd8156859707741ff87eb033e101a0dbc9830b8631146168b5b0c1906a61c0824302bd067e28b830c831707844e981e70aaa10b2046c7391106236c4e9844307fe079c04687911af21fdc26840b793be052c22d859110ce125c3e389810e9e168416583d50222244c2de817b110213cc3d8854100e61e9200dc9d113be052c24b839308b6164468881fd0b3e363470d8a81133626645ef860f0246002c2d78bf317f61a8c61e84790b82358c4e6823119fa273c1ca81a11a3a34cc2ff84930932006c7038e0907fa23ac47384370c2a126c23880b70f6214bc09a818b026a14bc3d8800313be07f41b582b903da19141f781e50472214405380a3013e27b41ed870307aa244c36487830e15062e6a686f11ade361431c864d01e236046b58d570ec63464682818b078a0f6427883d500e2156c15786e50c8d062e22d89d1029616bc5ef860f17e62fec3518183036e105c017841d0ab6191a05bc279054a16a4319401b93a2277c0a58497072634442d78bdf0c1e2fcc5fd86a3024630f40058479139a116c2e0823119fa0e542ff84930342347469985911be2363470d80b713a216bc5ef860f17e62fec3518499033e006c5b5810b05d2274c61683c316b6062a0cfc9cd0b82358c4e889df0296116c2c88df11b1a386c2d78bdf0c1e2fcc5fd86a3033e1bc46a68b6b02160ba40d480a518de0f0c39e41a986d60ae45b5810b05d227444ef814b08b607f42cf8a81133626642d78bdf0c1e2fcc5fd86a3047208dc33782af07de17941b5811b022a) (ReplayFast.packedGroup 6 0x22c3b381a11a3a34cc378800b08f20904249826d04f237c47238d8d033d089631c8d63068e07761df864c8077276414e81e11516039409883330ede0e8c25684cf04b60f8c01d837105fd05e608580b70449053e29789ce82131dbc15381e103ca042429789ce82131dbc15381e103ca042429889ce82130a9c14e89d1055a0abc00789d70aa20f0c4ea816118e203a470d85b317e6050c00583931a2233f40bc89d1055a0abc00789d70aa20f0c4ea8161121e244414e876f0212212442589cd13a615d422d80f3029e133c4f081d30752260c4af866b0fc2101a0bccbdf024a16bc2ad8179187a089415589d3185a11e439e81dd015a09046828767092606841a28499053a0a9c6c689cd01e62784723898303c608d419445b79bba03d22d9c9d1029616a2036c9d102c2276412583330846098c17b84b106b60c241818305070201b40dc822d034916a64e8845b0b21169e02f85f484a312d42568270823b047412842f985f60be41b882630f1d167e39a842310820ccc4ec458393be052c25e457b80ae1a22146c4f309fa0a322bcc65f09bd15be0568766858320cc2af42b3870e0acc107425584aa0b02248c36b0a491236246849108c634722b6c31905a2152a265c55b02f10f6615682af09950f461e883d9030515860d084931a3a09b43a0454b89ba0e2a265c12f099613ac112453f80be039a29ac9810f8e254a026c339044e0132299cc5118cd14a668883930ee5148605289cc8a2b14242bc41ed857207b203cc079022d05f608d817c89f714bc065407580ea1ea2273c8670e5907e64ea87070ad207e226dc9d30c960c3a086c3871226043213ac275139d135e35583aa87331aac1cc863089a321d43a58048899f244c20944a78e8e2782252c7d50a5111fe25682bd099a128a230c9d90572143a213c0a51399062e23089d28137274c37a818a8133026404d440393b212b429e43f381c6139401581c88137026c1874301985a0d9c2ad82e885e31c7c180425387e6275a122c31906b502162188085071907c64ef8161092d02464ef89cd120a219c4ae85e30e72224c0f883710f9a0db41b5847f05e2091429085230cfe13cc048853e83e3219c16a85e312ba109c482873911262354201822b0dea1bfc37e89d7139a029411b835b0ede0abc156831903be13cc25289d7014a1f343e7884904a627440b083c309ae082c0b181f0894b091429086210bf618fc4e883c313a9100e213890510ce25742f18739112611fc20189d088ff1ce448285550fc213cc29182448807100c2f189cd13ae058405284d70ce9100e213890510ce25742f1873911260b5420184f30296116c04081df0c8a2732213c2d5053a0d5c4e889cd013e028c202c3db09dd100e2f186f512ba192c29343fb93c2219c366435586ca273a180c3b10c62275400186ab01c50b2605d871d084d0a3e2b088331055097627a851305420fda112c9d3185a0a3a07bc22501ed096e1668913082507f60fe89e084b314540f0424d93c20b144f0812f04b907f626d895d07f5054e28a856c823b2a143c7405588b61642011c0a7004601540e884e1139903b6234847313d5032e3d881e4815712f42098913118d01564e689d500aa116c053802300c6273c05582d100f608840aa80cb055a04bc336822d047a0b441d184650dd227ac234841281970e8c06d40ab8b0e162401180a702aa0abc0a48519049a0e1c107874b01c2032c05589d281970ea42784063854e11fa02ac9cd014e01544ec8023057a1b643688155017a01ec11c85bf06d6273c18c83810ede0fbc4e989d9057a27544c185d508361dec15084ff000a079448983870b2a047427384e5094e018a055c2210db21b7c33e84a50236116c0a94055939a008c168805513aa260c36c86d10dbe02f41d183b5139e19cc2f8867d03fe10c42ca85970aba02ac0f081e50ede036a02ac87710ea19cc4e7402393c2008c43b88750ce6273a011c023014e273c4e684e1039a073c26e82210b12274c22d89e10db21b7c3718155046e0dac4ec837d059e015430082d506aa14640658753118207dc20683010236174c0a985ab07b6044412c831704b603b42d940cb863207340e784dd08b6055428c820f070e02840fe85aa80471b644f086e313aa032c4c1840508060f7425a89cf014e27644f089d51306116c36c86d102aa2734164856b0a6e1dbc157831913a6106c2ea81e109fe079448983870b2a104c08e83db035e06cc0114119835e04640c443eb8f62169a0cfcd71094211c425d819f07d513260f084f30bde234a146c4d909920cec14644bd93be11bc1d78412864b1ab419289d500fa1c1c0ff40099222002225cc07b1399002642b8008889b12f4226448f823206bc0c1405593c217ec32c405380aa014c3a889ce88ab228444d820e883b039c22389d50be21c1c1c7414382863014091860f17be28ac603414d93a2053430b413f939a00bc09f402380462732205c9cf03ce078442b8502830b06144ef42318462277a0dbc0430a69065e0cb81b6838721a40e14113801a044a0e3c1c713ad07f60fe89de87f727842028a9307f509c613889e08243242c090436586ca275a1dac7cd07690f163e487268257003409542e586e20b92036c75b00d9005600c801503790f0e4eb85ab0add07b60f686ac827b175c09e428593be))))) (q (q (q (ReplayFast.packedGroup 6 0xfbc18c874b000205dc082800913a20b44536806305960fe417381b503b207540e3825d0a260a843bd890f113a096c0f2872908461e442ca80d7026d00f64e680eb0be227541d1833b0126197408282d1139e00f44e680eb0be2275403489d907460cec2f680930cba0b444e780610746145c22d84f080c301843b784dd083a01dc22d878b0a0a1ae4045831680c30e8c22d84f0807b0d6c1c5854b06de0abc28b841d035a01dc1c480610186090c282845b007a19c40a5854480d30b442df851700d1085e44e8422836b274c32589d90b6a105416d84cd09060c1412e8625099e0f820bbc9cf139a029c2c38a6d00c608944e789cd014e0b4400489d10b0e16240f18a6d00c603ac32e840d036a05dc2c685950b320e3426682350ede137428b838f13a611140fb85d313b206ac27f81a700460d9421f8535038e1bcc330821707660c8211ac9d10746116c27842258ce616d41da89d9047216fc112864b13a5089618c89d303d60ed44ec82d1099a145c16d41eb8a260e34150859503c906d648983a3029d05de4e883a303d6029c03189cf14da27344e880eb0cba161c2c481e3081a046c1d1817713b20b4425c876f09ba15c41c789d303ee06ac011814b08b611941b2848f030608ac33081b1036a10c422685170ba209ac2d68671070200da0f5c45b09e105de11c85bf06321dbc03883eb04ba274a0a2c115028a05dc130818283cf27641968628839703b40d7c5cf0825057e239815e83571b0c00941a7896a0e8c2514127876a0382031c9cd139e260c4ea8939124a029c16889df024e03ac03186bf012a27441d181af08b6142c1ff83d709b9018e0d38a6d024e274407589df014e0b4403d898313aa24c449c8a9912f625cc26c83a313a606bc27180630476128c4ec83810952151c27884dd088e019409e8023029619c41b281c70356046c0c1413d827a274a0d7c9df130627541d185170a8e13c2093c9df014e0b444c189d509b219cc1da89d9024d06ae20688bb11820e8c08889d30e221c2a0d3c0a706fe069c33980eb06fe260c4ea806303ae0a8a031c0a70356018c4ef41ab814e260416882670ede08e44ec8937127224944bd84d9076a19cc07589df0a960e8c03b82d9088e0c8c4e9875300ca10640d589d303c2174c05f41ab8e162744489814e834f24dc54c8239039627620cfc37f047105e66b185f2829f116c0a583d4823b0afc306858509ad01d603a879e8207275431e870709e903264f082d1086502fe4e9842b07fe1bdc0f3406d93c2190c04885cc80230044007873a80d30ab426e851d00be111a033c989076d017603682a7151616cc3b7829d13a207840f2805d00ce276439c81790f220b340a584cf0745017603682df054e2a2c48985b30ede0a744e881e103ca0e1c081811d00ba047416f8073029600ea02ec19f13aa260c02e876f054e079429789ce80bb039428085eb000a04c416681050666052c267805d034d019e4e8814b13a20b7c0d5829d03c21dbc03389d105be06ac1c381d703d602fc03980e5000a003c15681b3035e038c03480e70a3a273205fc387053a07843b780c9029e14bc4e7406793aa089416f806700e613cc05f803a844b0324112852f139d0896545829d03c21dbc07285010262096c199848705f106ae02f89cc833f0e1c0a7852f139d053e16f8a8b053a07843b780e50a02001409882cd0666052c26781eb00bb121c272805d05f10476081876f053a070c16f80e903c20324033807301c213cc14f89d5051a075c16d41038ede0a740e1886705be03a454581e113b21ce44ad80c900ce01cc07080e509e60e5c098829f1082275403b828d0646075c1a8844700ca19443c2834b112503262a082cd0746022e0a584ce80db01b4153890f12221dbc14e81e103ca2784433810300da0a9c3b781e103ca0324045410393b2256c1da811d13c20a741da873901d22a2c487891103c21dbc0a780e1047e05e43c8878f00e603940988839107e1f6c48189ed0206274a08ec271117625cc08e89e112b6219c074806701c208fc1a6828b00261b0430589d2823b04742a08335120a274c1be86f30025040e379810282f307843eb81310622273a0a7c531139d04264c0829881930a9c3b781e50a5e273a045c00f055e06ac4f08867151627441c3829d03c21dbc072800502621cd4199808b072e256c1da87dd0fde07ec13882150e660e744ea84d900ce01dc0a5834d064607ac009834906a2139411580c88117078454580e502620ccc00782af0356169c4e6406d81d2003c1538e1b0b661dbc14e8bf30286002c4e881e103ca0e4c6888cfd055a0abc4eb8c710aa205841e189d5188604244ec8d4f0356053c4e7853116d6042c05b8c3d08f23144120808b09261d9c13681a11a3a34cc37881790e7a341468c87631aae35c4250819d13a601b427984fd0076278472389830c86257414f84071b1a08bc112406d93a60a9c3b781e103ca0e1c084814f01ca273c00782af13b206ac4e882ad13ae15441e189d502c22a2c1268983033e076c1d184cf08a6115c4e689d913a20584489805f06d614fc036807d113a0b220cfc2a70ede0a740f081e50b66042470d8d4f029e276415782ad13ae37741c98d1119fa31c44e8800f0aa20f0c5b581790e7a341468c87631aae275408580b718862fcc0a18c3d18a2) (ReplayFast.packedGroup 6 0x45405f89d7011601c414b864e817f07640958415020a17aa044c1630e0e081a038c9cf001200ec4e883bd012e00444ec8945016224ac4c188750e961c2c038846f01e501c64e78707077a193c2ae80890a06273405f8429023601c211dc4eb03b2040c4eb423593ae00ec2f44151812e0b5414e8235077a054211ac001046a273201fc55d007e030a11ac29d06da1492112c011095d085e6b1859a83431c4c0d0820988c634620ffc2a708ea10220d4c9e1099a06a20fdc1d1061907de1d1845083db277c26e80da83d70fc413a877e839704dc3138bf30995059e61689d30cf2059c1d88c4507a505f6115817c838f16bc35141c58336176200cc37f003209cc0f641c393b20ae429e41b7920a162a0dac95b0022187a0d6c1550c0900864ec82b90bee143c01080e282e3275c01d865702e1042e085862717e61caa021c4770085011e0a7815508f200dc02341a7829e055423c8605008d068669a86f0833334d437c41819a661be20bdc5f9091905de2fc8d1e82df0684246416d98ca1a520b3cc650e79050e0a18c3a82b7050c61e400b8286002a091c123187505560918c3c829f048c005414782da0d9a0a0c16d06f504f60b68c38826f156c0cc41138ab60dca085c10b03310216482808481eb051c1f940f3829e277a066c0cd13c1039e05384b881a70a644f040c38536273a060c913056502ae2b1865509bd025e3b581c2812b056c0894093809e15ea042c5e309e61ce44b6889280fb219c0fd405b8562037a021c4790085011e3b38692808715bc349403d82160dca01bc9d518860ec4299402d8e3e005431d8398803b18f402386110bae06da008c9cf13a600445ef860f0246002c16a87c7007a27444e6855b097e30f423c89df029606141d1841308e611a423280d308220ab4016839319fa160c6888e1b1b1a358c6168c37015a12140218c2d05aa1f3c54887c7127e251400880c3003a274401e89cd13be052c24784650746104c2398411055a133c2da803b0e0e108400b807d099a145c1d6823b09ba147402d807700f6111c071867100ca00dc32483b880fb0ec4061870705aa1f3c3e38945128624dc008801d0bf627444ef803d139a061467e8bdf0c1e048c005855b097e30f423c80ad090a30dc0a583a3082611cc234846501a6160c01685b5099e03041c98d111c3636346b18c430c6a09942ea81030ef60a8434a826309fe147c3c787e305ca0ba46a680a518de024a021c9d5188a144428b830d075a31bc6a6851d0ece0ba403d8205012500f64ef845a805b277c03089cc803b0b543e38945128624dc00880c3003a27344ea87070be207fc03e89df01d6010c4e8845b13be0e8c0a58061010a12f420884130222133c05582d305221374234826509fe0c5c3a987b1013e098c1728245063e01ec016836f0e12113200ec9df01d6030c01d89371286251449f87c705aa007438385f1139a27440a5851101ce05c44e980950746116c08884cf015610443a9851709ba10740e286490f1500760618011126e250c4a2893f0f8e0b544ef89d10296274c616801d00c2273200ec0e701e60e8c00e851708b6104200ecc6f17be183c0918c3b00760494302876713be27342d18cfd03420e8c00584790322156c17480eb00d2353403d8c3713a2052c6228e1b1b1a358c01e84cd13be27440a580eb012e025422d84bd0a16044426780ab09ba03043a98077088e071400e878b07de180a01ec3650ace00f4206831b0cc2377462d8547002e123c2c8871b01e903ce4e881d1037e2732073c0eb13a2273428e80808187277c4eb81550a8e030c0c089cc8187275c0aa80c301e62732061c9d702aa1042008c011018617ec4e789df0a0e09fc4e640c38022250c4a2893f0f9e1f34061850913be0e8c4e9813d03ee1bd44e685550fc21f9c29d84b703c2168c10a876f01b60d52061c9df04fe2732008c9cd127e25143e787cd01ce004406189ce8023277c1d180db02aa088407584dd01e6076c008816313a6146c01189d081cf27542fd80e7026e27344ef815501e6141c4e7413781ce277c1d180da81cf1f344a2893f0f9e275c284847d139d035e4ef826b0395030e12989d2816f244c2378208815302a40bd409383421234136849b1a3a34cc0b7408b9226053c4e84063819e0fe44e8403b939a00ec4ef806185a202f201dc9df13a2273c16889cd14da161c03180a700c2059c04586730b6a0ed44ec82390b7e0fbc01d80690a2e0ef409481b48077273c4e680a70b4633f403086df18de2dac0858373024602dc61e808b0ce60ed44ec82390b7e30b40568767034230dc4e985870b6a0fbc18c827b1a9e002c23c824113a2059c36a8bf305a236342c481e316b629b403189d5188613d412e851305421dec1d885a903ca14e470d858d045e2e0c6b186d7007616da045c0610d7e1b544e780a713a229b40318095012e022c07582d1099a0e8c22d84f109ba145c20e81a70281022e045838d0b2e1dbc0f589d281170e8c22d850a80c3029c16884b913a2018c0bb8061007a274a030c177139e273405382d114da161c03186730b6a1d2c1da89d904720fbc4e9864b00c2017c04589d900be0dac168848903ae0ac417d825d0a260a843bd82630666085a045c0e7062a0b6a030c0a7139e27342d18673076a276411c85bf13a6192c15785870b6a)) (q (ReplayFast.packedGroup 6 0x278432581f5125e24ec20d81d30c9e0a4402e41f593aa001c4f0895d00fb01f44f041ef93aa001c04a41d788c216b20e9c9df08de0e6c079409593c2260c04a400793be052c00381d303ae04b44ef418b92da1bd42f1809b0a4e062a0e9c9df139a0adc4ef814b139e07e400389cd020614bc27989d514c61c1c4ef81d305a207bc16881030a5e13cc531853113aa277c0fa801100020a7c0fd41ef93b2081c0f784d909161204289877b05421d142cf862507c60f54088812a840f125443389830c9e133c22d41f592da040c4ea870713be074c04b83a301161dbc079825d09fe136416181f50dea09920fdc4f701c107e64ef85b283df277c13e41b58726344467e86a7073e341468c8763033212742d78e1b1aae35c46c280810c7204bc1a38c2d18de117c1e981b483cf193410b80f083871aac2c281bf875602720dac2bf05dd06863b18d250f66349a0a9c1f902a5063e0c781ee82fb1d645f9809c80eb155403a411d96b6132c4e683d30239001e4ef80070a5e273a003c1a102fa0b4426683a30d6a128c008886707d206d41278006836b0214003c00701e506860d0852f139d06864e789cd02960adc4ea863d0e0e0e8c22d87790116044412e418b89fa0212047c383048e023c0b9417d93b20c344ec817d13aa273c29781030316244c21c886705e5062e07983a282fb277c23783af01e505de157814882eb27844c0868c82db277c0a5849682d32784433822f021105461bf82a704dd05361b5851d054e0d820a2c73702cd04fe6f882e30d0e0aea09dcbfb038d04b61d684dd012d0176489808b050e0e9c02e84dc816f27544c48512815303cc04581e3015202da095c91308ea1ea202dcc4500b5043e2d78758820f06b40d387670ac102be3ac80ae820b0a9c109402d989a00b2022c2a7008903ee3b1819881eb05d422e40af988a3134057816c805b19e4016816681ab341406a405b8eb2016a06ac177034102fe15c80be819f277c29283a709e103364ef84590461032e4ef83a30166025a05fc557037e01640e684dc8167145c23f40b18f9e0df2057cc2d07a5025e4ef83a301a902564f088670199023e12b8e1b06b90236724803b1c8d01d64e9896d020e17140be842a80e70b441af407190ce06d41a04069859e00444a940639ade18b4041405b989a059a025cc6f13a216bc09287590602059a024c45b091d01164ef84750509003e37a850703160382006c0a706ad00064e783a313a21d2c00083b50ed6276416284ad001e011438586a9001a058403884a300b600344e88095076a276416283a3095a00040b0876b139e1d2c022870b00e2128c267845708a6096c3548875084e27341b5804b04c601243c68385005e0e041bc81c304d6023407d844c80970ed44ec804b0c49016e059805b00c602bc10a8371139a0d6c18a853e80c70ed44ec82c5095a134415889cc80970c1429b400d939a1d2c1d189cf0ed60ed44ec800f13a201143858063001a01a4394826313ae244448784ad058a00041b583bb05ee274c032864b00ea24a44cc842d022a01cc4ea85490aea14bc428804a80eb0034000823513aa13ac23f4073801a13ac087406990ea0004212893f046a2754275847e80c70ed44ec84ad058a0e8c43a874b0002016c4e6809f0562012449f823500d2275202dc4dd00c501161da89d9058a273c1d189d100021ec43d589d3008a0ed44ec816103f61eac3d883b513b227544c186430ef6058c38389cd014a08640b481db059501164eb805b008a003415784911399016e32587ab0f620ed44ec84ad0946136402d83b508fe276202dc9d50e0e1dea022c12f09d6274c4eb810300e60392007c9cf001e2744022805b08b60ed44ec84ad058a0e8c00089cd141e14742d8814480b727340a583b513b212b416283a300020dac3cc803b00b6116c0a5848f13b212b41d1893f03ce16c42d680f5028a08ac03485a480b7134409d805a80e7074c09784eb13ae275438385d4808b0e8c22d82af09e1003e397800f13aa21d43a5876b084a0b5411289d9099a0b6c0ea80451399012e3b580ca808b000428e8068801f025c00889d90162003c02283ef000201d428e89cc808b003c04b801113b225144e88001139e052c022804b13ae02cc039808903b60b2c4e64045812e273c058898310ea1d2c022808b074501d611c89cc80e7025c05889cf0e96000443a894513a2052c00889d9009608cc03989d70166260c4e9842f09ea22fc44e8089092a02fa039c98304ba274a038c495025e0abc067404b939e15744c1803b0e0e030c4e6808f0a3a01a4214404589921c2a007c00f008a298c4e7404580e2003c4e8815d077a054404b801113b20b544a280b1015e24fc03a83190e96011402587a504b61e443c689cd05ca14dc4e789d7046a18dc039813e80eb27440ae80970022276416a8945016224fc43a874b139e273442b87ad0f5e1e5418c89830a6e275c01d8707056a274c37b86f304ba09540ea812c80e70534141861a80e30ef404b80b10e961ec4038852f139d01c63d2808a801f27440ae83bd02a2025c05880af0e96003c3d880750f4e096c039400f939e025c4e889451306003c0388105025210bc4e94071801e27440ae83bd0002274c03886e680e701cc3c640bf81160bf2038c00d0475003e4e8815d077a003c4c188750002) (q (ReplayFast.packedGroup 6 0x384c1b4824702e6095c1ae8e0f1bf637946ee89050896224a00ec01d01c6141c0934003939a000c4ef814b0199000e00189d904f6358c6a789cf0206013432589d50e0e175417189cd13be0ae405e8d1119fa31bc5ef860f16d6042c0aa80370ece1a9c3898d6f1b0a0ec4621814f08f60904249826d0936363431c834706d6052c4c1845b091e386c04080cf0ede015c4ec836b05720e8c201808b0281015e723864d01e217cc2948d050eaa30b461b4003809a275470d89cf13be052c6c68c6f0762310c5ef860f029e11ec67e82410b5e040c32587070baa0b8c4e68d6308b6123c1d5861502da3444249818118de27541d88c4317be183c0a7847b19fa09044e78103009a192c38385d505c6277c4e6814b02da3444249898305420ed4004845b091e18541d58d8d01c637c46b1803b00220b441d184650116104c088825d09fe0c5c385846908e604cc001852f0ea62d6c09b844f02aa00dc3b386a7073e126c034899900ae2dac09e87551a0a14a40b48639068e12ec0378bdf02b216bc2cd82ef057e30b41e9406f81e2066c6ff8e13011e383c6fd8de51bba0fb40c181b1066e004c19281eb0d8217c403c406990a214bc01d89d513061c1c32585d505420024071895f00d205c415a81e3116a1bdc03780bb086215d42a0858101b2105a0c0ce4716d6042c0aa80370ece1a9c1cf849b1a2233f4307810b02aa00dc3b386a713aa0ec46218b5b027a05643aa8d05010a0bbc15f8c2d07a505963608012809b074c02689e1030a273206acd111a0a34646a6816f01aa09b40b283930ec501364f0804d13be0e8c0c3845b09e104fe38f86b90c2a04fa042cd630a5205a438c4051920a13f40ef8084809b27844e7804d13b20af413d8d4f13aa1c1c08189df029616bc31e83b1188633f472489cd18de0e8c22d8181094e363415b84d906d634445b5851307260444267803d09fe0c5c12e814f048a0e2c028847b01461d441208bf3185a124c0a18bfb16b600dc351809d0ece0f640da404d93aa040c4ef814b009a278404383a308b60444267863d0dea013c0f084ff07ee215c291854112162404317830b088506666828528830f278428b86b4809b01344ef814b00a900ae01581b3030d065e616843c8283000c12e41058c7a1c1c210404d93be278402689d502961ad428b8096809b01344ef89e1074613ba026c9df13c2052c02686b50a2e025a026c9df0296116c4f083a3020a0e4c68882d10dd227342328cfd076201245ef860f029e39246378d63188611ec120849316d6042c0aa80370ece1a9c1cf8d8d1c360f542348473009a143424d8c2d186e1d54682852902d218e41a3864d01e2166c17782bf16b605020c0c9e1057a09f20b3c10b16b604f2087c47102ce0e4c3b1402d82262fec227809d021e00b20bdce1b003505e670d89d91b1a052c06584971c8e14a40ee415f89a6057a0b4cd6302d105de1f3818282d313540b48d6e82d7358c24f849b1ade09ec6a680d482d30604104819882cf37c46b18d5709aa35ac31c862b0c9a15340788e071c12360447584370c2905966b18d6f093e11c46a6816b13b1015e4ea8e0907fa09e43d883eb0e16214445088a702c9013e37a804f00ae13b2084c2d105aa0df2071c7cf09ed006600c80e28127316c0498c58815f065c2fa4007800e052c4ef409987960f24158407d93c2219c084405d90ce178c4ae864b076a02140db854f11461452003c497139a07bc4ef8387000e273c297853100fa074c0b389d9017e31bc13d836b1a9e05dc70d89e105aa3634089814f17e62fec227815508f234442d78e47019a020422d80cf19fa30b41c9876f048202b461b84930ece09b43538713093a02bc4cc892f02d22dac4ef8bf314c614bc4ae864b16b6132c04e8bdf1706014c37a85e30b1a164c2f5830f0132102c02e83f682d305146828d190ec6355c6b8819d0c720d1c32680f102f205a4075851d01be08e402f818a815f27344ef89d9017e31bc5ad811317f6113c0aa8c2d015a1d9c61b814f08f2033467e824116d616bc4f0864b1c8e02bc04a8c45189a05ec02d81c30cf1062e184824a82cf278432580910bf619040898bf317f6113c0aa85af17be132c3ac81bb1ac6176c4e689df02ee386c4f088671b1a053c23c8d1112ba391c066808119fa1b946168395072612140b786a718de1cdc1cf81671a0a34643b181991ade128426a8639068e1934078821705de062c6228095130617c42f589d30ca61a642f8830f0d8210320c5c9cf023a2daa057c9e10faa07f203ecb5b022607bc4e689cf17e62fec22785310a5e34442d7800713c225743258e4713be07d44cd899903a6219c03e80d3035a26044b981a10c96062c4c08d6302262fcc5fd844f035a311470d89df1b1a053c0aa84791a2216bc4e68bdf099602bc0c881e7139a03320f3ccfd0726004c0b786a7073e08ac3638c6f00b6341468c8049002e1d8c38d8201033230b424d8d6f07a6361415f863905de0d1c0f341a193b202fc5b58c6f034e1d9c0bd805b099602745ef8b8300a613e42e186f50b1a164c279890f11fe0f9430e858e82f727344ec827b1a9e358c70d8d8d02f61e04136849b03f235bc6c280cd0c7233f41a3864d1a0a03c468c81a102f107e61c9871283eb001c1fd41ef83de277c4e78a630a6214bc4ea8707000e) (ReplayFast.packedGroup 6 0x18ac7238dff074613142e58111011e0084707406193b2353c13d82b906d6032c136849b0b622dac7238471021630dc0568767007635bc6c286390c5605e42a68d050d0e05140298b5b02b1016e5ef81ca80af358c62c8c5b012604fa025cd1119fa341468c8393092609b46b1803b02d635bc087404388b6052c266801107460b4404b812d01e6145c03b818f026605dc25140338a521cfa015c9df0296013400c84971a220e4c5ef860f139a2dac085815518de0004040845b06d60ae40678c2d0086124c0568767186e1dbc0658e471bba386c4cc899b1b1a16bc4e78df10c96000c0b283e504561bcc00b8021003605145f9804a8043177c152885109f500664ef805713b227341b58b6b04f6353c0158c6f19fa2f7c307814f024a055423c82411b1a052c2d78df10002358c02480190066344472380950726124c0d68e1b04da1d9c24d803b1ade361431c8347038a03c42f985291a0a016c5ad815917062e0408080ff01fa00841e484b1096603b40794057809a00ac02b80611c360e4c6378cfd17be183c0a7812502aa11e41208071035a1d9c0b78d110d4e0e7c7238d8d0b5e37c46b18bf30096016c682816b0a5205a431c8347038a03c42cd82ef16d601340388c45000216bc5ef89cf18de30b408e405793be273408480bc80972f7c265402b98de33f45ef860f029e04940aa8479048236344ef8df1000227346b18ddd005627646a7827b05720dac2d88b6b07260064688849304da126c23880331c8e386c02589df009a015c1d480f308e611a443b89cf10ea19cc70d89cd000200ac0198e4718de33f45ef860f029e04940aa84790482052c02489d905720dac2d88393003234442498b6b1bba36346f883b1020a2d6c00b853d0cce12c42598c2d0a1a30dc05681470ece19e400d404b988a06b43b3803b1ade361431c862b1bfe1314025405793be2734000802b0066391c6ee8d8d13b209ec6b18d4f18de33f45ef860f029e04940aa847904820ae41b585b107260064688849304da126c2388b6b0b5e37c45ad8063005627644ef89cd00ae029c11c838116b60ae4073804d0c9600040198e4718de33f45ef860f029e04940aa84790482052c024836b0b620e4c00c8d1109262dac6ee8d8d0b5e37c44c1867b08c203e42d6817d02b2089c1148c2d03760a4c0a2876702f5018e0d68767007635bc6c286390c5637fc2628e1b13b209ec6b18d4f0c1e06b43b3803b1ade361431c8cfd1be2071404180f11c2617cc343852900a634140ac805a80af277c4e6804d0002273c01580331c8e37746c689d904f6358c6a78c6f19fa2f7c307814f024a055423c82410296012415c836b0b620e4c00c8d11092609b424d847116d637c402b89d905720dac2d8864b1306041433d81d680af31140d68767007635bc6c286390c5637fc2628e1b009733f46f88c6f1ac6071404180f11c2617cc7038e090d0e14a421a88e900a634141788167083d00ce4ec814b019500ae6ee8c6f19fa2f7c307814f024a055423c82411b1a16bc6f8803300c2391c70d8bf30056012c6378cfd17be183c0a7804d139e04940aa847904820e4c0198d11092600ac6a6826d00c202c40348bf310ee16d41da867313be0ea40458e1b1c8e27340a580491bba36342d78df11ac6041400b84cb0e360b843ac8056809706b43b380628057013432589cf00660184058806917e621dc2da89df0752022c70d837d1c8e31bc67e8bdf0c1e053c092815508f209041c98d110926257c22d8ddd1b1a052c2d78df1139a1fac5b5872b0eb206ec3b3802b18de2f7c307804d139e04940aa85af00660184058806917e6277c4e68b6b0e561d640dd876710ee16d41da86730752022c70d8e4719fa053c23c8241072634442498ddd1b1a052c6f88105002e0b84025801a8057016c00d802b05c101a66378bdf0c1e0494019806107ba06b43b38e1b1c8e377467e814f02aa11e41208d8d0b5e37c45f98063006601845f9839318de33f45ef860f029e04940aa84790482344424983dd035a1d9c353839f188a386c72389df139a052c0248ddd1b1a16bc6f88d6304f6126c2388b6b0e56016c682801b0a52381c7048169086a18e407c81c501e2166c1778b5b06c5018e06a84cb00b5018608489df08b6052c000804d139a133400883a3075a119404b80f30102145c23981330a3a09ac251807b0ce205da019c10913be02f44e6401993b2052c024836b057216c4019801880af126c0dd84710ece12ec031803b99fa34441c982028003277c0a5800100a9000e35d8012800327344ef80010b46028c04f8404800327344ef804d13aa273c001801d13b20ae413d8d631a9e02f468881030c961c1c2ea82e318de33f41d88c4316d600f40a7847b0482124c136849b0002391c6c68e1b007600f46168122807700dc3b386a70e2635bc6c28639068e193407885f30a5234143aa803d17e62fec0e38c2d186d00064ef804d13aa273c001801d13b209ec6a78cfd1c361bd4081864b0e0e175417189831be20ec462189cd18de358c01d85e907ca266c4cc8929127a24fc5f98d8d00c2002c1b58b6b1a22000423d803d0a1209045fd85630156124c0e380c307ea10a4332826d02aa30b424d8037186e1d9c3aa86a71a0a14a42f98169016a03c41a3819b1bfe13144ec82bd095a16c417a868704c6)))) (q (q (ReplayFast.packedGroup 6 0x6400189d913aa01c431e896d139a109c39c85a3002a273c144809b0b92012e28385b500a1000e00089df000602fc4e6400393aa18f44e68001084e00644ef816103de012c4c1804d04720ae44e783190ad61c1c3b785d5000501364e68001084e067a025c9df0002273421389e1094e07640ed82ca8083114c2348412803300644e6403f855e137409c802e805b138419380da80330004213801909c2073c0e681ec8057115c259837501ed006601589d913aa00643258001084e277c4e682390572273c2ab870702061dbc2ea808b062d00ae00c802b13aa00744e7402b93be00040b0845b03fe109c4e685a3022233f462189d507622f7c307814f08f616bc0158e471b1a00643258ddd03a6022c70d89cf0e0e040c2ea8317047235340e58155006e12146168c37189a0c74025845d07a62fcc265402b85a2277c000842702c200ac15682af025e273403d84650eda08f411680d68057036c00040198056278400089df139a0b4401689cd13be000421389e105a201ec3748161003200044ef89d5139a005402789cf13c2109c2d1816103b2076c26e823704460ddc01f89df08b500fe0818111018d0066175843b098e12a400c804101ad00b64ec8557055a0abc126402b8352000200cc33f043500564ea89cf0e0e277c000842713c20b4403d863d02c20884232801513c2058415b845b0222119416886e903b2076c2b684dd0a9607dc1c0891304ca19c427d818304ba0f9c26c80c8802b0bac33684c7045a035a001c2a103c900060e989cd13be00042d180a3013e1012000c01913b209ec6b18d4f00560e4c6888c6f19fa00044e68b6b007a053c001804d139e2fcc5fd81c702b611e4120849304da126c00a82b9015e0cb4199803301de0cc40de8e1b13be36340168e47185a30dc0568767007635bc6c28639068e193407885f30a5234140a28b5b013900ce3a287ab02610056015801913b2386c4e68c6f1bba00cc0468d8d16b60ae41b58b6b185a16c45f989d904f6358c6a783931a2233f423b8113024611e4120849304da126c2388df117f6071c61b80ad0ece00ec6b78d850c7218ac326854d01e21a1c33385f300a60054294809d00ad00ce02689cf17e6002c6ee802b07260024688801913b209ec6a78e1b19fa37c400089cd18de277c6b182b906d616c45b5803d17f6071c0ad84790482124c136849b00b626646c6802d08e2391c6168c37015a1d9c01d8d6f00660ec4383811f1c0e38241fe868711ce00fa019cd85188a041c31c8c4d1c0e3824326843511d203c417880330be5016e00c89d904f6358c6a7802b072634446378cfd000601344e78bf3001600044e68b6b007a2fec0e3815b08f20904249826d0936377470d8df113be17a462286050ece00ec6b78d85031a363431c802d1c8e041c0e28e071c1203c421a88e90be60bc429481971a09015e0a28d04806719e40cc402d93b20dac15c83a3095a0c3405981d500e615f4274825f06061892015c01913b227344ef82b90179008613b82b9092e05740a640198006273c02689df12be021c0908507003237742f18867012206dc46a88d7000e0084001804d139e0ed44af80328043034c02e84550a461ec40354019809a273c00183b512be00640198e468033273c026800313be021c6c68d6300323534688839318de33f400e8bf300560904249826d16d600f45fd81c702b618143b3803b1ade127c23886a70002311470d802d0041010e0ca8188806702044ef814b0002273416883ad012e04b428e8517005f03a42238065001d00b66168c37189a19e435580568057002c23c8c2d028500860058cfd02b6181423c8767090a012a00cc003009a273c5f989df139a00040438d8d072600746228d111c3633f46378d6304f62dac01e8bfb038e06b40d3876709261a9c1cf849b0b5e052c0658e47185a30dc62680190cf2024c35583ab16b600b200ccd1119fa1a9c6f88d05003602147038e0905de10d421b88eb11d20bc41d582bf07a62d6c04e40039b1a2f7c307814f13be052c2d78cfd000231bc6b184971a220e4c616812308f209042498033009a00640d589df139a01340008019139e008400180431c8e30b40a5849700b630dc6228c4d072634446378cfd17be183c0a7812308f2090424980ad0ece1a9c1cf8d6313362664024802b0936386c6c685af005e277c4e6804d139e006401080010006311461685af17be31bc5b58bf3023900be5b582ef010a34145ad81450cf200bc0ac403393b2353c13d826d09362dac0858c37015a1d9c01d8d6f1b0a18e41a381791a0a05145f9872a805f024c1d5402b8e72219c4ae8d771af20d0c19e86150c3216b42f08893045623f426d86af0721000e0a583b508b6219c32589830006038c0b2863f07ca03842da8117045614ac017817f079a022c273864f0a9201d2010ce1b1b1a2f7c307814f13be052c2d78cfd1be200044e68c6f1ac6377424b8d11072630b409184790482124c030804d003206ac0158d4d009a277c0a58019092e31bc67e8bdf0c1e053c4e68c2d024611e4120845b0092377470d8999133636342d789cf0c96000c0b283e504561bcc00b871b039630dc0568767004205145f984ca804334441c9849304da358c24d8cfd1a0a00cc6f88dfb1a2233f46828d190a5211c46b186a7007605a46b78639021e) (q (ReplayFast.packedGroup 6 0x1600089d713be05841d1800b043208f411680050222003422b82d101ad001600089d713be0584005821902c600241d1800513aa003c32180110e45003e00089d713be05840058219045a08f41d18041087619dc006c0a505a201ea005c9df0002275c0b081d903b6137404b4009801200044eb89df02c21dd2004c9d90002277c4eb81d903b60294165400593ae07442f340038a5e0052000c00113be273c00283c503a6116c001864b13021f1c4af85a102da13c4079876f12261d3c3758019058202a4376400393be052c00189e1030e025a002c00500422762002c9cf000200144ec800910aa1d3c001836b001600344ef845b02960b1c278828707b603040a4400d93be116c04080ce801727644ef8bf317be183c092815500160e4c0e98df108b6052c2d788551a22353c70d8d8d1bba1dbc14e82ad055e13ec67e86e518de0904249826d004a09ec15c8c2d072a2dac61b803b0e5612740a284711a0a14a46ab86690c721ac402b8e07054a06cc0c183d1079e045401c40098002273c42a874f13be000c4ec86a513020dac004887510ee19cc283822f006a0382004c00113be000c4e7800913b21a941b582b90aae00343ea87d304a6249c1af8309001d00364ec82b90002277c00186a51302192c1b589cf04a215ac006835f013e028c189830907b613a412586250a0e124403284d101d6008a01ac5650572019a011c4a501c1002600089cf10aa1d3c4ef800313b21a944c0836b055a141c03180a706a61474075822f0012078c2b280668013277c00189d90d4a00044e78507055a018c28e80eb045e04a4157809f07b60fe41a980610ede215427d86f500121d3c4c0864b06d60174128802306660cac197855f10561594070853909a2039417b85dd00ca07a400a812b006a06ba033c82b07ea0ccc12540638002277c00189cf00c208e44ec40618a0e2764352836b069e018c43a887703c619cc117856500c1018e1a7850713b21a94184805d930227641b5824b00ca017c26e80eb045e094431284d101c215942bc40578986015a00dc52f0031000e4ef80030296125a001c00113aa18f44ef814b08b60204031800113aa262431e89cf13be21543a7862304221c1c3b7800309f6006c00a877b115a022c29883a302ea0172031c09709e20ea41d381750a3a276415c856a80c30fd40c5405d8ede21543a7856913b20dac15c8061045e019c29c83330ce60174070406193c20e8c045405d87ea092a02dc2470986013c1248df080b334441c9849280af00bc709817300ab0da4013400f84960194007405383361302028c19b1c01013e31584c0809b35bc24f404b9ade361a022c14f08f5010e23b847a807f053c23c400b801611e2017ce4708cd00b6723846c804f391c235400f801e274a010c02113bd00961d180b28047090c0af401d8296015200dc3eb02a5001600289de800f09b424e40058002001c00283a313c2192c320400593b20dac003800107460f1c1d2807d05aa001415780ce800f01144e780010e9e022c003801990aa083a00ac8550f4d004e0f2810d0f51001604c83da800727544c480b704b100064ef80030736277c00080230002277c4e681c1002a0e4c6888161003200144ec8013139e00744ea8c2d08ee141c5ad8113024611e467e8c45014a257c00183a5074e0ed40128359046e0dbc143846908e6081429984850926386c52883a31c8e36343258df1075200b416a8109027216843708b6b005e154c0708bf30ab2175c2008bfb1146113c70481b7186e3774626831d003616bc110802708ba04640df83d2805f277c4e68003074a0e9c00c800513b2004c00089cf003a2754052895f002a0ed40b08025050e00b409c8a510c96055c08d8221004e010c224402d814a27644af83a5074e0ed4012823706ee0a1c52885190a0e0e8c32583a907160c64016802f0f9e17ec284800f0ab210040328221004e11240688387018223043a282cf0b721b4c1ef402f8a0e0c6400489d902421bd41da83a312be192c1d485a106fa1b4c017855301c2156446080c1014100be4b98319018a0b7429787b107de0f7c22a877100fe04d2016c3a507b616ac0174025855e16ac01f40138002277c4e68003074a29440528161004a00644ef8001000600144ec83a307520f743638012804b27543728027055e00940e48195081d005600089df02c2125a002c0030002277c1d283a7139a001402c84dd0af900164ef8001139a00ac00183a7074a109c00280190c9605844ea8983005a15f411c82b906d61dbc22084dd139e0c641c084fb00be1c1c00e877b04961eac0dc8307002a14fc1c3820d0349005611b8245002900b62908150800b277c0008005017e2732002c2b913be00046c6802d1c8e2f7c307814f0b5e00643258df102c2275462183b1130611ec4e781030e0e175417189cd038214dc2ab80bd19fa2dac18c876f1a22042c27d8e1b03c205545f982790ef6079401b872b000a001c242875916b637742498c4d00920c7407c80f5003500b600189df074500664ef800313c20e8a00ac76f03c9000e4e68001084e277c0168001009a1b1c00189d913aa0054009801d139d00564ea800313b2000402686db0d8e00644b689df07822734370863f084e1ce42d18015139e026c025404d8002277c02689cd084e00b2026c00113be) (ReplayFast.packedGroup 5 0x246a6800118e209fc4e78b6b17e600f40268053008e02b424987670076000a003cbdf0092088413f859d01e6022c00b89cf02c6064c132871b09ea0f447038d11072633f40008c710c1e00641208493024637c41d880091a9a001462180370ece00ec0038471001a18e433485730e92358c2dd80150e9e006c00940039be200246a689d9000a278401281e1004e1d3c0018012804f358c01c8471004e148c27d854110ae2144480890b00d6037417685df0059009e6f88279055200b200acb6d0cf2042c2a14013800a2784321800913b2277c0b08001130a1f1c42a85690aee1a5c110802e8013277c0b0800100260dac05285e70012073c26e8236802700a44ef802b002602940cf8d11038233f40008c7116d600f44e7836b046e1dbc11c83ef185a048c01b87670d4e0e4c4ea83b1188600144f0898317e601342a186790b7603ec00a8d6304f601141208493006a363431c834707020ae403d864302c2009c6a787dd0042068c10e8df102c60a4c3bd800d00663772013c013014a277c0cf8d11038233f40008c7116d600f46168123006e1d9c353839313aa0ec4621800517e601342a186790b76358c13d80450482124c01a8d8d004e37c42d9402f8c12082a014c9df002602940cf8d11038233f40008c7116d600f41b582370ede30b409180370ece1a9c1c989d50762310c00289e113062fcc02685430cf216ec6b1827b008a090424980351b1a0ae4321802f1a9e257c2d0802902c61672017c9df004e37c42d9401393be02944e781f1057214dc0b089d5000a278401289830e9e21541b5856905720d5c3b784fb061201444ef82af055a004c125874f000a27844ef805f07b6037c075822f01161baa009c85506d61d3c15c83570ede13ec4ef82af055a00144f0864300020c24125806500be0f6c06f802902c61c143878089041600c411580130f561eb43d78295074100b62b9802c801b1ac4027800c804f09ec6b180fb002a18e41a38749004d00b625d802f0c72015c0b940279ad607cc013400d807e00b400640418c7209a4013c65b098600bc0b98027007e010402a857e80af009c358803e80ab0b5c6ee4053809a056a028c7c7051e15da026c9d1007a04ea020ce15050100b6709802c807f384c140402f9c3600ba01cc26d009900d61cf849a803b064402c40119c3600446f8801c802b358c13d8572802318e41a3801105ae0052012c9d50c86260c05c85d48047236c3034021803a277a00cc123007d00566ee8de500a2172c1b4802700b605ca008c639068e014c32d802f1c2601540b9400f93c22614346400d804e05ca005c21f0d8900264eb81cd0955))) (q (ReplayFast.packedGroup 3 0x37c46b1800d13be029400289e1000e190c00489d912be0e6c4c185a105aa01ec1d4800f1ac600046c68c2d0b9209fc6f8800113be0584052800b03e20e4c6888cfd1bba0ec40048d4d18e2001462180430482124c2ce8b6b047a00f409180370ece00ec01c8471000602946ee876f0cde007c1b78339052600b2001c003139d00365ef8049044209fc307801716d6310c09180190e36042c29985430ece007433c803b0a5a16ec2b984710081001e6c681f1014a277c6ee8c2d000a2784321800913b205840008021000e0084616800513c2190c00489d912be1724006876f01b500366c681f10726344405289df1bba) (q (ReplayFast.packedGroup 2 0x8432085cd00da260c4338d6305aa2f7c6c680bd04fe183c6888b6b1886048c00c83930046042c29985430ece007433c803b0b7600e43a48d6b009600440f980490c29000e4ef8003014a168a001cd8d03e20e4c68889df19fa3774616800513c2190c1d880091a9a27640b0800118e2001c1d4839b001e) (ReplayFast.packedGroup 1 0x9d313a22734001800113ad000e4e889df00062754000827e8007277c0e089df000630b400289e10c860ec40048d4d13b205840008c7119fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800400a000000040001000000004000020088000000010200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800400a000000040001000000004000020088000000010200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800400a000000040001000000004000020088000000010200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 87, 91, 101, 122, 156, 174, 205, 207, 218, 231, 234] 0x4800400a000000040001000000004000020088000000010200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
