import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e6f52a6)) (leaf 0x1c634c61883)) (.fork (leaf 0x1c61cc33863) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239471865)) (.fork (leaf 0x13625c49883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635469893)) (.fork (leaf 0xee1d439863) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61b43582b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1da3ac7186b)) (.fork (leaf 0x14e29451883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ee39c63867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c63897)) (.fork (leaf 0x1ea1d432855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1181ed)) (.fork (leaf 0x1722c454889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19626c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 58 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18bf102ae)) (leaf 0x1ce324638c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc29833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfa1b43584d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x85)) (.fork (leaf 0x1f62f45d83b) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21a433829) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23a473869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e43a859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e29c4b837) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x120810))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1de39c5786f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x10218428821) (leaf 0x420740c815)) (.fork (leaf 0x17e2dc5789f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1857032aa)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d434865) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b472865)) (.fork (leaf 0x16a25449815) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1101b1) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021fc3785f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1f22e45a899) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a433865) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3343685d09c1362484501a) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c66851)) (.fork (leaf 0x1de1bc35867) (leaf 0x11f80e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023846f8a1)) (.fork (leaf 0x15e2444788b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10115f) (leaf 0x15222414809)) (.fork (leaf 0x1822fc5d89f) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 77 [78, 73, 69, 93, 109, 13] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2bd)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1a433847) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c53867)) (.fork (leaf 0x1722644b889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e62dc59893) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1b43282d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x6b056)) (.fork (leaf 0x1762cc5583b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da374668cb)) (.fork (leaf 0xf21a432829) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1822844f899) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3985b) (leaf 0x129822))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x121892))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a224446889) (leaf 0x131832))) (.fork (.fork (leaf 0xd619431823) (leaf 0x620bc1682b)) (.fork (leaf 0x2023045e8a1) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x181efc2a8)) (leaf 0x1ca324628c3)) (.fork (leaf 0xda19431845) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca38c52865)) (.fork (leaf 0x1a62cc49883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e638c698b3)) (.fork (leaf 0x1e22c457891) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1da3346288d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1c629c51883) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10f1fb)) (.fork (leaf 0x1822e45a8a9) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc2782f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762bc558a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x14620c11803)) (.fork (leaf 0x3783f0600bd1742b04e03c) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 94 [93, 96, 86, 78, 126, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2b5)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762dc598a3) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3446784f)) (.fork (leaf 0xe21b43284d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x4f01e)) (.fork (leaf 0x17e2ec5583b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d633c6584b)) (.fork (leaf 0xe21a432849) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c234466891)) (.fork (leaf 0x10716f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023c4778b1)) (.fork (leaf 0x15e29c4782f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce19431843) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(start h 2 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1887092ac)) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1d432845) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e2644b893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61ec39833) (leaf 0x124818))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21b435865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1d638c5586b)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x2022043c861) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17a2ec5589b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1d636c668cb)) (.fork (leaf 0xe21a433849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x11519b) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x108177) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722dc53837) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1622bc558a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10c15f) (leaf 0xda1341680d)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(inc h 61 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b232463889)) (.fork (leaf 0xee1bc33863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b22644a889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x12689c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1d22a453889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x2102202402803004)) (.fork (leaf 0x1f62ec5589b) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a23346288d)) (.fork (leaf 0xde1b43584b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1c22844f891) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235464859)) (.fork (leaf 0xf61cc2d83b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c436869) (leaf 0xced96242))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19631461883) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1548f8)) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea39471865)) (.fork (leaf 0x16626c49883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1d439833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822c457891) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c629451883) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x104a07) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x10d1fb)) (.fork (leaf 0x1f22e45b899) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d234464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2d452895) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1d22e454889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be35c6785f)) (.fork (leaf 0x19a2444688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11620c05803)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x18ff1862e)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3646a895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2cc51833) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x87)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21a433849) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e2344668c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1de33c5786f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d6394718a3)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc5783f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 95 [91, 87, 31] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15687c)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1a432845) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xf61cc31833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe214427849) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc2f83f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17e2f45d89b) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0xd219c32829) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3343685d09e13826c4901a) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722dc53897) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x202384688a1)) (.fork (leaf 0x15e27c4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x10915f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 77 [78, 79, 73, 93, 109, 13] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x63e)) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1422644a889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e62ec59893) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x19e31c4784f)) (.fork (leaf 0x1da1b43284d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1622a453889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x11e23445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x73066)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a432849) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4c821) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3585b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437851) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f63d479873)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e639c718c3)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0xe619431823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(finish h)⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1558fa)) (leaf 0x1ca334628c3)) (.fork (leaf 0xea1a432845) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3a472865)) (.fork (leaf 0x16a2644a893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439853) (leaf 0x123896))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1e634c59873)) (.fork (leaf 0x1e22c457831) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1da3746688d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1161fb)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762bc5588b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x116a2b)) (.fork (leaf 0x11718d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12222408809)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b9)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde1a433847) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3a473867)) (.fork (leaf 0x13225c4a889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x6604c)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233448851)) (.fork (leaf 0x10a16f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e2bc4782f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x14224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xde19c17827)) (.fork (leaf 0x118a2f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(conC h 11 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x15787e)) (leaf 0x1ca35462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x20238440861))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61cc31853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762d4598a3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1ac3284d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2023fc60881)) (.fork (leaf 0x1f62f45d89b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21c434867) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2844f89b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e43b869) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e2dc53897) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234467891)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2ac5388f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4788b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x10813f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b22844c889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d432855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x10716d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1da3946686d)) (.fork (leaf 0x1722a452889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1f62ec5583b) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61b435863) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de3b47586b)) (.fork (leaf 0x1822844f821) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be3746d85b)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x122814))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e63ac71863)) (.fork (leaf 0x13625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf61cc1d833)) (.fork (leaf 0x1a631c61883) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 97 [99, 105, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x154878)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac31843) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da39471865)) (.fork (leaf 0x1a625c49883) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1d439853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1622bc54831) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc35863) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x101147) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16629451883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63746d85b)) (.fork (leaf 0x102a03) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1722dc54839) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ea2e45a895) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0x11e88c))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22c454889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be35c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822f45d8b5) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 59 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18c7112ae)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16e27c4b893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b235462855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b43582d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x7)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d21e434867) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e434859) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c2344668c9)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x120890))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2ac4782f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d6394718c3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba1540e815)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x185703604)) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219422825) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722d44c839) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x19e3346584b)) (.fork (leaf 0xd219c32849) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3343685d09e13826c4501a) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d62bc5582b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x19e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10815f) (leaf 0x19222424809)) (.fork (leaf 0x1822fc5b8af) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 77 [78, 79, 69, 93, 109, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2bf)) (leaf 0x1ae33c63847)) (.fork (leaf 0xee1a433827) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b22644b889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439855) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e62ec598a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1942682d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15229c52889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1922a444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x72064)) (.fork (leaf 0x1f62ec5989b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d21e434865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1c22844f899) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822e45b8b5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xcd593242))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d639c71863)) (.fork (leaf 0x16228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe619431843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x202304588a1) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15587a)) (leaf 0x1aa334628c3)) (.fork (leaf 0xca18c22825) (leaf 0x19e31c27847))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc29833) (leaf 0x123816))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc48831) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61ec35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1c62cc51883) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x110a1f)) (.fork (leaf 0x1822e45a899) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xee1cc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc35867) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1e23bc738af)) (.fork (leaf 0x1d62bc558a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10e18d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x18620c21803)) (.fork (leaf 0x10e1bd) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [35, 39, 99, 103] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b7)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc34867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762dc59893) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3446788f)) (.fork (leaf 0xe21b43282d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x5a034)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a432829) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e234466891)) (.fork (leaf 0x108a0f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xda19416825)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x188f0a2ac)) (leaf 0x1ca33462845)) (.fork (leaf 0x1ca1d432825) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1aa34c62895)) (.fork (leaf 0xe618c29833) (leaf 0x124898))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2d459833) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21b43582d) (leaf 0x11b806))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x10e1a5) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2022043c841) (leaf 0x12c828))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17a2ec5583b) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433829) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b875) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16e2cc53837) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c234467851)) (.fork (leaf 0xde19c2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1622bc5388f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x130830))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d232463889)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722844c889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ea3945a875)) (.fork (leaf 0x17a2e45a895) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1622a452889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x610a212422843084)) (.fork (leaf 0x1762ac4d83b) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f63bc768eb)) (.fork (leaf 0x14227c48821) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b23544c859)) (.fork (leaf 0x1f61ec3985b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722dc5a839) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x12e25449883) (leaf 0x106605262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xee1cc1b833)) (.fork (leaf 0x1a631461883) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1816fb2a8)) (leaf 0x1aa324628c3)) (.fork (leaf 0xd219431845) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1a626c49883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822c457831) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a23344684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15629c51883) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021f43685d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10ea1b)) (.fork (leaf 0x1722dc4c839) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d236464889)) (.fork (leaf 0x398370680ce18823026) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4d88b) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3382f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1e23bc758af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12620c09803)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2b3)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e62d459893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be3446788f)) (.fork (leaf 0x1da1b43584d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x4e01c)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d21a433829) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233464851)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xca58d240))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023c4778d1)) (.fork (leaf 0x1de2bc5388f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d639471863)) (.fork (leaf 0x14224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13e25c0f817)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1568fc)) (leaf 0x1ca354668c5)) (.fork (leaf 0xea19422825) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2644b893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba35469895)) (.fork (leaf 0x1e61ec39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2d459893) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb6565234))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ca2d452825) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2f45d83b) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21a433865) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d19b) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x106a0b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1d62ec5588b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e27c4888f) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1a433827) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1722644a889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1d439855) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2cc52895) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722a453889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x79072)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a432829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f891) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1722dc5a899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c437831) (leaf 0xce595242))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1622bc1882f)) (.fork (leaf 0x18e31461883) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x184f022aa)) (leaf 0x1ca354628c3)) (.fork (leaf 0xea1a432825) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2d44a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d454839) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a433865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be35c63897)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac3382f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e2444788b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1322240c809)) (.fork (leaf 0x1822fc5d8af) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2bb)) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422644b889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e62dc598a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43284d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba3546685d)) (.fork (leaf 0x15226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x6a054)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21a432849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10c16f) (leaf 0x121812))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023c4688b1)) (.fork (leaf 0x1de2bc4782f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1d639c718c3)) (.fork (leaf 0x16224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd619431843) (leaf 0xee19c1b827)) (.fork (leaf 0x2023045e8b1) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(start h 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1578fe)) (leaf 0x1ae324638c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61cc31833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762d459893) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda1ac3282d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1d632c5586b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23746d8cd)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x5)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21a433849) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4781f) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xde13c1780f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1de39c53867)) (.fork (leaf 0x1b22e44c889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1722d452895) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc35867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1d22a452889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c6789f)) (.fork (leaf 0x15626c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d61b43584b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1c22844f821) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822e45b899) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61dc3a873) (leaf 0x122894))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1f63dc79873)) (.fork (leaf 0x1822c4578a9) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1a632c61883) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbd41b7856489db0a8414d82d289d30b6c25a88231185139e5d9841f084e023422982d889cb2544149895689c72d4c3b244e18266110226fc20917fa081226ec95918c2255a25ecbb7163e2cfc25e44d38f1212d2264c8bf18be230a261cb2716560d6a25ecbb7162e31d458944bb93ea27dc16b44b5919e232416d44a790d22b4445d44a197620cc41968951169e2eda24ec3f70917152c2914489936226ec5e1448392c2120a242c33706720b4a241c96505b5020e041874888f71aac4fb868c88f3152c2a6876a88d703a407582d888d323c447a82d6887f0cbc19582d2887b2e9c1dc843b810202ea21cc54b176910ce19a833305a50c46185831105b110be812903486930d24747442d86923a32215c3491d1510661a48e8885fb0bf46d3441785fa369220ac2fd1b45104617e8da0880f0bf46cf42ff85fe3662201c2ff1b2d0f8e17f8d9487c30bfc6c943df85fe3642182c3051af90f761828d7a87b70c146bc43d7860a35da1eac3051ae90ca61948d2287930ca469043bb8652347a1d7c3291a390c6618c8d0486430c8467a43ab864233ca191c32319cd0c1e1918ce48607335c181830719910e861818cc4870b2e842e44121973e04821bfcbb5169e0df64188a4686f71bec61886f886f3192c5bf87c086eb19dc33c8bc280a7014c02787e10cc501d603a82d286e7037c5d443499d06000474243438ee61dd43bb877905b623a44758bc2864b020403d431f93f227ec16b431d96f22a82184cad114a10c166b882e11ae50bfe6c686b11b1d055e6d481571b550bf66cd82e91b39002e693800b064e0ca46ac82fd1a2a348c699800b1ab634e46a142fd9a9635246858be71a19002e1a18349065234941938d17064a34241908cfb063e0bfc1828309063a0bf400590332062322a005c00b19310bf617e8ca6863b0c746584309861232fa182c305199d0bfe17f8cde863f0c7c67643499a4e34da1a1cd391a8d0c0e1818cb305ba32d2181c303196d0ca668c82e71a350c9e18c83251a0d0c66193832906320c1c1818cd919b6334c6638cc9198632dc0a88cb486530c8c6744327864233da192c32506460c7c6754325864233e2191cce10006338a190ccef05be33c218fc2ff0632337217fc30505fe3332182c309060a32f2184c31d061232ba18ec31d063e40c48178c88863f002c64b431d85fa329218cc2ff060e332a17fc30505fe32ea182c309060a32b2184c309063240bc8168c868633002c64a430985fa328a183c2ff060632e217fc30505fe32aa182c305060e40b48158c84860f002c649430585fa3282181c2ff19520c0c1829029204e3202182c00b191d0c0e17e8c9c85ff0bfc181902b2052320a181c00b19210bfe64f82fd9746326a005cb9f191900260048c2b00150bde0048c2900150bd60048c2700150bc60048c2500150bb60048c1d0015001e0048c01001500160028bd3000d0ba60028bd1000d0b9e0028bcf000d000e0028bcd000d00060008bcb00050b860008bc900050b7e0008bc700050b760008bc500050b6e5d28ba1177d0b665d18b9f17790b5e5d08ba517750b4e5cf8ba317710b460058b9d00110b3e5ca800a859b2e4400542cb96c6002a164caef00150b1e4e9800a858b273c00542c1908e001a15fc845000d0af64218006854b21040034297907e001a14ac83b000d0a4e41c8006852320dc003428f906a001a146c80100050a2e3f8800a85131fbc00542878d8a001a142c6c3000d0a0e360800685031afc003427f8d7a001a13ec6bb000d09c635c800684df1adc003426b8d6a001a134c6b3000d0976344800284a31a1c001424f8d02000a126c63f000d092e31e8006848f18ec00342458c72001a120c637000d08fe31a8006847b18cc003423b8c62001a11cc62f000d0896316800683ef181c00141ef8bfe000a0f6c5fd0005077e2fd8002836f17dc00341af8bea001a0cfc5f3000d06662f88006832b17b400341918bd6001a0c6c5e9000d06262f38006830b179400341738b82000a0b4c5bb0005059e2dc800282c716dc00141518b6a000a0a1c0070b6600120a0c0070b62001209fc0070b5e001209ec0070b5a001209dc0070b56001209cc0070b52001209bc0030b4e000209ac0030b460002092c0030b420002089c0030b3e0002088c0030b3a0002087c595001104362c780088217163400440e78b0e002206bc563001103562ae8008819313e400440b989e6002205ac3df001102ce1ed800881630a5c00240af85220012056c28f000902ae145800481530a2400240a7850a0012052c2510001028e1278000813f0934000409d84960002048c1430009023e0a08004811b04fc002408b827a0012044c13b000901e609c800480ef044c000407582220002039c10f000101be086800080db02c4002406b815e0012034c0ad0009019e055800480cb02a40024063814a0012030c0a30009017e03c800080bb01d4000405b80de001202cc06d0009015e035800480870194002404180c6001201cc061000900ae02f800480530174002402780560002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xb8408a47e585be01ea061c0c3174d02ee05d8ba6817b02f45d340c181822e9a016c2dd00590a660028298884f109c5d9441d883a2eca211c423176510862108bb28887110c5da444b88962ed2224c4491769111e2238bb48fbf0ba40a24071800601c2346c2e10d19092600382488f9f28745d947bd943e2eca3dbca2117651eae17b8b968f4f255c5d847a592a22ec23d1cb13176d1e6e58b8bb68f3300245cd4797961e2eda3a4c74917551e5650b8bb28f232c645db4725962a2eda335cb11176d037606e8ba88a4b14945db46698cd22ea2305c2df0c15198e3318ba88ccb19ac5d445978cca2ea222fc0090b2d0f6e22c845f17810eee17087250d521a32191c3db0776359c6b48d5f1aba34e45d380f11a92353c69e8d2706450eee1dd8d391a7a349c191478d8452082a3c5cf490bca3d2a27fc2b1056e0b4a27cc4f917650fc61f882d280b7016c02084fe81c303845d44789974e03bc05e476395a61d865548c6515411ad635a8cd48ac315847fc475b8ac23fda1ddc3bb1aa91a2e3458d008d0f1a1c68742ab854e0aac56d8aa08eb32eac309875597561ddc3a643139dea0c4c77b47539c5a1dec717474f97561dd43a882690ed91d1e7a489671e951cee21f83a907351cd638581b905b6001416c47099cd208cc73347059c7638b45ff8e2e8e033bd44688ef68df702ec5d344d195be13445da46f382661122373c8c30992111c4198bb08d0712d434182da8d8f15e410546c596422c7c5e146118c222e9c1d480ba8d872ecc5958267083d13765d884dd12b220cc222448b89162eda32bc62909c5172e26a814d092d0e160b18651070a195c5c385ca846708cc3f48ba88d83084410146bf8422080c35ec1c9038e0b4a35dc6290cc51ae635786f08d6f06540d788948b871b5436b82d6888b11145da432785ba170a18dc6d10d960b5a18cc84f156a227a182cbab0ea230fc3a642ff956a279c31542fd9dea0c6c77b400b8d6e1ae417e82ff0642362c182800b1a4e0c646978d391a81002e69c83271a86355c0058d6e8d73055c6da46b79b6e37121eec1571b650c861ee86b70776355c19083271a891ade6b683bb1aa635246a58d6b1abe2fa46ae43bb864234e46a04323860634aa190c303063234c2181c3bb0d6e1ae419083230d6a0c0a35cc68b1a051ade3438d108d6b33442f18cd28d6739d40038e768d433abc0028eb08d373af44298ebe8b2316445d48f75079a3dda2c8cf750b223dda34ccfc915723f2a2b0c5611fea18147f94561976615821e4d01505ee405a194d01d0012407a193c3191a6a0ca434383271a290c661e486990d160c6234cc6871a251a2e67e8cff010e2e9a344cbb11d4220cc75146879a1613c46864685976e2c9438c8b168d07204444f453b8a762bcc29646818eee1dd425a46798c1e18445d385390752097c1ad4677918a22fc14a85d705b519b65548c691545199e3a78baa88db3ebc2368fb08cc3213c55a8aa68cab2ea430e8665048e1daa22ecfaf08ba3ec231fcbab04de09a43a5463d8dea09ac0db82da8c772ea433286710f9118e65d4823d0496199231bc62f0f16142a31ac747175518ce0dd8bc08c632eac3e4874e84d71bc413586f48c5f1e343c884b48c5b1f8435486f08c572a8c6248aaa8a7714ec3028bb28a5314a45db461b8fb6198a30acbb7169e27b4587460982aa12940bd460793c6279416b460596762eaa301c3c7072d1806430886705ad17fe21082cf88a6115416c42c7858e0a2c1678bc28937126c2518bc08bfb16445d4423991ce23b416d40919752199c11c866280f32ed403c8091088d17ee29c83ed0a5d17de50c8bb28beb3ebc52e8fb08be72ad442b8aa284db15041368a15084117c608e85028bdf2ecc22a811d084510965d98455023a10922f6c22d0bd7052426f45e988962fb422245e786de14f4136835889ef244c27b45e592ea25bc16d45d38f0a2f0a2e7c50d161d00be0178ba68b9b25545d845c993e227bc16b45c79bc237da2e0c61d0ed516fe4ad8c3712a9038e0718ba88b7b20c456e84fa8b1b0f9c2c645bb92b630e44ac4549968615222dcc473178116de5b3850a8b6b089411f86688b673f741788fde8b63089411f866e8b5f2fe410145ad975208a40724515844e14522d5c3ed0a5916a67d78fb114d229ac16d45a79752169611a80e48b4703945d440df97522f9406f45a1872e305c1c9459f9e323cba2cecf7f05da3e022cdcadb1559164e7ff85928b332ea411680de8a573064295459587da14922adc55b2011164e2ad90068b2327245d8458f90b2225a2c6c5390a59162e3348c2d0cd5072e0e5858b1755161e13685868b171dd43b7458790362eca2aacb5b0aa916161af8c0706c115b656d8aa48acb2a9c63f8aa48ac73ebc22b8fb08ac33fcc2a08ff48abf231461888c28abb225c63188948ab7400c17a90048ab3243418f455796a2155635787648a1b2434286454f96e22e6a2a6cbb1120a138c5a984e50ed609bc16d4549969a2f0a28ec24d05b5146e398872f05ad146641482d68a2f2ed44f6837e8a2b0704100450d92160b5a285c8cb119a2f0a283c24b05b5141641488ba8a07108c60384248a032ec44ac8c7312a513fe09984cf034113ee45e8c63117513e640b8b23143113de48882d689eb2b6c279c84f154913c63158bb089df) (ReplayFast.packedGroup 6 0x25ee5d489c312f525f65d8848305b6208c3f6497b975218a42f0866292f30ea41cc49778bee0a043db497584022fcc10345c58b8a0c9a4b8cab706e925ae35187750ed925a614382710ed9259e2458bb492c72ad440b8199912e066444f4955976218a44aa494f97662ad44ec894e92c313943b5877505b5257e24f85ca92b7189430544c18982125a4acc6d30d8125565d887a712aa1daa4abc20f0442137a4aac7750905254e35181ca92a31abc3148b5b0ec909063a482410ccd253e5d988d911fd251e5628aaf1555250e16b86cd064d24f60e281c3114524ce3b6876b0d46187425a49318d4e1db2497cad70f3124b60e0860492572ac45554929974e00dc08080bc87e314e41f8492582f62fac0c0477d896a1e043be4921820a040c5e046cd8d9a1b2416b491f917622fc148863c922b0fac1f482d2880327f45db840113e62ed2488c12f0fd124063678adb1541209616d84b5104a231247fcbb30f6e1ef4409869505b523e63de82a50bed23b634084b511d71a543a548e993ba277c16b48e7901a201a46fc61d0eee23763b78c450ed5236e2a085390e49236652c8a5b05b522de0438ba687e3150433543ef87de0fc245ac25b04a522c6018814b005916362c68bb6915f07140e182d2915b097c129412d825a1fa2455c3ff07fa0b4a0bbc17717e205e2454c1a3034e0b62453c5390a5d181611382110292082a2f4c5e9176915063028541176500ee01d81a702f92296321860a91470ae415d82d2914327a44f582d68efb142c3be84b4912327a4447c829100d22365d380c317c602f2445cba701f6222604280be91033c8c79f482b9e463ce2401cefb1e211f2e7688ee487c73b4477543af875e0f8a39ace331c8d1c467198e4c8b6716cc70e469b9c12387234cce091c45101e2038df682af055c6e8468b9b76374232ccdbb1b9516ce2d9869b1c1516ce20386991bf1160e000882b118a21dc401440787be101c6f143df82ae0f7c6e6432585be004c219832482af0f540ab8dbc879f19e41e7407b85be02040df807a89d71c0c0d88734885f273432c43a197161c42121cb870f95028612180a0824713ac09141098b060422181c3031a9e0e843458d6487ab0c0c1ea842f1aa115862d985608d431a842b047098b661c2243fc6a10e1121ee7d58fba90f33eb47dc48739f563ee2438cf911f3d21a67c88f9c90cf3d9c216485f9e8e3d6a424cf451eb5211e7a38f58908b3d147ac48439e323cc2420cef11e0d20fe7798f06907b3bc4784483b9de63c2241cc4191db90d267298348906f39541a448359c5638fa417ce291c7d20867158e40903b37fc70a400b801637ba40cc00b1bd90c0e40c83031a5920666948d3e865340341944417a0160ca2201d00d20210f76805901086430c846ea43ab8642374a005c32100163762191c3ab1b7d0c8640c83dd082e100c19183211b1120661d58dc28eb70eac6e04329a01e0ca22add0010ab515867f885608e133fbc2b046b59fda1d6a359cfeb0eb516ce7e385b28d433f142d946899f861a22343cfc10d1116767df8686885b3dcc216442b9ee210aa2c8cf6f0b3a16447bc459d8b3a3e0a20cce9f0831105674e841488233a6c20843e39d2e0f8a1a4ce6506910f8673183e087af39841eb43af9cba0eba34dcdf50d33377c203cdc907bf055c6dc43d59ac60e820abc68b02ae101c1ef8d831ac20f520abc1571b591a2e6a6842f9a5234ea183ccc3060d0f266608306865310bc19483c920350ca61949022885f10bc34583c920311a2e19490208b6716cc7ed86991fa116ce2d98fe48d131a247ec86991f9d1a262d98fe28d0f1a1c7eb86991f991a1e2d98fe0885b10b42c88f7c885b16747c3442b885616447bd442b8b3a3e1220cc41908561a24756442b8d423aea20cc69b1d91105620a84190d123aaa20cc6a11d71105634d8ec68823104420a86891d5110563508eb688231a6c76243e387c610443448ea688231a8475a43e38d363b0a1a4c34907c61c2473943e38d663a021f0c42d07c21c2473843e18d6639fa1ebc42b07ae1c2473743d78d6639f21d7c419075e1c2473643af8d6639ea1d5c3ab082a0c8c6c383e28757055c6d843a1874210441f083d71b090e860ab8dae860f0ebc343868b07560c1c1d086b48d2f1a5c5d546c393d61a4c391868c8cf327145d845fd82aa1b021e6c679079a17f233cc97d0731045617083eb023204522f8c3370cf116ae16f809900f5153e59286c289fb2edc29c85aa82cb06f4114857d02ca082a262cbb308aa17c2004c0090a9d072e0e081ca893b2edc59289e9162111ee170847a88b312745db43158e0606c46af8d5d0cea1cd407d8ba681cb13141788459062a13f201ccba900ae00e4072481584062fd4103414585d2115409481a3023a0512296c7eb00122b8c4e58b9a8a4f2edc2968bfd0a4d037e06f80e28b6b16d45d444e589ca2ec2281c5031765148e2918bb6902314b45db444188822ed23a6c74d17551d2e3a58baa8ea31d445d548078002200a400c2f115e11ffe50d8bb28ffb29245da47fb94a22ed23fcca4b17691fde17a8b648feb001442447f3948e2ed22c4ca4f17690bde17b8588817f02fc5d3464185ce19023f8c95917611fbe4a98bb08fdb256c5d8409b89e22e8c04d42538002094a2fcc0030bf1107e20f8bb28fd3))) (q (q (ReplayFast.packedGroup 6 0x137231fc77512610c6640b8318859b183c16b428b85160b345e14101810e02ea07dcd5f1aba03ec08082d88c7b1a3416b463b8502199a2aec55d175118ce16b868f0d1918c630386608abb08b406e44dd8ef22f0a217cf411ea901f603e87e487433d547b142c99b02047c6bf410f827a04e40c8863c804b00944f383a8804b00945d888cf021e273a160c051116109ee13d8252855706540c2859684870eb41ca82a905461af2087cc5d13a5009601289e7075100965db8025075a0e641ca867905520a8c35e8a0112b22b6c5d58bb10a462d8414489670c42247c16d85e105562ea2012c0250cf225e2012c10f004a2eac5d889670c42148c5b0895915b6247c50685e112d6090c5d4428985122ec2155c24312d50a2641187ed057a2312134c97d048b120c3d34243845225d2087c02504222052012c245176e07240e380251762270c10b8ba8804b281c5d88bb703822eac10b8ba90c5225845ad8bb516c216345d984c7156a204429985370a7608441d4839512f200941558bb703822ec45d58217175218a44b08b5b176a2d842c68bb3156a204429985370a762d645a482110292137c1178957075225e408782cd17062e145c68243085e09a45d98bab0eea1a5431f8631051619a2134c2690e8a1ce43b786eb0dbe1574330426997622ea43148bab0f2a0b6c3bb863b0e9617742da860d0ca1009613489270d260a242ee82d705822ecc5d88217175218a45d587770e7e0b6c4d8860b10260092160c74d0c1a184416d84b5007e2552144cba90c5213a404882c10ea90916122867912f109165db8bb11756206c0e0810f12f20ea44e5896116b62d845da88110a76163429b8533176e07045d58bb110362b6c50687770ede1aa43588bb3098e25845b08b5b042209141088bb703822eac5d8881b15b628343bb876f0d522ecc263896116b22d845ad82cd17062e245c28b8d0742090c21784dd0e8a28241e183cb0592044430587c90ca6001c144865f178222dc37a42c995b60c6c16b85df0dea22fc14482c9119e142c38782f5036a18ca504cba90bc218ea26ecbb3156a2b6c5d5879505b61ddc3b7874b0c621aa4306828906362822122c74d010e1834122823f017e0b5c3f884dd016a177c419859708820f2c07680b981722f02506c4b505b6282e41188c494130b5c2ef86f492fb2ec461c862112f9281e4518a0387520e524aac8131135249e120879505b50aae1d48bb703822eac5d88211042e2ea44aa8b61102214ec29c8bb3156a14e45d48927175509a65d58775039609a4333410f821e0eb41ca82aa821f043c5d542ab854e2edc15482a30d7a14944ac8adb05562a9463c8bb30a7128065db86bd042220524ffcad30d7127f67cc89f79f4e3ed24fac22d0c522ea24e9c8cf13a5043e0878979075219e44f388cf139d27ae4188ad1118927261b582d8934b21fc343855b0d660f742c98416933b113c5e045ed832206bc2cb4217842217b2087cbb113d625e41d48679042e0ea41ca89790cf227ac4ce8bb1176e071c0e481c111462b6c108881b139625845ad8b6116922d645da88110a761634299853717662ad4263862b154a1b4c18d84df03da043c2ae83c304462f0445b876f0eee1a044d282da842f148c292896716c2150446d86211766272434a8216939312d416d88230abd2696411855e916f2ec435886dd117624fc41984dd017211022aec679175217842748597117e1ddc3aa8675119a1d2c05e82c7140e00fc2ae481b838225ac61c89528f2b2ecc4e48bb0898f20a440689e3100d0e163bb82da858307b416b816709d208fc2cb402597662ad40e08bb10cf208442f68ba90c5225845ac8b4916c22d6c0a484df045e255c1d482c1176a07041d488b7070a02ec05f889b004a02d434086bd17821dbc05184c713490b061608ba90cf21d5c40d83051136233416385e10b2d0b063b787770d020b6c44d8005104600fc3f880bb058202143ca88a90d2e06024d2c6b10881206e0a48211007e0e14446874b016a1a5c5e081a9030118fe5d98ab5176a04fc17481cb13ea1ac4138863f103623fc0f688b706c2181c05d80bf016601b416e804317820b6435e84c704ea1102493cbb3176218a41ab881713ea120c4d287f1124e208c05f82db0cea1ddc32049f59766072c34a89f4931326245da438583da00fc1c249f584e21e524f9c22f178127ae4f383a893d30ad415786bc93cf0e646088394933b26744f388cf176227a462e89d293d3233c4e749e793ce30444bc49e7872a0ea24ebce0d1c4127564e78c5d13a7176456d88c093a3226462b889a939f176456d88be939b183c305499d976225e41d48679072a30444e68c110cf22ec45db81c1133a30e44b589ca933b2edc0e481c71146070433c83a9176225845ad8b61176a16345d98ab513392736291852512ce2d84310854111b62ecc4e68695042d27365d884b505b6208c2af49cb8c4212d416d88230abd272641188130f2a271616087f0931717842de42178c521dd45d486670e96085c45b898b040d259e5d8852316c21e944b0883112cd141e5d88ba90c521e9c27285070cd125864b089b78eee1daa4d8c4b505b6204c18c49a5902e120c34189a38c2624d24cec97b15b618ac55289e30da60c6c3058211116e137c4c5c0cf017d262622784c7089126063bb86210ed5) (ReplayFast.packedGroup 6 0xc0e5598a9906052076005881c90ff2a7c43f4561953e1582384ca9f0e111a2654f86888d0f2a7c3434871957a21c2434cabd10d110ae3ca842a885b1e547b4842c95ff2af47c648b7957a3e3a0adc15b02be0b4a240c481157215923c9c8b717611e3e3c9878f05b52bf624a8fbc95f72eac389877706092bd6108815502f12bce3ed86cf0f8103060608bd5017d02b605682d895e3178456e88ba95df2b4c5da4aed85460aa41694aeb976e1cb45a9879695d318842e64ae7829e1b02571cb510d5e1db2570cb7b12012b7e1d48584861f08a4103430d861a0c3c5e04ad59372266a189c3131dd23b2c76a4acd8ab61acc2c98a9695931d9c626876490a3170c550484b9096214416b471b8e362eaa560c84f154d2afe52e84671769014e029802c90332ad455543ab8cf226e42d0400b956620640058a011b8d002e1d5800a957b3e242008f8a956735fc5598d7f023e3602559cbb30d2e360254fcadb1fa92a661838ba68f2b2e9c3ca4a97a0260ca2543c6450c46182a541c22d06f501860318061017d292e0af821114960dea540c153009d29e60aa8a77899a125a53acba7042200c405d4a73899a1102538c153033d011614882bd0fe100be022802f005929be53b8a7505b508965d587770eaa08943b54a6396a227b458d4a6185ae0c6c52fc6490bb60c9a52dcd5f01e23572513ca270b11295e5d5860d0ea90eee16b869306362eac16b8607077529561d4839c94a32ecc34a880d0bed293e5d48a4d8c8a192416b4a4b833e00c40c38924809f013c0cf4a4996f2278458d47ed96a62d844084353857a0a443f6434f86a60d3c05f435186a20d5c05f49c5976e2414523419f806200b20c6c18d033e165a0b1c16302a2198a0c4c6690312198a14ac295138923fe5d982db11fe204c15f889e948f2edc5a9870e936f18744db4a3d899e125a475cbab0eea23aa51ccbab0eea1a543334a379062294a519c25f145d1a7656d85e1117518ce16b831b0d3a18ca13fc74904fe1d32517c27904a528b601a802c945302c41b882d8944f0a543f946738a6214ba338c6730ce22f0a512c21102aa0812510c49f176528765a8863e89a3134445f4317862e0b6250dc54b0a5d286604c807a9397025403e42478476091c2cb430996960c2211ec7a505121fb411e82da8aa72ec45a980738c521e92012c211143a0ea44f38399004a01cc40a820712b2272c1148552847f08fc11285968aa72b6c5d485e10de21ac433c891f0c720b9c45d8bb1143220cc418861f176a1e9c2a98a1b0889272e56d86791395286e01b82ce93972ec450d8b53049a272a50fcfa51f651e0e71687831c5d14fe29f82f68b8312d434085c0860734e41814a1d84220ea41ca8bb3004a278403982030da6125456d8660943319e45d485e1123e187c50c4a1b84d617845d4822916a6197a50cc5970cea02f21e4c08511510c1e1e4803f060d285e25a89d094273b547744a0f8292274a504cfaf14ee3ec2503c0bf008602ea500cddb035637724e9c2d9115200dc49249cb923e0a242ec82da933b2b6c4be8a0c849b09345d8497d919e2752319c31f0c651be63528589050a1be22dfc5bf1761259e5da8445181211224b0cf971f49194635c86af0ca123066ed870b1bb91e1e7028e0c85071a8c37c82830edd1bfe5808aff1541197e351876d05061be2257c0eb175112a671687871c5d09be3b5826f0ec90c2656b80088593088c118845080e701cc4f383a881af0ad415782d280e72ec401282c9075a090c1cc839505520a8c5d5874500e62d4c001870f164e15045928bb304ce0d6c1b1805d010a0b4c037842101620b3c16c8bb508ee27b41844073975619e41d68bb116a61c3c4b08b270a822c943148bb31752099c1e583c30cbe0d6c1b184a9095e0174169806f00e6108406b86ff17810b2616488cf13aa2ec2184c83106111d160de81bf05a51bfe10786df8446081232fc54f164e1504037835b00ba0b4a2d6c8bf18ba230227cc5d7117d0dee108814904090b265d880251f1237cc7ae8f0d05920dec5fc8149042208121bdc02515b6197a164cdc715b61b7c7f3874517f206f40df8bab1c060b240128b5317610b267fe870f164e15045928b21163e3c7c5d98f9512f20ea44938679072a00244518fbd1b6e08441648e57040a0c8c1d586d3004e373c00582d31bd6207404f8dfd06c638444b38e0317563f543ca87011d963b847998bb11c860ba427c895504d620d46f285e30bc20d246fd88391c1a210471387050b3e393c1f084151db23bb47818f171e563d0442f886710d20dec5d48f551e960dac23581d90b590dee7b1842b1f1e3e6449888310d4a231437f837a92cf28342f286210f4d1d1656d874517551bfe37f850a92ab376c3818ddc92632ed47d1856310e63e9c7da89a4924f3a442c38e92916f2d3c2a98bb484d309a45d847c9859e111a32fcbb102921f245d58bb116a6197a3e4c739175208b410882048f2b3dac1df8f6c849b18843d3824d0ed51d165d88b5312d6197e32f867912f11146228899c8e7f1fb411e87a489f338b43c78e2e842b2ecc4f08ab50d2a13e2107c215041e2f0239ccb530c52195c137876a8e1f1c9463f87a28dbf2ec401281c117562d4c4b58adb0cbe19e44bc465f976225843108a0c8ca71abc56986b90ca3063437c44dd8ee6)) (q (ReplayFast.packedGroup 6 0x2efe04b8bbe93ab2ac45638aac8e471c8c39382d684733bd411c8ef6821f043c4ea4c6194922eca62fc6ad0d19298e38c8a6289c32ed426d84e098b72edc487879698b3150429c879a916f396410e8e56864322dc1908bf71b9d0c861908de897ef376c6ee8bf71b8d315e5d58b250e9131562ba8c53865a280a626c6750cf60b6a624c57d0b410d8631481888153029c0548360988f02c4057836088772e9c21d82d2988b09d41294c43906609e445d44e1976a152c2704c3790b227645698ab515591ffe0ac804e8f7b2ecc3ff8c590f7930d6321864705ad06a60d481a5178130ce5d887a518da1fba4cac99510a60e52618c679072530b62be8161041530ae6db868b1bca379c5008dc70cb130a610885af8b5e0812613c3c701ae16825abcb570f3109fe13f82da984b0c6c37846b98bc21ae25ffc233044e1daa419c83317612cbe5da86af15a61fca487c90f17611ae63f086b88d133ecc3444835965e1fda410c835104238b47178e2517fe3862610c3f30a72149a60ecbb3164a17da493c86d154523b65d58b25048121c63218647063d21a64768baa885b10b44384411885a21a21ebc3d7082122de1908dea90e322dc4384591916e3e6a20cc5911e9a3d8220ac415124e106476f4c01882a3b6a57fc4151db116462c88afe88573d942154bf196c22ec210ec21d174d293e5b28205045a293a5f7c60717e12f4600a8bee8df31be45da481b8e36206a519c2af065628ca5e3c8f317a10df61be8bb480132b640044b018a962c02121cbfd0485131e42b84c692b31b3c4ac492d8af224b2448c90b1121229638f860f11491bce5da854b0de50c960068324960f0ac46004463809a2f1a14dc3fd053511764838b0687f73ebc7d8845d08c505761fd815c8c331c5c30686190c150c264e0830898331c7c30b860d11491a2e3ad868a982f08cc3eb84de911322245d3470f8e1e2eda5e6c71717993056119822915913046436886b05ad303e5a78790981b19e44dc839887770eec5d54c0b964e1c92604cb530e493016390866a9807205c59c89348b7716ec5d84c0187f228ba5fccf6308552fd62f086f097e710044f6852480a301440164bf185ae0c6c354871517b92fbe4558a2e889f2ecc255844f084d2f965f28bb697db1f5448f4be9846608b456d831b17cf177c48f4be591e62c9c5f1c719148d2f863548bdc97bf2ec44798b530f4d2f5e4798bd697bb1a4c346437f93da2b441bf4bdb8e1e2eda5ecc8270ca60b6a5e7cb5b179e2ed25ebc31f17a12f4e0e08a1a97a32c9c5a3c719168d0fce1f983f505a503fe5d580ff0e912f3e5b08b530a4e0f9c5db4bcd8c1e0cca5e5c3c70739038e5d480e117b6038a5e4c6070c551e563ca8868978f052c0cf4bc58bea2ed255ec3df157a171c5008dc6977f2ea40708bdd0b452ef67a88bbb95fe3d7c2c84bb980a60b4a2cccba900aa16625d7c7d70f812eb6395872905ad2e967a483711e952e8e010801f01f62e9a1d0cf41074210aa2d4c5630b522ed25d0cef5182a3bda5cfc90917612e762f088be9737193c32685c8941726e450549f18daa27c45504b99909e2ae455544a79062129a5cbc18117b205fa5cac76b18821da2095cbb508aa04ac4b3437d95a20df25c9c14f02a60b4a060c0c1174d2e46569863586362a8207fcc4d0c6903e622880f901fe0b3a5c7ce190ea6388471b43d5974e34e41ea49fd8d0e22dc4fe47eb80c622a2004c7eb00112e3622080ab08912e2e0c4826f0a0d2e26313873109c52e1e481890705ad0cce48386270c150a6e199825b053628ba068c0d111192e1607680ef07b611aa382ce3d0e0a3864710458b8b162ea23c1c02d05a512a63c184a905b5118e2318bc08b733ebc7d8846d0b711e3e716878f1c5d2e0e108817a8a3b09bc3b5851d0b992df67aa8fb51ec63e9c2158abb916e3e623d5c7c515761eaa5b9cbb5099e11025b4cbb5099e112252ec46514ba2ed25b2c64f0c9a0b5a5b1c26506b92d7e1a9855e922313c43d2415d82ba24425aac9b90f492d1e5a98b1a86bb0d8c5f1835c968b1f5c3b247f9976a1fec62187f88093012406f4087810e2e9a59ec4a516792d0e537800305b12cfe3908b2716352cf601e817896772c9c3a44b37905a201a599cb2516352cc64dc85bc965b2ad447f4b2b95ba0dfa594c2d7097620b458cc855100d2c5e119876c962b276c5a78b1a9627015c021817c895f192c2578ba682372eac08d811916251f1e5d387c7006e02f2589c749164a2eca34bc11f02f9018e1b9806301b9047e08f869717652c462a587930f352c3e1d4833113cd2c3644f8199057a0b6a583c64512b52c065db8793176224143924ab396a21e5a033c0bb00ce02f2260c57d1449126624c84c08363376c6ee81b103720b62045c179011605ea54fc6b10d5e111254cc0ed01de2f0254bc0b105b116565db85390b2926967d1887310fe156c4988fa71f6a1a1c359859316fa2a5a1eac30307aa296c6a44407887e280a183cab31b8e2e9c1838d391b6e101a498ca9f1261219e54f89a48d432a7c35047958f2a219a2ceca9f0b3916463ca85908eb72acc3ad43af924e0eba208c9270821105649384149073249c41c432395660c8a0abca991566055a190cab3064116ce5598a990b652af65598a99080d0f7e5598a9907bd0f565598a9907a9) (ReplayFast.packedGroup 6 0x109c5f5842085ef12c429a82f6876308b410542f78762086c17b412d828e04b26bec03d09660eb457682d49af713c423580e0980b2edc5bd8c049af3237c31f82da85fb0ba417e4d778bbe172218acdb70629325e55a8c969aeb00146264181924a060408f85f69ae72e4c10141c3828e070a6b8c23501b9347e4318c78834b069468f45918b223e9a6b7c11905a5347638a8d1c99e33bd477b88e119e1330e1088cc28bf306342fc4d6d9dd2353a6b0c4011ac135ae6af81051ab935a601882d29acf1aa409a4cc3807a330a0cec19d1b8d03f607e80f895030ad454043158b8e2af418a8dda9acb0c7c18d87609ac73d543ca8bf9157626926b0c3e710322eca6adce4f07c135667d7865f1f61355e6f28cea98f32a9463c8aa09aab053c0984d5389d637726a8c60f1a89353e77f8cee9a9b00f45c14d4785d231321ebce3707ad225e01f803d112d351638b8a8687af3ba472583d71da9350e5538c4b1555350655a89d91a52312c5534d25909e349269fc4751f6127de42f8f550f2a2fe44fb4d3d8b8e383a69dc7db17e934de2e3869a8d6b16742c9c6b50b2534d677f8cef1e4d34ce6ed8ddd03620b9c3814d2b95763fa46954d3185be0c6a591cb23163534be72583d69a5b171c7078e209a573e9c7da8687159934a64ec881893ef21cc55d847793ee219a23ac47508ee0b62693c9d90cc134964ec8d2515a2312c40c4d2595a21982691c4011a4319845d94a6f9f5e29bc7d84d1f843205ea68ec6ad17b9346e61a82d70bba0c9a686c817156a3432317c4630909070e0e1812c89a718bc2694d19976a1a9c53587fc9a2f01bc20f4d15964e298a689c9a110b2266a688c2d7114b18944524d0f8ca22362686c6951445200e3e588029a17202c59b4d09976a2d6c5ec8b2e9a0f1c5438b82d6980b2edc5938c049a0b216455646378c0218da64ccbb7065a3262534cbb5104e29a2681cba9138618a4334468d8d521a3266cc4270846150466c4a6994d21ff2574cbb112ca2ba2680cb810faa1f0267fc719175533f636586a9157d336e4188cda99f7177c5f7488f8bbe0c9a134c8ef04d1203e407888e99f32ad44278aac99ef36dc55e470b938e1e62381c7030e160b6a339c71916a22f6a2a2c5450ce533d666d8bb497cf12d45f34cbd997a2ec2618c9b9186133ce53482da99e3235c16d420d841a088410246df841a1b7a65ec831197923563bb877509ba235416d4cbd9762270c3148b5b18651ace3598592997714c429a8bc099730b5c414855e957b32e46938abc934b32f44d243079a4e32e41834931997a24c2433ccbd10cd200e65d8802908732ec421459f9976167a0abcd2702ad16ce6938cb90b650f7e69383de8607349c18145c79972171a40eccb91039002e65c800b1bfe385a2adccbd0ab5164e65e859299df32ec78a4ced997237f2675ccb91bf533a665d8f1699cf1b3c55a8b7b13c2213c2cd4ce59386175c5064ce3896a16b231bc9c30bba22ea269c63709a6142a670cbb710222fec2924b5d96ba30ca66fc3c707250e163ba838499bb04643f44cdb96b62cba01ac0351901336608f874899af270c34e4cd5890a1492566ccbd0e122b32669c7450c0929be32f82e714dd33463498c1c999f1784048891e8ec727b43b14ccd8bc22b6c37a4ccb8d361c4638883d6998b00f46624cc995722a8a663cbb7164a3012662c119198712cc0bc4cc1956a27845514c71812231c208bc127022e1fa265fc4010b9211025d0cba11dc132f67fd8bf11ff932ee78583311e191c1671387048d6f2edc5bd89ed0f3518ee143863a835f1adc0d78c65113904b608c812c997337c438d8df2996f2edc29c832d0a49327e08985df193d1c7e5db871f0a4532d62be85fc9967015c16c4cb195763e9a657cb810e6b1b3c3b143af8e6a0eba656c22902aa08442bb820a99570e6c609839899530f1c1cb4ca7878e0e6a652cd271752352c52d83de994715e45014ca185ae2e1c4034c9f8c0216b264ec90f120a0e941cd43d59a4e0f52463c5e11386231a64dcaff1dd9326629c83ed0b2a2fec4084b1992062c62635c3a90731307e42b885d05ad1c7e60f85288e3b1c7438f82d695532aa46358aa6992f2b4c4ec8aa6992b1b543464c9387820e8c1cb49518fc22542648c03f007a2272647cbb305b209942734c8d974e03ac6124c8b87ae38dc7254791859e2a7a3aac7910f2d09fe3aa827e916f046420f406b86b601ac1b14131826204521ebc8b707ad0ebe45b83ae87c322dc1f04837916e20da1a4c8b7069132265d9853907ce109a3c8cc4f0f21321e5d982d3023213465d98915059e140a266c4cd09a1321656d831b1559320e4f68ad115553206026802c98ef09f437e43c986c60d7c13083c898eb14cc29b81a898e326fc48f4c6f8a6e0bda612cba7006e223231acadb0c692f9e26485d9104915765d480550ab92c5e5db8b7f120a1e5a09ac137026a17846124abf93ca2f723c3ce3b0e0a1d4c3c34a5d840a16bc58b465f94ba2afc16c4283850630e432f486590ca2f9a5d6c7d5175a0b5c354876e98db17843ed826a91c33bd44708ef696872afc5a1497b92f631a63f08ba88fe721942ef88ba862f2ed43f98c770ff90bf677a8ef705fa0c5a5a1ca5d168529ce5da8a73099a0226044844a98cf02342134c638c4a198a539ca731769)))) (q (q (ReplayFast.packedGroup 6 0x23941a14e4d859e392e13b844a95ab213456a4c6798ce107a724c4e507092d865b08bb099b71f5c66d4e47937a062261dc59f108908de11b845e83130624283444384ee110a4f9c14d115206824b4c7ff05a50a1e1438de112d1088611089f28ccb199461d859698132edc3968c089c8b05842be849698172edc3908c0a9c8302bc0538bb50266111a71fc833088d38f647789a2979b19345e64a1f976a3e8c2b18a1e9a2311a46884e399402355a226c543025211842264c51825206823b4c76718a21da271bc5e300aa198a6c5c7d70d752efe5d480e9177d23865da812908aa259a46bce031c1a362c5d5483d8af62dec5db44a99dc2210441e8ef51dee238477688d715fe12a471ace3707c138ce0a282d89c6310045504db996b636e26ddcb7b13f227ec6dd4dc995fe3722717cab5109e350a716c7bb0f7e2a82715c03d075a02f2714c7cd0ed9388e314876a9c3f2dec5eb4e1d974e34e46524e1b8e3625d252ec2110d821c6c52e4e17823e2bd2585cb0b160a2a8270ac01b1c2937e615d8df89c2b006400e89d29c173c0c4214819909e2062704cbab0b661d4c1d74557976a27b42ab4d7790c635dc31a423b976a1abc328876504761db246ac1c912e9200e7708701100516264278de28aaf2ed45a886af0aae2b8c328823b8476162210cc2190179234e46988d49a43100469043a387460f0c1cc4e079292378a4a1c79f1285348e38f8d230a4534861f38d209c0308cc4ba4b8f9c1a2e3a6e1c6290f4d26ee21f8dc28f3326ec5ac87e30f3128be1578a2e944f2aac2b286d1063d16262c48a2712d20b6a6ffc3070d35100e30e876e862b2ea46a483148653100c19449cf90b22e0455241b7939e17640db45cd8f4e31742e64dfd9702192c4494dfb8d7a0ec26fcc2b91be537de15c86bd18591c565d587750e2a1a3c3a54df58a822c9c67046cd8faa1c4c6eb462d975217844e186cd12f618b461a489d830a22726f9c6bd0d8137c631186629317270c4c54af19062270c5784def894a3622631c3e108291b363ed86c90d9a30d46314d89807a36226f6c9811bc537ae25a88250bae13226f4cf51085531c65d487db137e31c26f3c155185116ae6008eec85fb3d4c215423985fa08e20e2c1c50b55379610d8c6e9baf1a8c3ba8dd6934725944d14de3896a28342ec85ac8c7b1b3431e4de198721dba061cc91018506de0db86f69b171a646c546fb947223ac10e80870df5105e04582d887bb0f7420b4dbf976a1abc6df4ddf8d2e1d226ecc6a50ff90c5e41383169baf1dbc61c896a9bab2e3c6974dd39abe31346ae4ae998ba2ba26e8c6130c4219021eccc230a4902861e780a107b1203e4f1880e876308440a483b09b9b0a2c3204dcb860619626e4ceed1b8b3c0c6564dc3874a0e526b9c337067235ca6e0ca4d12f518be3178394992b00f41d680ba8e532ea462683850bae165a348c9e50e521a4434f8c949a3b3b2c68e4dbf976a2d6c41883169aa71abc7d14d519e863d52385cb590e1506d66ed81b51bb934761f187011a9d24be5ac892e99fb086422847f192ca1fc2676cd531bb533a65c984de96873ebc5a18fb094932d4c5244be9853610f416947039bb61c0c6ee4a2f866e28ba1e4c3b9079120de092811117d1105641b841486930d2420a4839906e20e22adc3491071100e2ad840287bb156c1ee484399d2210a675cce91e5932b66748f2a86430c8467643e19ca20f8264fcde719d530864d08679135e0e62608cc21176d29866088a608c671c8c31946738ce62eda407c8f1101d2f460e08cac9467044464f48fd80222f422b4c3e5029a127c51e43f591fa35420e1c3f503850bde2b482f693bf277c68e41af8e2a33f20cac195035d0fa61f48a328243047c0904471806e03ac0d3804700e111be237847108d531961f98c649b7b0cb46354ad593422b526ddc5c3183e2a92070cba915320382395c72b0c4e1f542aa4049975203ac0244d8f8422363a6dcc6ad168917462e885c49b6b1f5437c4d759abe35746ba80fa8df32ed45ad86f89b670cb41d489e6968b18a45a2427384e6094a6d8c5ad13d6178c33c80dc806b0aa401a49cd8c4e27320a5c14b028e0b4a6cec5791b3a082a01ac14b006934fe69f8fae9b5f2e044318aa097ab2d6c3ea8bd49b5b1f5466dc7130f8127fe3678b5b0faa1abc4ff8ac90bbe189c2e4471199b62ed2355ce370e21145e35585169b573ccc79e4da9838208a43634da797662ad440b85f698cb14e42198ce0912b227463288949b4b26e44f54637906218da6d1c16905ad344e1d4843f13cd224e4de8d128df31be46844875912621d42b24da18636137c3138c149b3f27645d9853908662fca6cec579038e27a4242839288ef21cc23b4d9b87e633826ccc5c70d31365e4dc87f2965f08a40e089748c4b2ed45ad882d13de2cba2c5c6250b1536565ad86290fc22f563578ac882fb05fc5ea817c985730ac6754cef9e0233ba6c9cba7007a084405e4d91823e1d2a498cabb1261301620083e71809363e5c9878c9b1b08440a78cc49a031b3c6804d8b8ea638da6c4c3ad05a9361e1d2839a8bdf2ecc25983ad007a0a742f78d8586220b526c1caed1459358e4228f411ac5359e3f08d669b030b3c29a481993c2206218ac5c7062a37726a3cd5f1aba351c07d4d7f90da21ac5f745359766) (q (ReplayFast.packedGroup 6 0xcd40e246c98d921cca10dc21b11c91cc648987308fff37843b646658cca2ea2160c2b505811f9e15b87fe8e171f9c38548a587fa28ba1e6c8f511490ece1d983cc8b6f16dc7a44c0f981e2eda2e7c125026e2edc5a785ce8f67007400c81b0848f008c00f81b081230244123879d0f661d32561c8851d9524ae561892a92632ecc7ca8930983f00fc05d46c59336267c3624b61915205f2589cad119f12c465d58bb30d2a1c8c450863b0f79029615782b50e8a0abc06b8b93026101d64f08c3c804f029401380748a772d8429d442b88563d447a987471e3e20aa581c71b16c22c0c291407397622d6c0394afd85d21e2a3c9c793160231ec3cb4a97998e2eca28bcadb0a2e2ed24e4cba708a611ac3ae821b19f925161138487042230b415c82bb0e891f762be8de68f0b228c62a477f8fba0c22394c0f90eb91a5e1598ca68d1f0fb44af425184a2368a30dc6791955176e13285348b6f3d2c5d289c889832ea42ed86470c35121e2be8a0288271c84592879a82172ecc0438085059e3362014c02904222e9a014c10b19ce3ef40aa89050afa33fc0858029129a25144868c73121e242c10182050b5e08cc3b584e30d520b5c60f841304662ad44f08fbd040220dc3bf878515b60c2464285b71465104e5d48c73005225347de890519fe09bc3b5857d13c225144878ba714062c3c42982b905761af44118bab0b820e1434285d7151a22fa085c10b174d0a463a2878c82c30e145d5410b9f7a00a44a68945120a31cc48783a902c232ac2098fbd176620cc243848d092220c4411810b1f7a1234248848705760ae41598853175633fc5d988e5078613041488bb48983082c3a2868e82172eac5d48bb519fe23941d48fbd0d2e13043eb875d01f2042c22086b101fa1dc2209c57d07290d361a5834d084d103e209811d081e0d740358a9681fb1dd439440f981f203f407b82ce8ebb30943ae44c1875213042d782330ed609bc1c2872900061d7644482ce8d2f111c22586b103ce2b245a2823309811a3e4be838517290a4660a82c90d62111a147c28f0522226a100c57d04011a363ae87ee80c72ea41e3805500c5124e5d983e508a2140a0b0cfbd09262bf450140ad875202040f580c106be01b4056413581d22222014c02902c23a5c7478bab04661434354890d121631cc7de81af0c662ecc28d884f15b604d47038c15175100a674b890b120a3ef42be890d121e2e9c4bc8a03161e19e4429802905ce2b6c6f186331755146e1f2857d0566394a100c2b319bd017e56d8ce280533a5c286890d063e242c28d831b0d1a047c35482e11f7a15f474788530566125423f848d1146335c5d48adb175606bc3198bb30a06381c1678b130052017c04c8e77040100a62d1803900521a5a054cc470152111a0f5c3a901020d6a0b0cfbd1d360acc74b850d05c2228c15d82b910a60584486831f1216146c2be8e8f18e60c6c3548cd715b61a345d48bab0d1e381c0f587d50dda3a642d68681172907ae11684e30ee204cc72b874501321dec3a08b7b162207aa703c6211c0d3a6e48789051f7a15f45018ba684af095c6224e97920a3ef42be890f1d363a5c5d34e9b94062e9a74cc2290e8a080274bcfbd0566243c2be83a9181a3a562ef8adb09f53a4e3cd86850a82323a748cba9138608cc113865504de13a231bcad10c6d3a3e5da89ed19e937f64778dfc9d133a245da48e391c62a920a8c5ad02a22742653c3a9194d3a2e7458bb6962f2edc58b890518f63022078c66301e219ba746cbb716fe2414745cc0918f62baa45ec7210f472c943d141c581020712149c293057a22f2744c27709c1237626e871311b93a1e7da8fa715762fe4742cdab1ead3a0e2a08b2519c130f655a862a8113022422044f78c9e13dc3268c3d17561c8473a8b5317613a065d380bf015211aa4b9c5a306e62ec4278867916a624143d2496d92da25cc5e14b3796c22d4c2914a87901a2cda398c731150d39fe1b38bc09c9711ac5c28e4a9c9b2ed472682d88e671ccc23d425584aa31125dfcbb1137216ea488c9110b4514164dc850496671c845994b69846a2efa59dcb3b175502ae0558b689cfb04cc11a81ea9cf72e9c045846b111939e604280c0965324145944e778faa138a4b4c4ff12d101f6049807c916f22dc5d94e75964a228458d4e7381020302273cbb3093e139a58acb25162931f639082d711421a4c31e4b15920a2c522c7c817156a163a472c3bd0961238e63e8aa28687239447183429ce31b4c5698aa88bd708442f5405182b60142713ce0d1c4e1e1a674c21119d136fe5da8add1b7d39be4dc8863106222ea736c85310b21682107cba7041e2232735c679137a0e620bfcab902fd18063008d1a9cd3214c6604acd8d0e2b32733c3a9179506060d3803703010b3634982cc8483047c1204d71975202646b84e6584ca22a2731c77f0ef9200e7658802959b1c2456686b3107a0f72730c40107ce369a6b0c3f71ac10ece1d98ba69cbf0fdc5b94dc3976226f46e14ab3976e1cb45594cb3924a022c6594e5d976e2de448286149cb71c6c39086c096bb2edc5a78b168a7f2ec44188b5c896312c429f4e59865a316a641c84f1572127c6414e5784521d144ba4e55894a29e2729c49f14f139465d48bb116c218a40c44e4f8d6220cc2204245976209bc12248e589ba) (ReplayFast.packedGroup 6 0x378a127c0c304de178c02384b51d262a2c2d641618afa2ea41d88ba681ff2fc463984fc8187133c3b2876b13e600144be81608107148c5d382110c8e028404d8bb50afa15a415d82b909ee214c1f2805b0f6a1e7c3d68bb111e623dc31489c308d22edc27382e1080a1af459b8bab0a82228c4c08b4504de1dac619824f096a208c07f808301fa246c48b80c28a47028404d8bb50afa15a415c84f717522ec44798bb7080a2e9a27bcbb11756028404d8bb50afa2f942b482b90eae055404d8bb50142016c2be8bab17ca15a415c82bb0d7a1a9c15982a710a60f943da87ad0f7e191c3218ba717ae0ec44e1862917ca148c59b8479048a1a0427c82ab09ed1d5e5d48405174d1a9e19c84850c0b04bc1f744f794fa2742202cdfb051b0aec231415d854e3912050cbb301422ec43ab8bb1176602842be805b0f6a1e7c3d687bf17e213dc0ae864f130e263458b8b87080a2eac112860482bb13dc5f88bb3014215f402d809b176a0cc43538547156a1d045d3821119460ae415d86bd1bf62ea403088a305c2057461a811f101a0a342fb47578eda2ec42be809b176a1ed43cf87ad0c9e261c4c6890512122e1c5db83f7080a2eac29386930a82199c340855f12961d5a3b6c76d066215f404d8bb507ee1e6c59b81c703921e145d3479b8afa0cc45d3874100b61ed40aa8211194625e442982b9057619e435e8dfb04162ea45a286290bc21bac27c8cfc8edb2edc5a986a7164a2eaa3abcbb5106625343b28b728e8336cc5d346a78f6a1efc5db89e10f3513de5d380a109ee2eca302cbf10d9a1aa425a8ac9129a157a27bc5410afa026c5da89930662280c15c82bb0976139e5db86bd07b112ee5928baa84031a042af40a197661efc05085771d162ec2050cbb101422ecc100864f0c9a12ec0508bb3040204dc5d5864f0c9a2fba25dc4c705ad10165d3864b17520ec40e481c71756193c32687b50f7625a4000860716ca1aa45ee4201974e2edc196809b176a0fdc02d81550422328c6d9897905720aec33c86bd1bf62ec41058ba9166e18a411787a500c220a416982e1186902865d980a104020cb420284bb17661efc4508bab164a2d1c5d844bb85ba191c5d48ba719460ae46fd440585be190c5d48ba70762071c3c242018f6a1e7c3dd87bf0c9a193c27b88a117562c9473a8bdd0d261d5c33340a197661efc7458bb080b7026c5da87b50f7e055411380a103fa07040de81bf176e2eac02d88a30ad22ecc10089e1198d08060df81bd114607045db81fd121e280c5d3405b8c96193c3268bab176e10145da8ba9174e016c5db849f07ca0c7c5d8866b120a15045928425040110165d988a1164a19ac5d840a18afa0282100cba717522ed426784e707521e4a050c605174d016e0d3804701d600dc02d8070813708042bb809b038218145d3409b84021ed45d887410c96191c3218db9174e0b5c3b6809b17621d04100864b0c8e190c3da8db9174e1db44e18b5b168a1a9c35882d70aee1eb40aa8405038e33743f48bab1766047c46f88e9128a214c4068deb065a224451584bb0a49026e4a28001174e08442bb815511460aec0e48dfb041608bc030c33903922e9c1d48325010225e403080bf013602d405049458e8208043258ba70aee314a3b6c5771b651d063b68ba70f7608042bb8ba917562ecc4ef87410392071c45184631bf600045b287848edb08043a081c9038e228c1008577176220c43b682010e8207240e385771736228c5d38c528edb15a467a4741840215dc5d483b1174d12ee2a087bc84032edc4f68bb1097608045db87b50f7e2d3c62d8945174d08063d687b5176e15f425d87bf15662d4462d8de704022ea21f7c2d307de3372356c6ad18be1d043b6420184022d445d38a0312f2214c33c8bb11756260450e84b513d5379e25d8bb716a215f43da87ad174e2c3c501897910a619e45d589b7143a2b446f544bb8f6a19345db864f09762d745d84de5834604740c148cf8a8214243cd44f9919e13e26f0cb81120104ae5da854b07ce04aa2cdc8630b35368e5c986c090cf3c9c7a1885f0f2a21cc74388668cc72ea411986290cc5313e4f68c0f95a22a82428c9ed15a221425efcb4f181e313c3cb4b23896a23643538a5282c718a40b145bd8bbe16f2574c2b31ae525965d8862112ca2d4c4798ae917bd041e00f801b05d22ea462681068d0b2edc4f0868490c32d4c591452990c2203a1eccbb707b214a2591c8f313c22c8a6c5cbb307ce176e5d982d9059e176a630c5410a7231823b2c6b102661d926b9c32d1ccd348611a805503412e365d9849f09891e4e5d3846b1cf20b62273c021176a04cc7208b8d0a962c043c9854109cd343608e81a302f9185e30686170c15342e0a68a3c99ff050409f8a5b1ba62ea267ec22d1d2127261908db70645248e22a89c88bcf248c2c383590bce39fa056c0ad174d1e4e3c98bb699c70aec6fb46018b861802028c01100a1306e60d8d72912723bc4494a49920a2922655cb391a19186e4dc861a8c6f044431b42d185a2398a5b4cb691751325672f8bb4990b0acc73449dd93ba2a1a63dc1551ce10a1e138828695ab23bc56a4c479c562e9a616cd8b175128be1fb8d20939b0ef46f248f5992a2e9a478c8f5139923961538dee8e6723c4685452b976e14ac291466b976e1e6c639866a838b))) (q (q (ReplayFast.packedGroup 6 0x1f432586430afa146c5878bb31142331c5d5407d974e08445d487e70afa02845da800d176e2ec43df81550f1a2eac0de81bf0e8a13fc61383f914ee1934482849f063e2a5a006c57700fa00343238ba917a22e9a006c00d0e822e9c32582b6801b02845da83f70aee01f40e0854b0a5600345d8802b0f6a1e7c3dd8ba717a22ea432586430bc2270c629832d10a62f4c2fd8541176604dc5d98bab065a2e9c1fb890b0a1a2c4463e82e10d26089209bc2a517662eac1968ba707ee04dc17086930d862c4411242a5854a0b5a15bcbd117510a9641488e6844b1ac43c288ed0f7a272c25a865f099a1b9a03ec0a1176a0fdc2bb8bb10f6a1e7c3d6807d01422ed41fb857717621ed43d682dd0c9e05cc0b38741174e314c15c86bd17560a44366898100bd01f603e82df0c9a07b43a08ba718a61e1415d81c705221d3c56d822480fb01f400680a1176a0fdc5d887b50f5a1eec5d382a5056e15dc5d38db30c962ea41598d72856f0b5c41480010aee20344258b19100e314c19d83a905762eac60686bd0d9a157c14882b1930212d2152cbe117550a465f88b530a5501f60508bb507ee15dc015815517662e3424f853901fe00845d3821104360a446d98a770c960ac415b8ba90d7a1e4c10583b50462088c1648493191204641a0807d12d10a460508bb507ee2ecc29c802b093e03fc17385771762004c3da87ad0f762b6c42782831bc60a4433c8dbc801b2e9c0508bb507ee15dc0068bd10382152c5d4852b0c8e190c4508bb3065a17ea006c0a1176a0fdc2bb8bb10f6a1eb415280a1176a15dc015800d1b661f9c326864f0c0e0fdc2bb815517662e3424f853914ee03fc18f82b10042139c3c98433068222da006c0a1176a0fdc2bb8bb100261ed43d687bb057e2b6c00642bf95b60a0c1488c5305760892152cba90c96191c32186291b66314c1d482b9065a0aec42986bd166e30342f08b4504de195435484b519710a460508bb507ee2ecc29c802b093e03fc1738adb176226e44318de2801b15dc14887ad00261ed45d887bb050608443cf8853054a003400780310f0a26e46f18afb010e0ea405d42a58f5a004c3da8bb10f760a0c0508bb507ee0894326864f0c0d0a46629864d0c9e181a112c8530aee36f415c832d0cf21af46f18b3713022eaa050cbb100261ed43d687bb174e08945db8577014208945db8ba71762004c3da87ad0f76192c326864f17522f442e484750f761eb43da801317622e9c1128bb70c9a193c3258ba917a217242aa862116b61abc1488225176e0fb429c849f0f761eb43da801317622e9c326864f0c962ea45e885c90aaa18845ad86af042200ac0aa885915a636d4329828301fe131416d8bd900421e4c5298e7b077e0a9415f8c9088eb2ecc56983ee814336cc62983a905720cb442982bb01422b746068af1176616f45d48bd108f623a41f74437870a2eaa1f7c5550c422d6c35782830ca20b6c46c882714a50a4656e8d0f146d08962be8ba707522ec41128bb313da0a441f6849f02aa0fbc0e38cdd02321ac4281843716550fbe5d38211052208945d88bb313da127c01587b50f3e1eec3df815508ea161c12f8bab093a003416e80310f0a0fbc3268b28893b10cc16986bd064a082c2fd84f103c22f5223acbb307da14e424f8b4f083e14d45d5811f0d9211d40188433081e2cfc48e8b3a88eb2ecc1f680bb00ce020408584750f0a1fe44168b64844b0a445d38bb100261ed43cf87ad0f761efc1128bb10f6a1efc58a8baa844b276c5a7821102aa36cc62983a91cb20ae415d898b10a6303425d86bd15ba2ea43c68283044a2f9a148cbb1169e27b45d3821117621ed43d687bb0f7e05545ae8c5b0b9e19ac3cb8a0312f207dc58782b9057619e44c58bab0b7a2ea416b82910d5911ee16f872b08d31d146c7423b96b608ea1f7ce1708f5093e13283410f2505865d38a75018203a4643411b9c321d4c665402b976200ac5d382110752281c0408c8d17520acc45182e11386178461a882915b613ea015cba7006e084461284af07522eac50380870afa015c0158c8d17521ed43cf87bf02aa121c6298a71066210fc5db82e1023630d40c1849d144102865db86bd0b29026e4508083964a19aa030c9811419016e3038cf88027055404d8bb5014215f42b48bb100b60ae415d8061049e1af40b0801307dd018604d8bb501420f9424f80610142026c5da857d0ad20aec15c87bf1762016c0618e8b065a2f3c27389e116662eaa030c4c50f7e2ec402d80c301fe008423480a101060cb40304469976e2bac4388ba904022e9a1f7cba704220ea401b843a849f1efc5db8aeb10e22ea45d38211191908061d48792812701fc04987e482c30aec15c8605114503fe26285da8187150429c8c0880b7016c04180a1066201865d3821107520214444806d15bd016e5d880a101362ed42be856910a6127c0aa83e500b61ed43d687bf02c2192c3148ba705660ae415d833104220ea44bc80ff1756186c3b2876b0ef6051406181f5045e08b42ca83ef00c221c40408a071d25030e314826f0b821dac3b283e5099e030c10085e301b2208c37380fd0eb905865d4822d03ee2ec4050809b176a15f42b48853093e0f9402d87b50f5a1efc15982b905760cc407f8bab1302058435e8bb70d0a1314127890b1292253474a8adb0c66) (ReplayFast.packedGroup 6 0x2a7a051c6bd0002028c1578d670ea218bc61a8bb318f22db45bb877d0bc21f546ed8ddd0e0e2e745f688c90d02142c30e8d3308f219bc54f824b08cb11945d88b4910691df64e18bb08c5f1ecc31789c3176118be3ea86cf0ea217845ce869d17da1a0441982e70c3a11e43c845b197fa16c22e9c8d90aea16c65d38c52817f2e9c3258d01170226fc2f087d50c5202fc0788a61007e22322a4c9bd17610b4646688cb05a2174c3be440d801e005c35e425384a6103415a82af0d791036615811b1b6e28042e38ba71a7232942f087eb15b606340e082530d9e214c3ea871b0a9220f40e387a10f7e2eac2d88bab0f7e214c38d82dd081a270c5d8440d881a2ec22d8c4850b62270c5d845b1973a13e44648681126614ec13f86670b6212d43518c768a9330ac08d818d04a636dc50085c7174e34e465281c115b61fac36788530faa071c0e481f11146240463c8bb31c2a15244e18bb08a932eac2f0871b09f62e744198a3b0d0224cc5f885e9059e0b9c25a881b176110365ce87d50d0224cc2f084fb0c5220a4366894b175a185c6f142539b6e30ac08d8a010b8e2e9c69c8ca5031a07043ea8adb0fd61c6c23186bd11ce1784317864b137e213462184fb173a232c46686cf170234045d581fd0d021f0c3e2893317e2152452085e9066e094c408840d176631e45b986b10f6e2ec2317c62f174e0ea2317cba708c61af400b8bfd0c5d239e5d385791ae5237e29d8a3891b30ae415d86bc914f2ec441188bb109d22864278de29123213c506444b80aa0f1c06e41e78896111c5d88bf103cd21ae196858c903f36e45c347eb8fd606341ea8c2a8fd71fac5da83f707ce2ecc200881e90b72e043b6481f909e207a2e6cbb3102629642e647eb8fd60cec5d847eb9a960c0c615811b175236dc5d38a5b1a722af20c6ce43031a34ba0c5c18b0fd513f65c084fc9097373c6ab482d975230d46f882d6904f28bc388481f956a2b6c6a1480d95da20261d683948ff306341f045cd8b9a2eca3f4c40115462ab41fb8aee82372eac70188d70382046a3e8c0d7194d1f3e04087e483bf0084011801d176614e46c540bf920e256c04381df137a087405f89a9109a266a05fcba701e202fa3e6c2b30e6b2dec4f68734843f087c1158bc08f8302f40338cb28f7b2b6c4318aa48f7735fc5e44163824a2ea43f08a61137a058a3dbc7e10c520efa3dac81f101232823d6cadb1a3d1e6e3f0862915911e5e7128e3a8f1b2edc196853907d2139a3b6c85918791d9e77087011ad91d765db81c10c591aee5d487e10d751d5e6ed8ddd0e0e1c345e1475195b62fd23a7c7cd0f811d0656888631a851cce42c8d288e5b2ad468244938f86124a395c85b14bd012e02581a703411b9e5ef8bb683cf1ac40f38b448dab064446246c997521f5c3148e468d8718a44de84e48d5b0b6c1c286210ee11a9e3eb862904dd197e04387508cab2dec660462d976e152c29543679e920d9c7a5447d880211f466445898b861622302cac7155e2aa22fdc8631bc117363db8c3f0f9d16f636a89de8107020c5db459592da3d2a2c4cad11b5d153e58f8b4117b5148e259854e89fb1b3c5698aa089ef178463844cd921a256a25dc9fb063e14344ad44af8a8214e433543598a7a0db41ac449d84b209ca249c7d106f111ee436832688eb2e1422d8461153111be5968bb288a70b644548037170510965ae8bb488472e9c00c801d006e32cc61243f9898a03fc1f8c0210f250ab65d489c3185905660ac82ad14590efe3b78b030ecd0ed619688a6868329ac6ec433b8e3607044a842c9870a120c6e882da857f27bc39942b7976a2d6c41887fc80a300cc02842a593de21ac5554293975218a44de87d70c9619a2141cba90bc2270c3f086290b2d093e3968bae844b0f2c54c41f788de2a620c6c1c102e72eac7018b8e82c31c6c390848a826f054c614410b976604641f584228107278404140cb8b9a2ec2050c78b000616da03ec2330faa0812015cbb10906208c4778bbe801b004c3da87ad0f7605545d880a1176a00345db802b05ba191c327817302ce2ea45d3821101362d4c065800d176e2ec43da87bf13c201f2065cbb30a362b6c14185ad17560ac204dc57d0f1a05940df88a3080d01f65db84bb0cd500ae0068bb10f6a1efc0158e8b03ee026c5d5402b80262ecc0508bb50a362b6c1f2849f098a2ec40068bb700fa2d4c01587b50f3e1eb43dd87bf174e0ea406587930216099422981ed19b1042e5d383a917660f9424f84c50f260084647831f18b1032e5a98ba90c5a17844e186291052242c37a895d0ed62eac0c68293070901f60068bb701422ec401587b50f7e01f4325864d120a2ea45d383a90196026c5d540cb976a2ecc24f83e5098a1e4c01080ff063e0fc203ec00d01422ed45d887b50f7e2eac03e8ba7042215f40aa82df0c862ea40b288a31892032c203407d81362ecc24f83e5174e0ea403e800d176e02845da8bb10056004c3da87bb0f7e04dc0068bb7044a2784195832f174e0ea40508bb500561ed43cf8bb3171a042c0068871176d042e5d48161049e042a112cba7042215f40068bb702aa121c15c82bb0e8a1e344388ba8826f19ac2a08b25084a03fc01082e715b61e4c5d489c318da1622065c031033e032c446409b81362eda03ec00d176e02845da87bf174e)) (q (ReplayFast.packedGroup 6 0x205c5d382bb0afe069c5db8df316ee274401f889f135a26ac5d58b3908fe12345498a8d153a01645db8bab1672047c6d387490836046438d8cd480b30164166874d1bbe1f5426e870d0dea20040c28a6d04fd0b3654d82a7150a0acc5468bb1101e054468341a7854e205c23f849505760ae45428a9b0afe2dec0d38b7b092a15fc5d38bab16721b0438d8759147212d20d3c9d1113e26bc5d38211007e04043608df315ea1c6c5db811f18ad01665d58b39054e11fc5428a9b00b21c6457a803f0eb228e450b405997562ce440b849505760ae45498a85151a2a6c2bf8bb71be62ddc5b6854d092a2eac15982a708fe2a145468a9b0d2a01640d381a309c6184c25a8bb1101e054416644e397560a9c2bf8a9b151a2a1424a82b905762edc6f98b7716da138c4d782b30aae2eac34a8afb0969155e4e887130aae06142d68bb08aaf125415c82bb176e37cc15982a717622eac3498b39101e05446888ba90f26001413f454d944613842a68bab0e2615222a6c7130e9113865d584d309c115265d586130c1e2edc59c863b176213ae1538817113e274415982bb101e16b40a8818505ae224417084851841138e5d582a7102e066444f88c909a613845d5869505b6184c57d44e197562ce4389866680b305f45d340418082016406f44d59a9e33bc5d087ca89970eb45e544c9976a2b4c2ab44bf8fc21aa432b44b7976a09e42704465975226f435d44618af2082a22dcb4f117910f621e80031451113659283d8887b17945d84369896a132456e85d910490b461688e290a150d961b483650351103619083d50eb50f6e5bc8d14877b0a9c2ba8496869f00f421e433b8b162ea2098c74502620b4a18bc853131e0e6a18ac2b30c050c1e5db88f318150bb61fb862c850b214c61e427d826e395a13dcb531c4509ce2be8a8284b31b444368a5e84a705542d7424b8d7a15dc2fe423b9c4e356a0face031c4d079e2a088cf0ab21c3a0eac28504e21bda092c125022216220ddc4bf09962f020d0c9130c2d064e67b869a82ef33445d9411b95fa16da081c83115ba1fca078c5951e91039e5d8883116a902de109856b096e31ba055cbb707b214945da840107da303a046c83b107e2e84776408981ae35ca027cbab009e35241818c2b02362e9c6db8d39062a19646e380ab058202ac20686bd002a035c5d8804f1a920c0c61586bd02060cdc0278d49060630ac08d8ba71b6e1fac69c8abd1aba02dc05580f11766064c04e8bb1009e35241818c2b02362e9c6db87eb031a34e455e8d5d016e08440558ba91abe0c5432c8dc70e360cec5da84e109b61b340f38d75011a116c230808902ee151c0738920820736dc08d818d174e34e455e83150cb2371c055810303762ea431481a10af2279a0d0c7db137a07ec0fa8953067638dc6ba8bb5034604a426d81a083770cdc35e419391fa09ec5da8bb113b233d2078c04f1a920c0c615811b031a2e9c10880ab1b6e1fac69c83150cb2371c55e8ba317521c6c078827311fa03ec6a388a9176a2ec408e89250d5e2b4c4a88b5b0326073453487de820702ac0278d49060636dc615811b031a10345d38d39062a19646e38ba90c960b0424283a917fa279a078cba304b222a40fd8924815702ac0278d49060630ac08d8ba91b6e1fac0c68ba71a720c5432c8dc7157a03c44bd8bb081e3213c56d85e11abe35740818d6b19fe1b3c3ed871b0c86196c323865d0c6213ec5ce8bb3119212d434082f71a8e1a8c3b886fd0ede09f40eb80f117e220cc51a8cbf176a17a426c83da81e318f44148bb08157013c6a483031856046c6db823b0aea013c6a48303185607540dd811b174e1fac6db824b17522ec4314818d0fb61c6c6af8d5d0cf603c401180051aea0e1435186cd0ee22fec0eb8b5b01563252078cba317622ea416c8d4704a60ba46af8d5d02062ea433d8d6b11b206343ed840d0e36135416085cb12be1af42428bb300020e4c0d78679078a30d4616849b0dde1ba407882790899094e2f08adb1386229a125cd39157908ee6e386591a720c520eac04f175235241818c2b031a192c4bd8bb08377013c6a48303185636dc08d8ba70036007407d8d39157906d67018e2681e32ed45ad83170d59013e0788d4b060630ac02781b51b6e03c46a583031856046c5008e1d0b8d06d65d5818d03821b3c3ea8bb515a61c6c0da89ff176106d65da823b176106c60ea81d901b903c60e0804f176a1c6c4a88bb0817f2b7435c404f809e0f5461581fb031902be1ea8658814718a44e1866e809f0f54615811b04a6013c6a58ba714b60c1a027cc2b031a046c6db82531b8e19642e38bab0faa2b6c3f5871b014630ac0c6811b1b6e094c6e386590b8e2b6c3f580bf13d206343d9824711822eac2a4864b0faa376c6ee870d037606d438d8b811a0207c45d381fd03821f1402786bd176218a438580af0a8e150c23c838509ba00141768bc1077a1e4a057c64b0d9e1f5419b862904f22e9c6ed8ddd11fa02bc36d87b709c61ddc40884eb01d20d3a057cba711821bc40788a9f015e06c4173854d10220d3a05fc5e10e36218c6b381f11762141405f40a38ba61b3c2d888530146214c36787d51bb63774383871b05ba0ad42f087510c5e2ecc63c863116da2ddc32186230efa2e7434e8bed0cde2324340850b1066092c699847908ca) (ReplayFast.packedGroup 6 0x75c29b866711d6253c10e8087174e0ea46de8e8101820f2c23a84448e93228433c87488eab1c4c5d5474f8b0e14d23a4cc6b174d1cde5d889c30aa51c3e5d889c300e50f8e76b83e2830b061444d46c38d862ec2386cba9137a192c383c7d706c111362a0844c841f2e9c54c820e8dfb0b4c21f8c44894b296c0ab86b90ff20ec21dec4a507791bde6db83d48c7b371c31e46f59b8a18ec2d2cba11dd101265d483c7009102665d4809900aa11ac2d2405180a20b4a372c57707da125a36dc76b0dca1da21a0cbb50ffa0d0467943d587aa355c64f8bf7015d198e5d886290cc51b565d5875319151b261b288a88d8726e411e46bb977602847a846b99402355a34dc50d0dcd1a664d9899f13351a2e5008d368cdf2ec430f87f0857b365c5d84297852e0af444d46639762270c619465d91a60e1232dc9b902a119667108e3486172ea4325830a86070c0c6ab8c9f17ee372a31ec5c71b9e327c6db8dca82cb20740b241738bde17cc41085b102e514267258bb483cf14240f341578b8e055a31dcf05195918de7828cea8c5f3c1442146239e0633aa046cc010119185e6008eee8c272bfc046460f95fe3bba304c9c91c21180e4e48e12801727240054321864238422f9c3211c2517be190800a8bcb2af434c45cb957a1a6a2c5cabd1c1d0f561ea868a8ad70f543ad430386061a2a270cc1309c115463da82d688a71b245d8423f8292114a048c23f012104c65c981308317063c0c544fd982637e2166c2cd176111860e48460850b0acc14243db91f60f6a265c29d0995112e2258ba8834319140d0441388262eda27bc6c3176104d609a8ba689db2cd43d5402b828600aa266c905161d0d061a08bb48973276458942a1845a198a028c2a100a1106e2b58bb6822b051c08a43b78eaa2eda05bc3b7016d0afe42b82be881b044c31b434f8e2e23c2185c4f717510a9e4de8b871335098e42a890313b909861548579076237ec19b824282ef2dec438824e819b380c713408b819a2ea42e582a702ee2de4131817716f20a9c0668d4906061d6c19083b9185600f4108858b1c260c2c108803d07720554252860901160982185c76d176636345bc876d10b210345d9826716f218ac25c84fd06160d3c5d3430b80ce2ed427682d506160c443e084c502a62452206ce430692356c7018e2684c7098c367855084c721642cd85e1137e2b6c56188be82cb20840b24261853e12946c9806700ae09846c24177881a0a9c0668d4906061d6c1908c2b0b16384c20d821117521c840bb8211007a05542528609167a022c08f826282ef1b3c5bd88f5010e05dc1d68d8d099a07fc0a989e7087d13362598211007a330c492808b023e098a0bbcbb300ea2ad42f9886f10ba05dc61a82d7099a2ec220dce430692356c7018e2684c700f414e83ad188e019c02b831105b236241318587083510360668ba90b9617842a88bb119ce213c56d86cf16f62ecc20685ac8ab3213c5704551819a3524181875b064230ac709858b1c860d246ad8e031c4d0f86414882c84a7084412942a787c22b6c2e5884f019a2ea42f089e1176631fc6a483030eb60c8461582a70b1610546ad8e430d9e10342d68bb0881b0eb42598211007a2b0c4688aa502aa239413187c087c327845d989ed176a10041d6803d0422019c2f78266854f3524181875b064230ac7098e031c4d08ee2068e430b16384c1a48d5b1c06389a0b9cd5b0691059611d8348819b03341ea8c2a82b32b6c33040cd819a390c6db83230642162c70983491ab6380c71340cd819a36dc19183210aa238641ea8c2b0ab205cc63140cd819a36dc19183211a960c0c6158e130b16296c7018e27082a0f8446b8d39157903363908211188e033406988f5010e0eb40ac8bb10bc22b6c3678b7b109e1d8443a8871064e12ea0acc1590afa0594153843f0739172e2e588391b6e0c8c1908e031c22389c1ea8c2a8ba71b3c3d645cb9b6e0c8c190800b1042380c70842a98066057c1548c808b8f0c0c3ad45b19c321d4c3cb459581d20214062458b8016384c4104589896637922b5cb7b13da2aca2acce131c4a1e1a2abcba91a96296c0ab45519c32002c41788210ea63814708454d94e60b622a4c8f3176113ae15484ea822b04bc08a44eb87520a8c01e843a87433e544238795074224c2271c2b31951117e5d483c708bd138649e8a1a847b069c11e448d86e619e4488447f8af236ca22fcba900aa35c220dcbb3156a307204acbb30232051c45b8e6502f9011e02385a680ff01fc04a832f037e1f9220bc55108bd098613084a5082d0bb61768bb6859b18a44de87a4850339cc5d3427f8e261f0c3a741a78daa22ea0a8c84d1bc5016602c849505760ae42bf821d17562ec43d082030d7a2f9202ccbab00b21c4c0d38bb7092a0aec15c857f1be62e9a02cc151034e2edc5d58b39092a0aec15c857f0e9a016413f8df3174d09fe5bb8b6d09a505460d38bb717562ce4549857f0c26054413f8b7716da016426984b50cce0a04655427f974e125415d82b91be505465d58ba7034e2edc24a82bb057215fc39b8df317560acc1538a85151a2a6c5bb8b6d1762203c38e84e102a101665d381a7176e2eac24a82bb057215fc6f9871317560164309860f15362a142bf81a7176e2a4c5468549195613ac5d84059892a0ae454d82a7150a))))) (q (q (q (ReplayFast.packedGroup 6 0x270c4db85c109d20aac4e842e197520ab432189c30c5219943eb8713136e170427488c3055619ec4148d1b01820b8404087848c9b2ec41a7857f1702315415c84048c6f237c35345f78dd2141216ac3b904ce0b541acc311061a02141ac45d9809e0ec22e6cbb5115612dc16944299752192c616412d837a0fac09643a58fb20c221adc29d1b0d01760e3811480770a8c2598267074a2edc196853907ce32dc1ad87b700ba2bb40a58119007610a22dece190ea619622d2cadb0b59062e5da84db17520f1c74484b70266117c0c5814b1a4108063808ee11936382c7d18bb30ac63e547f48ed50ece08043d587471e660e820f1cbb7065a078a2c4c57d0ad20aec66944218b0e10822b6cf9517661c0469f877c89db1f145e144b99d963b843808dc88947236c45b44939daa1d9a0c2cb6f0309102e25189cc8813102c2048b6087bf0f7c34542018c46169431b40218042007c00c8201174d11de1ff811688931b3c56d8c7888271b3c2b6436d9dc216ac1b644038af220ea046cbb51766158c7ca8ee11f7a02342d5836d0b3e358a1e4c211007a16220bec721092500d6259803504ce0a8c0be81eb1add00ee01d82ce86db3714380435f80b22ec41a7cbb70e4221ba19ccbb716a2104a143c365079108762a48b53048906463a98e191a7a38843558e031a6d05a60c8889c80b3233c0e0805882a306a463a88a9010a0db41af405980b205445d38db280b305a43eb8059156a05444ec88cf0e362e9c325821d0d1e0acc2e68d73176226f45ad87071af108765c0818502d2016432589d910b21f5c55a85bd0e6623044958acf176218a4153899f11b906164d384ec82d305a45d48151174e2ba20b4cd2500b1054646781c100b22e9c0a8884f15a227646de8bb10cf220c45ad89eb034e1b6c591415180b22e0425c81691762218c2de8ad113b226e44188b5b1b4a1fec0d38b23026b2d9430c40618be606d43fc405b850e32aa02cc5e1119e07045d3815107520cb41ca88cf11b21764371805b0caa3fa47de870100b23c7c7658ba702a22ea46d98ee1119e34e42b585570d7217cc2d887f9193637142f788211072184c2cf83a91e663d0442f8bb11eba3e8c5da871b00c23d545fc842d03e2323409a81851b660cb41f385390fda1bb410e41859ab2100a030cba702361e2c07586950eea03043e3865e80b72e9c0a8832d0486233a02cc8cf03822ce45d886e3176a233c38d8ab5109e205c03085dd0d920f3434989e50d222afc7308a230bee1ac422b81851582016c02c856880c32ec4030852900260d3c67d418595ca22e42248bf10cc501865d388cf02a22ec419c8ba91e661d1c3808d390ad617bc70c8753105e3b2c2ab86b90be606d441c87f90c2636cc7708c9b1c1621146de8679156a213c40b8185065a3ef445e8fe91eba3e8c38d8e030c9a383471086ab1daa3ba46a786371e823d545fc842d03e23234537847715763e4c29c8bcf0dda1bbc40d806086732ec40a888cf174e178c3d686c905c20ce412147ad82a22e9c1308ba886730ce42428aed116119367018ba71752296c6a58e191a7236dc2e5459b8d4e0182201c4771f262aea0b3c777080505462f0885917021b8c0a881670c9a004c40741518dc62ea455a8b81119e2e9c37686ef0bbe1eb42cd81af13c62ec44dc881b0c320cb444f815080a30a6c02848d796ee2d5a469cd39174e0f7c6eb8d748e0f1c1c5d448cf974e17841d88ba8877b133c1fb83bc918305a449348bf89e22e5236dc7130c421ddc36d4619970e18620c2c191030919de20089e10a55198e38987d70cc630bc4db85c1116619da45ecb7b13c22f1a453cb8116ca2b5210ec9810439227e1598e668df700dc37d46c98a521b221dec14d077919a63388668910f360c455483b87ce20ea22dcbb713b6143422d46198c320b5a42acbb70c2a213c486885489ab135479348759b9e1ae231fcb5b0c7d21be5bd80828a7b1c6c3908cb6883b14f420e4855976e2dec4f685cf10a11fee42a8903150d0df63908bb684e32ed44188ad10ff609c41be486d940234f2433c1c31ae20b4a421c7531c691a3e15985750d1d20fe22f82d286c70e941b1483d816214d232ac84f0ca920ee196853917a5005e00b801515da26ea41acd4f0c6d20b62868724904b221c7654811976e14e46cd480f956a181c55147fd97660cc4197843f0186245445b406b80d603fa036c06d0b091fce4708e4c8fe3380c71347eb854622d23e5cb25149108de2a383cb046d1ede133853900d51ed61dc808106b50c4e2d583128f673d241b78f4a8c2f3b5430b46c98bba34421b1c2670a720d8c03586c88deb34f46cc46178c2e1bd23d5cf1f10cd1e9656889f08efb21cc6e2877c88272edc4ed841286c7099c29c836286b7099c29c835a89ff07240e384fe8f232ea404b80e90b451e1e5d983f3084d011e00e801b175211ac023448f88021b4c2478aa089e72ae4279462b9572127c31546bb8aea326231dc6bb1f2d0c4e6e283130c751df67a08b7d15991dbe2a3854317811da613382d4884b10041f284248eb73cd479e41c5838a2ea23acc49f1a191d565688e6e8e9314cc293462d9daa183a0f1c53919c103760f181e901b908765db86cf15b636fc517884f12fa0cb43a48bab0eaa1f545db832d05d21dd46eb86950a9618b46708e830b1a) (q (ReplayFast.packedGroup 6 0x8440038bb31c2a0dbc6a585c71b6e0c0c2f981f514022edc3808ee10ea638642f7882f07523c7c5bd8fe71eba34f471085bd082a21042cf834b07ca133c24f815d09720e8401480c307f102363a98e191a7a38842de8415011a1aac7018d3686df213c4be811a86973f9c5db808d0d56380c69b4035925a00d2130ca43148a16fa10ec2251f7900d6130821d197a00d219bcadb118d08762bc8db3176a2ec41308035000e2ecc10e884f176209844e187d70e262fc456d8094843b21ac42789c30c521f5c38983cd1c3e087436b86470bba1712170c84f138618a432a89710b2d0ae63378e4f02cd09864968ba904c20b041e3822d029208446ce42618af22ec4130884f0e2612844f587d5056109862bc8bb51752001c5d982610ad20ae4202426197520b8419b8261058237ea130c84f04c10b865d482e1078e0b041c982af1bf50b86427826184c200d47ae8e031c32352c2e385ef0ea620bc7658db7060617cc2d888390e023b844208fbd000e2ed45d48bb11c1a16f42ec820112ca1284366899c85872ed426d87f284c309845d44225893e228c68541f184ca102201ac03508fd01e603c8144832320f45b14177975203a404280e300ca2b7a01ac92d0af22ec401a8713109e12844f587d5056100d62bc803482af0214065837115bd03ee4e1884f09f2176c07f82e915722e644488c191b7502ae4198444812b13e42cd405d991a0fe201ac00717662ed41f3853d03be213c29c832d07522ec43f680350ad2138430d83bd092a2e3401d8ba90fae1a9c4c08095151e017204acba90fae2604353862907520cb430d849f109e0b8410885d719ca1f0416d8a7d116600fc14b87ee806b24b401a405d89f2224201dcbb3093e0ea4010846b012a0a0445140358d9e15ac6db83d50be616c47de800717662ed41f3853917620cb43f6853d03be213c07d83a918a600ec01a87d7042218a43b5877b028a01741ef879f141e222c681405d8422077c5d983e70a720cb41d48177029201743368e15157201ac3e0825f015a35a201ac3a9065a0e646298d390ad636dc1ea85f30b6238642f7882117660bdc5da856307ce3e8c3808ee10a723c7c7ae8f951752352c70e83a3079621b4252819112463ccc01a8e21082a12e42d585351d9612a47a08e0b1daa217c3b387951e4e21cc7428f3d17f22aec7d38fb50d0e158419485930b3a287c7cb8bbb1ea23d247a5834b06de0304075822509560fe201dc5ef0be620845da884f176614e41968f5d015600ec02780611d961054309820081f703ec2c08db281f724b407d8bb1109e16041d4832d073219e44f587130f5e0ac207dc5811b6616040038bb316f62ed41f381e310d62fc45d8853d03e21a9c3eb862908f21dec0a280a103be03ec4c087531c3234e42b585ef105e0cb429c83d905863b2c5008f330ac63e8c7f48c4b07523c7c7ae8f95109e0f7c6a481571aae17cc3f88061107212e43098f410b3e27dc7de8a8d19ca0b821efcbb113861f5c4c086a707521e4c001859b0dde13a2161cbb307ce0cb4161880883e316045bd8d391752352c6db800717662ed41f381e31c320f5452d858b1c420cb419185f30fe21d4c2f7882f0a720f6403084151b663b846298f5d17621c0442082c31d9607c40fd822d08c2071c701878507be3ef4355820085872ecc29c82670586345c22d439b82ae355a0d2c2df038617c41694059807a0692003c059000e34921b1cdb71c110bee4bb88fe83170a1c1608bb5031620fa16acbb508ea136c284812912cd0ab67f48fa3176a3ccc7a089f710d63e4a0c8ca010321001e00380591702174a0c5c3ff031505ee17b821102920cb401e84b306c605ea151c2fb05de0e6a05cc5e10559001e02c8007109e1122003c3a917620d3c1968581073219e42718a9115120f845bb8b6d05460e8c5d8867905460f2c2718401069e0cb449687d50e262ed45d886cd1bc61ddc31089810ffe11e45a487ed0d621ba429b853309f616b4419850b0bd2110400380b8850f2ed41fe84b6834b12cc68681a505a905460a88c75050d1306259876887c32ec41a785811b650a8e5d486290fae06bc2608cd70bc20f8201ac2a3065a14e43da8363029600d2271c05915b638ba253cc3519b5128633c89b91b79124e765849288b70cb43da880c885313e4506435f8582173219cc9c309f50c1e4e188c280b32ec41a7892d176201642ba834e81232edc5a9830680b32ec402c8091175218dc4de835f0851024615983a909c635cc746405997620ea4048845b06720cb402c84a0872b214c4268394894320c430d8ad109f5116e22d800d17620d7c156445b976202441d4845b09420e5462983311d1512865d882bb057237ec1a7445b86be2ec4746845b0faa2ed41fb828d109a0cb45d889b907521c4c1088dfb04ae32343c986cd15b6017c0948c430eee188423c8c9488b72ec474682b9080902465c0857f0c6e0ea45d8809116b61c4c2538ba90d4e36e43148b810afe20c44e184a106be0ab43dc8647132a116c17042b196b618fc15844a7894e0d3c5d844a7970215fc1d484e3176202441968c5300b2186c2534091970215fc0488637976236cc1a74091909e2dec3268bb10afe0d7c156879d0f722ea44e18bb507521f5c5c08713176e0fdc196863705c214ec04884e9151a13e232acba90c52) (ReplayFast.packedGroup 6 0x14e405c8721006a2ec4482818b176a2d4c3eb86290ed6055c3bd81450bb502e605c829304223232149cbb1006a0ea41498211125102e625b8bb5000e2e341d48007176a2edc0ef8793017112de25b80b880db021403680c0817300d40c5864b01722ec225bcbb7000e2ecc29c803507522ed40038475970211d20c5cbb5006a001c5d9818b08020f942fd43f1803e0fc20c5c18b000e2ecc5da84b7093e2e342708019003a08fa25bcba9098600d45d8818b17520ea400384b689c300d45d48b7f1762241400383a91766127c5d880c307f1130e0758211184912de5bf8905176a2ecc061847587f22ae436787bc83171c4c0c5436f9152314416c418b97520dbc5da84db000e2edc5d9832d05ee0f1c0f9818b02ee11d4075859888eb2ea45da81df176614e416180ff05b22fc42a184ab028a2a643bd88bf01c50dbe0038bb306de05345da8bb71752127c2678211045a338c372403b971a2ecc24f814d03be14e42ba803b14790dbe7de8149000e2ecc1088e15006a2e045d8836f0e022ed45d98f33175208b410881491dc22edc6db83231a960c0c2f983990ac63e8c78f8f95080615e436385b103f2013c3fc854706da16ac20a845f02f610bc7058ecb108a3b54208876710e63c9c1a58f3d065237a423a443d8e9e226a168c8310e1d01365d48235115e01343c842b78e2620c456882d116b620c4568842718ce0adc68c843d0d190b4615888c4856f2d6c4188ad1084e231415b8a6705a112561a5849489530c4c1ee439b94020e6a1b5c44702520daa1b8c08506e216121b5c2d906d62d8a252c34b1f6a125624a83dc881721ec20544a187c234aa24ac687062511d64fe8312881310bc204446386b60f72230c87b07c2158c7d043df9f2e0f7a22fcee110821c0222dcd3900b11096414855287630f2479e8795076210264398bf9070232c41948fb5081110664398cb108170e047da83dd08131a1c1ad44059ea210621f0cabb10f10f7e55d8fa8879b3d0c7ab43c99e8221221d8cf411ead0e962f7882e8017002c41743a1903a20ba1ccc5ef10410e4e005882087033f9c43f435b9fce1aca1a5cfe910fd0c5e7f4870886273fa435942ad810e182a154c2ad176d093e4698e1c83cf16040f3423789d62e9a0fec149079107e64358bb683eb1c643e541f38ae208da0e9c7d911ad06c61f6842482c7127c27941118222044c0b141a18ace102a0aec32b0fd5056e35d8bb6827b01642f240918e4e0682015c13d00550236189836c80b30f542c54049853a016201ac035176e2ec40488b7b0e42185402484cd0afa2152024cbb1006a2edc5bd809113da0124046840d0d36145c5d88bb70e422dec30a890d13da173c0038bb3109e03744284147858200dc0a382111c29051e1d48147042210ea048c035176e2dec5d88091011a089c5d88bb502ba04cc01a8bb716f61c840038bb307520fa40ad82c1025a04c43a2843f00f6074c032415b82b607fc19789e682bb001c5d9884f176201244e18bb5011a00d45db8b7b0e4203740ae887113f61b3c2f08af30efe2b6c3e187c50aca2e74441850b064e2d0458f882c82bb2edc4278ae081bb04b41f2857d0b1200541124049806a2edc5bd872117622ea40248b4f13da18542e78c5b121a0ea42e180dd078e1a5c18b8ad1154103760ae804881530844507409b88022454257832f03d502561978a1880932ed45d4808d000e2ecc0968149042201245d4843f08c601341c5838103620ec2024c049051a026a024c08d000e2ecc01a8bb70e422dec5d88b5317ca01243a98fe71b6e2ea450c8211176a2ecc0968d39191a0dbc04a821102920ea413382a9007a12cc57689150dfa1f0204acf1f0e023b846a585c70bde155c71c85f310422ea452d858b0e0a3b2c41c88410b3e3ef45d98bb50ac63d747ca8e030bca38d425c88470f2a269455d8bf91eaa3ccc7a04049976a2ea4024845f16d20f1c02a80dd058610041f58c5b0fa1023601a8bb716f61c845d88b53011a1f5c314876b012a1adc4f686150b9e36e439e890d0b86129a04acbb1006a02345db8b530e4218a43eb876b012a2edc5a98b7b0e420cc472c81f3181221c436b873d049d02563bd8b450d622f941d48b7b000e2ecc04a89e703f207fc0fe8065976a0fa426d83a9176e0b040a2804b022a0b4c04087cf15be019416c82650152130c200866a83e72edc5a98b7b0e420cc472c8c0910e21d0c25d4095976200d45db808d16a61c845a2884f13861f5c3758094811b2ec401a83a9176e2d4c5bd8721175202344f686150b9e316c48685c302ba0f1c34b8317189d057601a8bb1176e27b43908b7b0b9e185448685c316a6316c35b8b1f16420ea41d2885502ba004c13f415d976e2dec285884f10aa186c4f5408d9f462ed43a98e191a96171c2f7882f1752296c5d8803517ca3c7c5db8b5316f61c847f38f5d000e3e545d98f33011a0f1c2ae822d0b3213c403180eb14022a0428d8b9502ba3ef43bd8ecb1a7205142ab8e390b6e17cc2d888391b6e38742c58e210b7a184c2cf88450f2a15b43078ed50d56380c69b415d9766099c25987fd06b5023679987531c32352c2e385ef105e2ec401a8be51e3e3f9c5db8f5d000e2ecc0ae857d03fe07cc5008db71c2a0c0c1b785f30b623874046415d9e6636dc70e8bb1006a2f945d48bb50292))) (q (q (ReplayFast.packedGroup 6 0x3cf401a40b78172218c5d8804d15e215e405b40e38cba282a06fce4917fd03765ba8ad70e1502de5da8bb1009a18a405c88630162270c003832d06f60524108803d016e0ef4360820d046608bc064871b038e07240bd80dd014e2ecc0fa8607156a037c44385e3030e0a842cb8d4d172e2664446867d020a19fc256811f128e2aac1e7822115ae0f4c1e882f5024604245e18121166a23e408340df845e02dc01e821102922ed41dc888d016a05446a684ad0ede1d2411040dd8c221172064c9c30c92177415040b9800e15e4196824304222052058c007042d029e1d68aed0739026629c843307b1025e311870080d3382c3804035803a2ef47c985910ac600d2026c007042e2ea200ecf3317623e8c79e83cd17f232c443d801d0929012e7d18bb505fa32c443d834b07ba0c4c3438fb51f6e3ebc7d88a091f4a119c7cb80a10809011e13383b906b100d643984a4803b3e8c5da8fb51f6e3ebc7d88a091f4a119c31d40138f2a1022003c01d006a2ec40038b8100262b5201dc7d9125d001e00e8035176237f40038ba9007608b40314007975200d44318bb1003a23bc5c0803b01d20b9c0038bb3008e025c2d380e30bc60e0c1c483770eaa03045da808700d230140b08df5160239f45f285a5009a12d456a80010e2a2d92023c01d006a2ec45e68b8115aa193c05840419f2a2ecc5da8fa30ac6128201dcbb1003a2f9401d8bb1006a2e0400e88630f4a0afc453403b975200d45d8801d11de001c5d98bb5180a02e411a81330a9600ec26d828702563a2472680990296012a01dc007176600d45d880b9003a23bc5da8c0510c62ecc5da854b026626245d4803b006e11c40758047008207641c1838907860f2c1bb8a1b043232ea01dcbb305ee26e401d8bb50a9604cc4c48ba9046a23bc16786f30bd22b9426c88330b7622ec24185e305d20b6405385350af214c454c80df0b4625cc1c181d9091502e65d48bb1003a00d40038bb311de2ed46028713017208b45da8ba909b607cc1e3805505ee112c1b984f101d603b407782d517e2150c3b78b95035212ac3bd80e51c6502e65d8801d006a2f345c08ad50c9e02c65d889b910b21c4c36687d515b6378c3108777175a17dc3ff40ad95b6228201dcbb50a96000c16786f30bd22b9441981a6803b00d40038bb3176200ec00e81b107da0df200ec0b1000e2ecc5d88035003a02b41d4832d00d902c601a8bb10162001c5d9801d015a00ec05c832d029207c429c82c103d60fca05cc64b17021004206884d0f4a1d041538da510f902c60588ba9004102c601d800717662ec401a801d015a0f9c29c8401065a05240f881eb07e60b0442c8b5b1702369441887a50e8209c409284b510ee2c6409a403b976200d400e80ad125a00ea056cbb70e42397201dc03b1762365400e403b815a00d401d8007176600740588bb1120a1a3c20d40ad806a0074058814917622414056841a81632edc0038bb300761a3c5db8149015b001c5d9832d00762ea41e381770a7201940568035000e2ecc42c8b81003a343455c86cf11c502b610889d280cb2ecc1328190807700745d88035007602b43908e5d125a0192056c01d176200ec20680351062218c4dc8ad1118a1d542f18065176e00d43258863003a2b445c0800717662ec40ad81e313e20e4415388b110fa1d0415285c90e3a069422e403b806a00ec00e8bb110c62b4441880ad120a2d3c4f682710d8502b601a801d176220c443189b915a223143aa85e3000e02b45d48bb7176614e41d4832d05ee078c1c883890ae2234445880df08e2219c12f853503ee103c064841e815b001c5d98bb70a722ea401a801d176220c443189b915a2231419680210172053424f8759051a234423882d9015a09945b180b10f0d02e65db8ba9003a2ec4418803510c626e456888c50076008419681d30e26001c5d985391702052410882b10f52238c0b18ab71a1a283c13282b716c500ee00e8bb1006a001c5d9803b01721c8472e840300c902e65db8007176600ec2018065803a2ec420680350e2618a45ad881f01cd00ee00e8bb1106200d443189b915a223143aa85e31702001c5d98ba9007624143908b4f1906397426281df08d6123411a806480772ea45db80b9000e00ea05cc00717662edc29c8ba9006a0ea40a482111c2a11d2032c713003a2ec411982b0803b001c5d98035176a00741f284010bf500760038bb3003a2ed401a8bb1170202e439083a907d20b0406e8133028e03ec0a48227025a04c43a284e1087e02043f2806503a20b0a07dc2c1176a0fa426d832d0256152c0e188af1c9a272c1af40dd806a2e040c58007176600745d880b9120a0ea43908bb509b6192c2538b530fae18a425b832d0eca0b346e1883306e21f2205cc007176a2ecc00e80a9976e0b042bc878c803b2ed40038bb30152127c5c680b90032007411f40b9976a02a40038bb301ba062c01a80b916fe2ec4482864b0526129a054c007176603ec00c801b003a02a207dcbb51762062c01a864b01722dfc48284c3094e218c1d48721000e2ecc09684e1059e03ec2a08b010bd220cc66b40fb976a2ec456d80fa89c302140368a75087d129e3908b530fae18a45758c090ed627e44fd87430e7a129c36b84ba898712dc0038bb3176a100c14944b7800e2ecc10881491c290a4e19680071766) (ReplayFast.packedGroup 6 0x2ce5d48d4b14b604f2058c78b000602b67a48ba5067a17fa055cbb5072e32a46498679078a2ea42a984511c7d02a65bc8905076d025e5db890516f227b4373408d9daa0db477483b11e4e353c380406d949a224a034cbe3176d016e1ad8328809b3ef42524041937a0d8201ac37505b500ce30e866880573ef4343401d925a013400e8d95176100762bc801d000e084440a401d803a071c02d80070422085c0158033006a26845d888ef176a00740e4814910b20134314871b137a0b041bd8c171be622ac45285870082037c3f6835480b70b0424240418bda0aac0b481950bf100d61968041176a2ecc00e8bb1005600d448280a8806b05241088041176638545da801d0056013426d83a9006901463cd86a9170d012e14787f48083001c5d8802b0082000410b804b120e04441dd404b803a2ed426d802b009a2ec44de80070c520524020800104f20ff410b82110bd6305c0d7819712a6293c72884408083007416086bc806b2ed45d883e70a721fb41668dc310660dc4167836a80672ed40e381c9003a0142016cf9312c100ae23f801d809a2ec44c5801d176200cc0038bb5173e24140158bb307ce14e4293854b009a18a45f88211029217ac60b80c915921aa45c3402b805600b45d88bb5003a00cc55a8b9f1206241c0038211042e213c02689c30af20dec496899312fe205411980c905420a9c38d86070c52175c34980350d3e09444d8866d0eee26dc2da83f7017100d638d81cb02ce26c2019c007029201040158007003a00b42f58227042e01345d880dd0c5203241198bb5109e270c38d8bfd006a26841fa8bd700b62ecc0568bf108f2091413780330ef2175c55882e0808315e43604035800e2ec4015801d005a17ac113804d1a72280410b8d49011a06347708ecb0ea6171c2f981b50ff2326c24980971e3e3c9c7998f3d079a213c1d487011c8638641d2855b108201a41e48e030392071c5fe871b045e05244ab82111f462ed41968db7006a0ebc401882b05fa10b40208fbd099e0fdc11284fd1c8a2ecc7c9839d157207d4658803310f61fb4299849b016602d47a48c25111210146ac80b080830bf4196804d0752001c5fe871b0bd608440a48217176a2ec44e18041176a213c5d881f5156a012c0198f9317e207e2020cbb303be01041f38e1500da0b642898553059e04a405540b19f2e3ed47d28689016100d670c82331a72213c69b85cb049e33fc17485e100bd00ce5d882270c5208cc4e180df171609bc2e082ab130a226200ec00702922ec4026857906f61b044968233006a3ccc01587011dc23b2c0038e43042e35242e38e0306420e642ad8841125a1d4c70c87971ab6326c705857902921b040278493012e0f240e481c706f608cc5008bb5109e013400e80b71762001c496802b109e15e40a486c106f608cc02784931dc23b2c72187531c32085c6a485c71c060c843cb8d5b1936025c79987010732156c4208e0b0792007438d8f5d005a21840198025065902de5d980e5016d00d638d884f138600d200ec1c9038e1c6c2bc8f5d176a3c7c3c2832d1e4e3ef401283e717663e4c3ca801c81cb0f9c10e40b98a761d2a056cbb503f1016e4278b39156a205c4b186071346016c341402d805a001c10b8bb1133225ea046c04d13860e6c67f87e1011900b6003857b02921b04770802b0e023b2c0038e430ea6380c2bd81490a2a38641d0855b10822ed40568bb307ce00b47ae8bb1009a071c0e48a01042e08442f582251a92305c7de85c7064216c46ad80b711e6013c10040b78e362ed45d983e71eba213c5d889c3004a14842888201031a212c0ce8adb10360ae445040b1862e12a2056c0070af605243608149005a001c2bd884f009a1c6c05685490a42147c0128211182d02b6003871b005615ec0a48515005a2ec40268211182e02b459c884f123224744b1831911d61a0446488cd11961704164874d16922d6414540ad805a00ac3808ee11d96001c72187531c0615ec0a485151c320e842ad8841009a085c6a485c7064216c46ad8c9b1c16084460b871b1eba213c01980250659023656d881b114100ce770802b1d96001c72185151c06085c6a485c7064216c46ad8c9b0422072440b8ab516722ec43a38bb50802308c1fb88ab1f7a00c41d4804f0302019c2498d59012e0aa2016c149011a001c2bd81490a2a2ec40268629065a270c38d80ad000e07240e387851f7a1c6c78f8ee100561c047658e430af6052428a87531c0638641d0855b1082167c1968f5d109e3ccc5d8804d1b6e013c10b82110bd60c8c2498d49182e0c8479383030b623cf43fc84b907920f345fc842d003a00945828033005902b65d98539179e084460b898104de02b2046c57b000e1b0200ecbb507ce147c7c9801c806b1a742f08adb1036252c2e085ac805b3b8401640338c523d247a58939126e25bc5ff83850d02175c183402d892600d2015c04d016e32f4003802b029215e4360402b800e00b405b8bb1009a0fd40158629176a02c44e1871b038e07240a48211007a17ac60b80c900662ecc49283e70966061c1d68aed11621e0c3e0848504a900ce59c852905ae1a4c01e83ad188e0404019402d8af200b2019c0fd0e9500b600381490d82001c0e381c904862bb4242815f006600b40cd837a806b3e8c5da8f33011a10bc5fc842d1e4e)) (q (ReplayFast.packedGroup 6 0x15cc0248ecb0ab6084470a802900363e847ae8f1f140234fc04580230b6e380c19085b11ab60f54309859f016a365470e408b8292084400e8bb7002601cc5078c831a1901e65d98b25010619cc2c084cc80e701ac00e80131762001c5db8581150613341688ba8803701ac00e8bb117ca004c5db8b5113da1c6400d806b000e00740098bb1012e0b041d48bb716a21c6410881490b022dc45b38a83099a0dec1068d1304362ea43398233045e0fac3148541164a195c3b58a3f04c22914518877b068601cc0a28679058a0e5c73684dd053a0bc455888010356249470a803f0bb6226c04285e680371a1462c801b1b2a015200dc14904223854160801d176e1c6400d80650bb5004e00e801317ca2ec2031c6090b6101565d4822d00c5006e26d801b004605143bd807900aa2ea43148b9480f305241b789f5172901960f8809a802700745db801300ca2ecc0fa8bb080cb2ec400e8bb716a6022c38c8013120a236c054840113722714041806b10c608440a480c90ade15cc1c7838900ca3854024808d176a136c17481a3023a115403c892502fe09b4419803f11361cfc25a408d85b2055c31481768027022c00e8bb70e32039c5da806b000e146c7de8563003a022c16080ab1d960ea47ae8f1f09b63e8c5db87190ea6386410881491c862ec4799808316a63e540728db71c2a0c8c04683a50b62156c6ad86130b3e037c20081090026243c1518ca700f22ea46a485b70c5221145ca87950eea21cc6ba838106520d6c3438fb519622fe4217861708b63752009cf1f000e390c3a98e191b6e0c8c1d2855b176a02342d88d5b0c26167c0a482111c2a3e5400e8bb716a6146c7de856305823d747d1871911b603b421f811500de380c0568e0d002503b61d48bb509b60a8c653806500f22ea44e9862902ad039e5d980831761039600e8bb70e32022c5d880831f2a3ccc5da806b000e146c7de8563058202ac7658f5d1e3e136c7d182110292390c17780df080236dc70a8109064617cc0b985b11ab6184c2cf80790b6e21143ca887307020ca41ad86871f6a32c45fc842f0c2e37547018e0c80f301e45da40df803a2edc0458bb116a62ed4035851b109e0edc486890b0c6902ae1d48bb70e3200f414e8bb101062d4c5d984b304ce130404d82e50e763274251408b9e3e01ac5da84db003a2edc38c87531c32001c0a48e430b022de45418f5d175235241d4837b0d820b042e38b0f041a344c4f38233074a01dc097806f1c062ec4799832116a6291c31487390b6215045928bff1ab62ecc7ca877b082a086c28d80b1028a02ac7de8d75053a3b2c309859f108a1e540738bf9085e185c6ea80ed1c1901ae072806b109e00745db89ed0116037c04b8bb081bf00745db8b510e32316c1db84871762173c4868b90811700745db80070b022de45418a0317622ea448782d080d700740358be5176101ae00e8bb7011601ac5d981f5176102361918e03064101ae5da808b000e05241088e15176201ac00e80e502123ccc2b18f1f1b6e3e8c72180ef1f7a380c3808ee1064605cc420859f0be616c46ad84b907922edc38c8b7901063e544318e0d1baa124c7938f3d079a1044439838106520d6c3438fb5196237a44be811a80d700745db8b79120a0ea45a9871911b602a420080830966099c035838f0191022e072801d176e1c640458bb3164a02340418bb0811b2edc2c08a031762243c523408b803a2edc38c80df1762020c7ca8f1f01ca1c0477087531c3236dc19183a5000e390c0458ecb0ab621042cf8bb501de3ef42b18f5d1f4604242f985b11ab602346ea8e031c19022e0038e431b6e0c8c70183210b62356c78f80e50e023b8400e8bb7011621042cf871901be04147ca814903fa2ed40778fbd042238542b18f5d1f463ccc2db88450f2a21cc1c0832906b61a1c7da8cb117f210bc1b68dd507aa383206fc0e5109e0ea40038bb5003a2edc38c821102921604541837b0436280c2d08a4b17622ea4119822f121e0cbc33c840716a618a439c89b70b82291c48a8cc501be03742a08b25055629ec394843c8193001c064837a81df15f42b440e5803a2edc07780e513da2d4438c83b710a6001c5d885cf121a36545c88273175103be00e80ef17ca2ec2077c0e5003a2edc38c80ef1766020c5d840ef81de3c7c0038e431b6e0c8c00e81090be616c46ad80e501f6041c7ca83911eba1c047708ecb0ea638641d2855b1082167c5da856309223ef47d1808d1baa380c70641099b6e0f52083c01d176e1c640418bb081fb2edc5a9850d076d03be1088bb501f615bc2b980e501fa03ba082c01d01062ec2077c26709660ee407740fd803a2edc38c8083176103260038a83175200745db8719042205245a98629015227140648bff13f227ec3a18a4f097503ee0038a8306f608cc5d48853003a2edc38c8bb116a61ce44db8adb01b903be11b8729021503b66a48d390735039e7d18bb517663e542b1841881cb001c00e8bb70b020dec1198a831752214c38c8bb116a6260439c8adb01bb270c21440b9878a15cc20b40139baa211430b8012816f3ef420540b5976e1c643a98e191d9638346ea8ed50c2e211c69b83af1a3a3c9c6a88bf9085a21cc1c0832906b61a1c7da8cb10b223e545de80830eb502a65db8b5301522eda004cb4b001102367708f330119) (ReplayFast.packedGroup 6 0x53211ac03d0422053c0a98be8827b04f4645422f95b6043c62081b6845b020419280c70189089e4dc82688247165c0918c4c822f0ffc08b413d83a6089c09e422b91aa33a2106cba91a96296c2d941058e322c545d98b4f120a27b453181511642041410640e59a72371c1f180211b6e0392075c1a91a6a037c0ca40e981d603a407f42199372040c5988ad310b235dc2e489030b060a920bfc5770442085c5f341058422001c5698d9517522d6c35785390aee04143f38a25093e17f411082030c4a092c119871b0392086412f86530d5a29a43c341058aee041427f85fc80b305fc02c824712aa35d2113ccff19d9041e6db8106844b2edc0e082ec842701f41094203956a08444ec8c7b040507ce5db84330a7202645e781f281eb2ad442c8b3901e9080e0038ad313b21abc6ca826316b62ea4101821900fa1c6c1f740f59342205c07a41438c7a390c6458e0313ad04ee0a1813f02761f840cc4221842205542fe807d1035087e351879b0fc218a44a98290843b2d4c27b421b9672268440b8e3c80c7390c6ad8e0300c508663698da0842f36545d48b5b0d5e18840768c151c35084e40d8202841b21344dc812a84032edc4ba8da3064a0cd40f0871e81432ecc1b387b301422f0425584c483fb1e2c0788acb0ca104ae07686af15ba20c41b48a370abe2994095850a83ef0c8c4258e0313ad05a61678168826b2edc5a9813483e71c6c07641c39dc216ac0e141e383c60e4a0f8c6030725078e37b8602833b067430141d38dea1b520e8c7810fed01365fc85910099072e79981ca836310bc06f87470361072e0bd80df1e7a10aa081c9b90205070e0c087008047101401141bf8f2a070a008c0111cad06563ca8bf900b5008e01181951765065e1f184d4832b3e540ca402b832e00ac254405b99620f8402d419587be11840cb81bf0651016e0ca819b00b506d61ef8461032a0f740da835a838710bc4398bf9032a32c40cd8462837f0c4c0dac19b0056158c7d08960834b08cc3ed89748347326c5098835031e068c3ca8f1f10e61d1c0d24117829e045a0d1cd350352037c0d1404d885a01320d8cf1f1a6906ae5c9847683330e1416d86a30ee106460c8819907b901465d487e1137a14e41f3875d0356206c19681f9179e014472841ab97521f8431483d905220cc43cd86a3031106a6799818a83471e5443981a2834f326c6e2842f082221cc0cb83dd0626066c6588bf91bd23d7479e8b811a6a390c1eb404d90f60132011c59110f6065c19483130336008c01541a5885e068e0cb8bf907ba32c40cd831280af3cf41e68bf9196201540cb83dd0626066c0158b4300ae258205cc4d7045602e20cec63d0b8e21d2015cfb70055066e7da802a83333ef435a41979f7a0d2a0cacfbd070106467de86a0831f382c1e4418b8c5e0f220c3c59f07910606705884480b30164382417f9a7a1c120bdcd4f1e5105de60f8ba682d3150450a842082cf0dfc5da41239afe048a058c0b1176505862538bb6806700cc5d440e78e26039a0afcc65176d026604c8bb6826715dc099415b8faa380200cc01907e101060208ba882a32dd40a840f38ade03ca00bc1bd1aa900264e380088023004400b4157963a2d0458d415195b21e620a6cbb113720a2436182db1052341c076413387ee04ca0a5ca11140a2a9a0a4c7031a6d00ee5bb803a828f24ec49f88ba828b153c5db413997662edc487832f087e01a448a8541116d04d65db87190f45004e5db8b270e32004a099c29f1ca900ee4e0803a825f0b2c285401b80362eda096c84f119a2b142d6412b8fa60ac2094c5df0c65015e5d28bbc8087015c021412597660f9c29c81c703921af42198c1104be0492091c1af0245049621a85348247181c2a84105893e0f9453c402d93c20412011c023005904861e0821e822b2edc18f80a8820f0164710410596f21db207dc297051e16fa07ac19905f503ce1d38213096103be5288bee81db18843bb8b9481cf2d6c35787d50d5903966768e0881bf36ac1e640ad815a2ec2064c679078e08f205acbb11386242c212404380862492055c3c3015502b64828b531b85022e7d78fb108da34fc23980f3011502ae1cf839c81370ebc1f1408d8e5e12fa045c0f5178101e63678ab1158e273a039cb4d0a5901ae39b8d4a80cb333c5d4405587c221ec2fa8fa2809306ec24b4029828204e45d88b530a1a18841268c5d0a39008e2b18bc4803b2ed44f6871080372dec30a4013976e2d4c0144007803a2edc0038bb313c22c9400d87190cd62ec2003c01d176e008c4f687191762004c003801b0dce24343ee85cf109e18d2014c8f30e49008e5d8801d17ca0ea400980070292089c1088209037a13845d8802908022ed4003814904223854167801d176e1c6400d8083002604cc1138209037e30a40ed81cd16a611140a289d30bb609d401181e68053004c0038149042230a42b78573109e385400e8bb70e32006c5d88083176a12bc3158d0d01fe274c03281f1006224941b2818f06ba0e2c538402385ba04c200dc0070026089c2c0837a8027004c035801d176e1c645d88079003a004c5d88be507522edc5a889ed00d61c640398c5b003601541b88629138620c4280401b8ea6386400e8bb700d62ec45f28013012e001c5a889ed00e60edc2668db706460e9472181490ade)))) (q (q (ReplayFast.packedGroup 6 0x20c41a0409f87521c04721805d1c321d4c00386f70c061e5c6ad8ee10022056c0c685ab1762023c11d845f1e663b2c5098835031e08cc70189d70e3628944dc822f003a2b6c1088bb31f2631e469389831f463234537811b034e3c7c2c783191672086c0d640918802209a045c25f0a7214d406a82f70a8e113c21880e1070e22b2030caed007a26e4427801115b6084445a825b10663a5411e88d1110a35f45528aa71766266430386110665007600e805d04221b4c03e8719004d00760038adb00220844038884f01161bfc02e8719003a25ac2648b0b1762043c4c082db104606540128a2e803b004402e8753000e1f846a5863d02b6171c0308ee1031a16ac6e3819d1c8608cc701816508be147c287822b18821f4c3f18adb042201c4427808b0aca2ae437f87191c322ec4799801d01da024438c800715b61bfc5d880ed00022c2c2b28b79063a26e457c8289036e0b6c1c28ab7172a189c6b28a330bbe0af428581d512820742048cf5d04863b2c3808ab515622adc5098db717663e5407888351b96158c0e1842f0f2a2fe41f080910e0205ec40183a9075e011c0a440919e7a2ef41ef819b03223ecc4b08fa313da28dc09584571862027c213408b8022055427e805d042201f4038871915b62ec41098b531862260445040718a42306a02ec011165e0704129813712b22b9c427805d002207044278007165e2ea40d2895904a62b6c58586ff005101765d8848517522b6c5788bb50a96348a014cba90bc22ec44e1891f0c3e18e40654011976200443678adb176e2dec6738bb302c6213c38c821112fa09441d4801d005200440038bb719ce2ecc128802102aa08443678adb16f6058c3ea871908460ea45a9884f07ca03fc1678c070186042c487890b121a06a44518c0d01a602546f640298ab2104c71889f913f6008464684c507f20b3c16c85410186140c002890d0a1a047c1c28a330bbe199c441894280232edc38c821100221b4c03e85af004f1b2c368884f176200a44be850d1bae0b6c02f88230dba2e2418d831f100a201a008c3a901ba213c3808e43176e1c640038adb1dc208446e38bb11e662f945a9897d1e3e01c46a5863d033a08ec420809117663e5405a830900ba3d7405f85651b6e2ac455b8dcb01b202fc108800715b603741d48bb1012201747ae80b5176603cc7ca87011dc201c46a5863d047621046e3819d17ca3c7c427897d1e66390c5db8719185204dc1878229012a09f40e681bd0022101c701802700020cac7138c0d18d60e8c0128d5b0796243425c80d31bc604a4173808b0b7234fc0d9824882532edc5a987191bc61e2c0a081bf1aa61ab206cc5b1099203b46eb8d5b0ac6378c3c58c0d136a243c26e814515c61d5c7018fa303a60db40df40d395b604a413540bf816a0ea45d880911766213c003897d176e2d4c06e871915b61f7424f84c901da375c1f28de305b613141d5861b000a0aec09c834508d6030202ecbb3176e2d4c38c809716f202a44828bb502c6100402e40b587522ec40488f9517661c0477080dd000e01c46a5863d047621046e3819d17ca3c7c5db8b531e66213c72187190ea62b6c108823302b61f8c3e98c4100fa28940b3814f02a612042b28563087e36dc5588ab7181a372c0788c3b016a3d743ca80bf1eba08cc5128bb717622d4c799884f1c861d7c0ec80111c06389c6ad84b9037e3e8c4f688311b6228dc09787ee817f38642d880ed1ab622844aa8d2d19160db421781bf04c227ac7d140b59766213c56d8b79120a38c402ec8db00b902465db8b5301ba213c38c81af13c2093c0ac813501da2894487850d181a20da038cbb101ba213c5db800715b608443f085e10ea2333405f80b50672099c12a85ad176a20cc1298c29026e0c3c04a824f05ce23442b2814f087e076c5d98883122a024454f8c6b059e03640698037037201c206ec84f176e001c56d82111752359c13486d30da216bc3f08719176200a409d80dc84d32ec45d48007017e2ed42f087e1176e0844141825504ce09a433a82e7185204dc127803702e205bc1d4828109a109a65d485e10fc20a0c12a86751119099e2f087e10e322d4c076825484c7313444642518d9e2ea43ed825080cb2ea43ed806481232de4048872b1ac9098655b8f950e022edc7708ac30a16284c69a8f3d1bd206d405b8bbd13da12f47ae4255909e2b6c135805e84a3270c5db800715b6213c032800d10e238b2127cce7049e1b4c614424f93c22b6c67382530cc106fe61d81be849b1c643ba82e91bae04ec5a9823317522e541e38d7a849719144cc87ba80a304444838993120601445f78bb2811f2b6c5d48d67011d06a648281a8816f3e8c5da8bb31f2a158c05b404797622b6c196884f181a2c2c02340b7996202da09dcb530e3218a409d42478e361ec43604245865a2b6c32d877701da1ffc3f686a90a66023c36f80ab093508fe076865a847b0ea41968395181a2312047cba912f6023c2f089970a0906b606288688353243c5014195920a1b0a0c1c43f1ccd00d6338803481ef1e542178bf900b72ed47d1856300b503ae6e280ea81c720d40d481b1032903160438176811f37045d4408581c60e12023c82316bd007e01e83b91766023c260801f010a011c07b80c4811f2ecc13384c1062204740c181ad011e1074186414d90ca) (q (ReplayFast.packedGroup 6 0xcfc1a380f9053214d423e87c080531c843678b7900121f6c0be864b06f21a642764023976a0fa400b851b017203cc1d48211185204dc3698b93087e1d1403f807b0102081c0f081cf0182281c0ee80bb01f205bc0b589670fbe38c416c8ae5088500460068bb1069e00446148137029e344a008cbb7069e094c016400d80220034196401d991a008463080fe801b213c003801d0d9e004456d82111762003463686cd175207046d48bd1029e054c014400d9762008c4278007003a1b3c0088adb04220ea46518c0d005600346d48713045e22840a087770c4203b40738bf116a62ed42c68a2f17662cdc29d81c70392228c22486610f7e1e844f1830514ae2eb4062888e801b1b3c56d8ba900ca34ec66b800d0c8e38b4321825d0a3100ae1d48c0d0022213c00e86cf15b605540a7815303f600a438988a101da2fc45a98d2280531b3c56d80291a82198421c867680532ecc2018bb50e6a2bc40e2815e804700745d880070d9e213c56d830b002208441d4802317022ec44dc86cf15b605540a7815303f6123c63c8aa11766367c1da8cb70a722ed45f88721008e2f4c076822f05b5008e6d4871300462ecc29c8bcf01da196a011c6cf15b600ec3ea8713170206bc224800d1b5a09fc3e2865b0e5a26044f18b490c32142c519401d80220cb4108805d00521b4c0088bb10426091c56d83a9181a01245d883a9181a001c108805d00521b4c00882131e66213c7218dc70ea6386400580630692117c7018ee112b2013c2d5807d1b6e091c00e8adb1b7e00ac765870112fa2284509878b0eee085c3108981106a062c0d887ff08f23e8c5ac8b490dba1b642c6812d0b5a22ec0a38ddd1f26232c4a5882908220c6c30680af060a190469b828b058e0ebc6b08c031006009478f817b039622044158085004501265d98539179e03b4450402b8022001c01489590392071c10886d309be029c121808f019e311a014c011065a004456d8bb1012201245d8884f003a01740088adb07523034014802b009a1c6c0e381c910361e1445082170eee26043108bb517e22d645a4853b129624e42c68e95118a2ecc31888cb119a31e40f78dcd14ad01360158e4300ba38643a98007003a380c30487971ab6002c20a845f00220124651884f176225f43808f3315b63b8410885fd15ce081c6918525196e043411b853717663e4c7658c791b7e349c7d1804d1c86380c30487971ab625e47ae83a301b6088c6a583fb00a901365d485e1043e09543c5800b0c121e5c20a845f1dc2326c0c08ba91a920a0c33a863d184a0d444eb8a6f1e3e069a015ce4300ba38643a98007003a380c30487971ab6002c20a845f17620ea4606884f12fa1c040248f5d1e660044770821104661f840ad807d144a2ea46a5871b038e090c0a981431d9616ac5098835031e013438081b114b6380c02e87531c32390c003802b02f6200c6ff83ae8053390c02e8e190ea6001c00e8e030c121e5c6ad800b082a117c02489790022328c3808f5d1e662ec44278adb1dc208440148e4300ba38643a98007003a380c30487971ab6002c20a845f17620ea4606884f12fa1c040248f5d1e660044770821104661f840ad807d144a2ea46a5871b038e090c0a981431d9616ac5098835031e013438081b114b6380c02e87531c32390c015817b10060ebc69c81928053009438d8b030bfa2b9c1038525196e00a411882370a6e2ecc7c983a301b6088c7658dbf1a4e352c1fd8fa300ab050c0d1404d97663e5429c87ed01da16a40d18fa1024a3e8a015cadb1a4e3e8c5fc842d075225f400e805d1e7a00ac09f8a0900ae01347c98bbd02961bec08d402b9b7e2b6c450878b03e62ef47c983df12c2015401540499762004456d806100922644048884f003a01740088adb010a31e45d98539196e1fb438d881b047d02164dc800700ba023c427801115b6055465a8a2509fa08840bf81a10dbe1c6c11880ab0cb62ed41228981092e1fb429981ba80932ec40088adb01221c04030800700ba2ec404786f70476390c70c87530c061e5c6ad845f109e26e41178f33003a004456d8ee104220124042804900c2001c02e8bb1011e1bdc11d8e431c321d4c30187971ab6117c427801d0022084438d86c115ce081c0a9809f0e3614945818701176226e411786f7011e3ccc3a98e1915b63b840008d070206177c5da8fa304d6310c3c582270a7205746468f1f1c062ecc7c98ecb14de30ec4eb81a718f1027e169808a810b375c042865b0f162fc45ad8c39166e1ddc5da8fa3077e06342c68e030d52070c5d98f9313ae31e4263821b1332323478f861914de28cc2ef8327104a069a045c3a9064a031c140404980c2001c427805d176226e4117808f00222b6c0aa8cb5144a13f4110817f0dbe1c6c1188bb5010a1fb40d08533048a02ac02440859762375c4dc80ed02990186003884f00ba2ec44dc822f02a200740088adb042208cc3f0815b00fa289411588d50e36054c0308991120e38c463c87bd176614e46088219156e1fb45da8085172a13c4045406180222ec456d809100ba2ec41198a250022001c11588d502b61c6c0e38061042201f40a98c410fc2213c4dc822f003a2b6c1d4809f0a72304412f87ed01da0a2416d8437172a13c431380b515b6052c63c88eb0c62266406285df08f502d629a808b176a) (ReplayFast.packedGroup 6 0x12d2007c00b001a00544f481c9038e003c0008bb316722ec410883a91b660224477821b134221641018817156a2ea40888897176a1f8431481011036008c5868934802b002c1088c1b001e00045d98003176200341d48db31342216440b8ab50406225c5da83d906ae02ea007c00b0382256412982110b5e2ecc0008bb1001a36cc10d8859192e2ed42a582350cee03d2000c0031762002c00683a9065a36cc00780010a722f3c00a81c7039227a40448a55175236543cd8bb50d620f9c1f4805117260b4c1668dc3005e067c419837106021f2200ac00b000214e4003800d1762000c007832d12b2056c1ec8011996e2ed42008ad3042e1be2000c00d00162ec4001800f1b660cb41d48211176606bc42c8ab504062ed400881c7039227a40448a551752044402886790fc218a440d8023004a092c02084650bc629c435e8001114a0eec30c85871a8a0b6c0628045052e0a540254011801a002c5d88003001e36cc5d98203176a0cb41088ae7040e056c22680111bae1c5c00a811101160222008c00b000600345d8800f1b662ecc1018bb50422081c57386c10bfa00440458088804b002c00681c7039202245d487e1103618a419689e914aa19e46d98111075208440aa8025176a0fdc5d487e1103618a4088871b035e00045838257013a0eec52682ad06763944503888b0a9900961698031033e014c2f1864502462232011c00b065a295433c800d01122ea46d9803d02660a6c1258b93177100565d98ab50c0e03ba008c00b065a2ecc226815b12b22ad40068db310b22ec40a883a91752044402882351cd6092c72880410a0e14ac33b8b4905fe18144c18b6b006611ba007c32d038204dc0078811002a0802007c1c11b6621644ac82531766325c5da854b0cee0562001cbb10016003410880710022000c0158719049a084c6eb815302b61af410a89e90a3e1272001c00b001a003c0014011801608440388bb1000e0044006800b001d004638c8b5301da000c0118bb300220094200851f07ce25640ad8d08804b1c6400684cd00160844038803b109e27a40128cdf18d100ee005821100e21c6400684cd02b6213c012402b80160034007401180160844038802316a61c6400684cd16f20f6c5e38bb5080227e44fd806d17522a045d9821100e20ea463083e90021008e00681f513ce0ea2001c7191762002c0068db316f2000c08289510ec62ea44ac89e91ae5000e5d8800d001636cc0fa8bb30e3213345a98c61075208440388bb507d20f9c0118bb1001a002c6d981f517662ed41f381df0e3213345a98c61075203b410880710fc21e6c314821d015a09ec358819906e21dec00182cf05b203fc4b3811d0fbe144c0b686c080472ea4540801184561afc35e8b93045a024c01b817101fd003e0e0895904a636cc5bc8859005a1d8c0118bb2801700340058bb10056003c3668ba9078e39b4008402b801a003c5d48a81176e2ec4266800b005600340078ba9150208441878e57037a0abc0c1402b8e322f945238b530eea1a8c1268541164a29745d9814f04ca10fc0c181eb01ad003e5db8bb10276002e4278bb1000e00445db8719001a08442668a4716a6051459283a91766002c3678b7b15d61f5426489f913f6146c1f4804d13ce0cbc5c98047001e013c5d48021191a321c55c8adb0ac9002e0088be5176e00342668719148e2c945d980f3000e2d4c0768f9507522c842a08f1f0ea6386400582111c8601240088be5176e00342668719148e2c945d980f30422025c0548bb513f227ec28d83e900362ea4540802b065e0e3421f8b931e66081401d8231003e3b2a015c00d176e00442668719148e02a44fc89fb164a2ecc04b8bb50a36006c5d484cb1d96399c799803b01ae34c4006801117ca2edc2668719148e02a44fc89fb164a2ecc04b8bb50a36006c5d48e6709962a041f4840107522d4c07685410422035c16f808103d604542c3802b01d22ae402a83a9087605dc44b889b07660d4a02ac43b05b6225c4c285d080933d744f3832b065e2e4c6d18f33040a01f4023806f00ee380c30485b11ab610540248ecb0c26015430a8ae312a215545b887731752352c3138a5b062a1b7c118863d13ae322c30b81870f2a015c31e89d719163b2c0cb83af1a72064a02bc0df1e7a2fe40da8bbd03fa0284312831a80ab3ccc7218f9517662edc2668dc7176a3e8c28d8563016206fc30b8db71916275c0fb863d0e06208c035404f976e2dec57589fb13f230d40b0404d96f61b3c590807902a22d9413f84890d89012659285231765011e1d489e7065e344c06b8c270062067c1cb8ba90bc619e4314859709ca098a00fc4b3003d00ee0088e43000e2edc00684cd0e32291c05489f913f62c945d98097176a146c00d8d4b0b8e18f40b98dc7033a16c46ad86131752296c2008be501e62d4c0768cf11f2a3c7c3a98e190422053c10286df1c0608c44eb80a1191630ec30b842f082202dc6f48f3d01ca34d2015c3a90501006e0a88b7916421c643f08a4d04f61a6426e8743158e2ac422e8a2680232edc006821107522ec42668011176603cc00d801117662edc0068bb1099a2de404b8bb50a360fa4011872100f205140148ba915020254234401b93ce0cac1978b930b5e396c3678b7b00362ed405c80a502620e5c018819f05f20b8c53a80bd068a))) (q (q (ReplayFast.packedGroup 6 0x5e00085810afa2b6c3b04015976a0fa400b81310e8a10fc03f87cf059e07940f489668023003c01880010af22ec40058bb50b0215f40098bb307d2005400680010af2003c01f8259002100565db890510b2023438c80a9138a27e400d4011976226f45db890516a604ec31487e1022a06240f68730801f002c5da8007000216042bc857d1762004c5d983e907523c7c7ca8f33176e15cc2b78dc7003a1b4c36786d10d9636dc72182110646007c765800f002a3d74000856f0ae6002c00385810af215f45d88013003a1b4c108801f1d961b3c7218db7176a2ecc1f483a90ac63e547998fa3176e371c03380210dee078c0578e0315020044068855b001a356c1048e190c261c6c3a98b5313ae03b43808c8b19da18b469b809b01c5008600e8211111a1b445d880010af22edc365850d13862d4c09d862905061394626400f9752352c54085950c7a372c00680111c3205cc6ad87530e322d4c07e861301da0c7c67682df1a5a0b4c00781190c2e05e47018187095634dc1d781971e7a037c208805b1bd21e243d9820e803f2ecc14e801e802b00042bc8bb71762007410886d1075202ec043801502290076108800b176a00042c085790afa2ec40098bb307d20ea42b9856f111a02ec03380f901022e4c0218adb109e058c7188c870f820d3415a8a7104ca09dc1758298802b1c9c22e4013976e01d4041885d10ae1c8a008c6030199002e0008579176e00442be858115b620647ca8bb31b6e213c3808ee117623ccc479897d120a242c4868f1f1eba35945138a330212232456188850c0607c43c7800b006e046c0098bb7109e2b6c5138d651466220c4428ac3021220645d981131e3e3e543808ee10c02390c701855b1c4e21046ad80148027004c08486031c06389a009c839108230ec3ca805b17f210bc25c8e351a72380c059400b802200042bc8bb71762242c003890d06362b6c2c0857d1aca213c5138a331106223c31a8af7161220645d981630bbe08440058e4303fe1f543cf817904820952005c7011dc200042bc8bb7000e213c2be8adb0b0200445d8890d144e242c6b28a331586371c31a810903e2180c40c8bb311e60c6c7188163156e2c2457b8013175236dc6a58dcb1c06389c41c8841075208442ca897d11921e3c4828f5d1ab6002c69c813c802b30ec25c80f680270ea40008579176e15f4108858115b620645d98bb50ae615bc00484d3111a02ec07c80871b22140a008cbb1000215e45db857d0b022d4c1db89f90802004c1d480691642150438c8145109e25f41088adb10322ecc5da80111752005401e803f006e00c400e8a7f0636189c0658297070a2e5400b800d087e097c1b88d80802b00042bc8bb70afa16045da8adb1032084438c814500d215045908b53076e00445d489f908020ea45d9884f0ae615bc2ca80150da61b3c18d89250c4e032c0108ba904222ecc5da82290412076c0ec81cd03ae00e407f82cf0bb612ac22284ef05d220cc06480e08043009c5ca87e30dc20d0c2d6401d88022edc56d881917662ed40b183f8802b00042c0857907522edc2be82110b2a100456d881917662ed40b184c5191a323a008c40116a6213c4be871917662b6c3f080730bc20ce44e1813b0c5204b42d6883310461e9c02f85c1006a1ab41738639014608a4646887101fe0b3c0b18a9f0da6076c104400f8ea6001c6e386ab1a720832006c0950261002e7708c9b176a2ecc2b18f951e3e3e8c50980eb0e01000600580010659000e17782f3088d000600086cf001600341d48db31702003c3898859002230dc5698bb30a72000c15989e90f9a38c429240039796000c5d88ba90222207a008cbb1002a00345da801107d2002c29c8db3120a139c5408050802b00345da801107d2002c1f3851b0a720bdc00780011b661c4c1d48211000627a41ec852f005a2ec45f885470a861b3400a8021191a00746c584ab15320a040d580d6802b2ea432584528007002c29c800f001a36cc1d48003000229545e58bb10cf22ea438686cd179e192c2834011976a00340058db3001e2164000871317020ea4367821117662ad40d787e9002225fc4c9801513d20ad41578c850a562ec45f886cd170e014407685d10042323416d800510260b6444b811708750056006800b1b660ea45e58bb103ea0142008c00d001636cc0008b811766004415985d2802300340058db3001e21640008b810d9e2ad43f481850752000c52a8bcb176219e45d4870d0d9a054432586990a0e09fc5a48b371786009403c400f800200340058db3170207045d8800f00160704000800d1b662e043678211186e2ecc17b853917e632bc159815507da126452a820b0a8a0482007cbb50a96100c0078bb310b2241433b82251879003e0068bb1001607040008db317020ea4367854b08062ecc33b828517962ea442c885b13aa116438981570051000e3ea8001801600346d9800d001600444f48d73176200040078015000608445d48d950fc22ed401181f88023005400780031762001c4ac86c115ce054c008402393422ec44778bf117520444314879b07ea26f46e186a30d52120c16b85d50bda0aac4058597112a19ec623401182b6026400840158016003c5d880010006084400381c1165e25641038c1b0e3e2ea4119854b176a20c43a889c3109e14fc19b86a50c3e) (ReplayFast.packedGroup 4 0x2ec40098bb300160fa40078031001a2edc5a9871901da00f47658dc71a9618f40f8819d0b6220e43a98e19006e0f1c52d83a91f2a3ccc69c8019020e33b411c88430c2600242008003176e2ec45a9871900262ecc5da890511b60fe455c84f480073d7400b8e430faa2ecc5da8019059e160456d800302c61ac41fc86f10bbe079a004c0010b0215f456d8760800b003c01f800b176a00042c085790afa2ec40098bb307d20ea45db8009007a00dc01880050da21b2c28680111a92003438c8b530c5203f403481e7172a100453f8a9516420fe41a1801917d605a444d4011800e00143658bb1000215e45db86d10a1a1b3c7218db700223d74007803d1d9600c401b803f001616042be801317663e5479987530e322d4c09d80fd080229fc54a80150e0203ec70c80ed1ba61c0c69c8dc70c7a07c42ad8dcb033a01646ad8613002d00165da800f006200042c085790afa2ec40098bb300160fa4002800d176e2d4c3cd86b1078e004401b83a900320b3c00d84010005006e00085810afa2b6c3b0400397662b6c0b180030a06046439d4017976a158c7d18dc7020e322c31680e306c60f8a002cbb1000215e45db813b001e00c401b821100162ed42c0857d00262ecc1f483a9002e10045d98adb02c60a0c262888b05b2321c0028c4d0501)) (q (ReplayFast.packedGroup 2 0xc4f6857d0b021b9c485890d109e2e42001cbb1000215e45f280010b0215e42be8bb100262ecc0058bb5176e0ea41f4800f000a2ea401b8031001a1c645a980030da21b2c0f380fd08020c7c16f862705a62e543bd8bb3023200641fc82cf0bb605d409387de80072ed40028ba9000e00042c085790afa) (ReplayFast.packedGroup 0 0xbab174e2ec40008579176e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000000a000008090001000000000000000086000000810200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000a000008090001000000000000000086000000810200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000000a000008090001000000000000000086000000810200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 52, 59, 85, 86, 91, 156, 172, 175, 183, 205, 207, 235] 0x8000000a000008090001000000000000000086000000810200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
