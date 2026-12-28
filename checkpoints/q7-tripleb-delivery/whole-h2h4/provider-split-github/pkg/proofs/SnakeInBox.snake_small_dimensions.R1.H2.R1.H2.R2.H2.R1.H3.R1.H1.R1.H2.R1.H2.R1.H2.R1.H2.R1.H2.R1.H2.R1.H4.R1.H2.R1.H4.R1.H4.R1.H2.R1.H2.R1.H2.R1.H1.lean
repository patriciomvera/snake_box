import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d21a432829) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b23544a855)) (.fork (leaf 0x11e23445883) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc56891) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0x11f80e))) (.fork (.fork (leaf 0x104147) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622a452889) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1c629c51883) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16224447889) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722dc53837) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1da2b45288d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b435865) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x10213d) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4e899) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0x121892))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d62b45588b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17627c4e89b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x620bc1682b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba3446684d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2744a893) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45b8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b635c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c631461883) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4781f) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2444688b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d432855) (leaf 0x120810))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1762bc568ab) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x340580a012223846010) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x5a034)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x2023c440871)) (.fork (leaf 0x2023045f8bd) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 96 [95, 94, 128] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1b43284d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1c22844f891) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1f63cc758db)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344678cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4d893) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822fc5d89f) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61d439853) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2644b893) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1322240c809)) (.fork (leaf 0x1722d454839) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba354698c5)) (.fork (leaf 0x18624c41803) (leaf 0x12681c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d239c638a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14227c4e89b)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61bc35863) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19623c45883) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de37c688cf)) (.fork (leaf 0xea1cc32855) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d22c454889) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1422644b889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c6588b)) (.fork (leaf 0xfe1bc35867) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b235c64859)) (.fork (leaf 0x1a224446889) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x85)) (.fork (leaf 0x16e29c4b837) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1a233464851)) (.fork (leaf 0xf61cc2d83b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d639c718a3)) (.fork (leaf 0x17a2744d895) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x20238440861)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d236464889)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15e2444788b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ea2d452895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xced96242))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b62744d893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1622b41882d)) (.fork (leaf 0x1fa2f45689d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3346288d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e635c69893)) (.fork (leaf 0x12622c41803) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3545a895)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1a232463889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x19a2b44688b) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c456891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de39c678af)) (.fork (leaf 0x1762b4558a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15a29416825)) (.fork (leaf 0x1822f45a8ad) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a23346288d)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2b452825) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f636c6985b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12c828))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x73066)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43a83d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2fc588af) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1d239462865)) (.fork (leaf 0x1422744a81d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2023045c8b1) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d6334658c3)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1c22844e891) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622b45288d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x106605262))) (.fork (.fork (leaf 0xda19422825) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61ec39853) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x15229c52889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae27c4c897) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2f45d83b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b235462895)) (.fork (leaf 0x19224444809) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17e2844f897) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ea3945a8a5)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d61b435863) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4d88f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1aa3144a855)) (.fork (leaf 0x13623c45883) (leaf 0x12781e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622bc56831) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xc658523e))) (.fork (.fork (leaf 0x109147) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22a452889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b817) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762ac4d83b) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d636c678cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646b859)) (.fork (leaf 0x14224446889) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee2e45b837) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1da2b45282d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1422744d88d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xba16c2a853)) (.fork (leaf 0x17e2dc5789f) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3282d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f89d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be35c698c7)) (.fork (leaf 0x19a2b44680d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d62bc558a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13e2744d81b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a23344684d)) (.fork (leaf 0x108a0f) (leaf 0x11d88a))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2744c895) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635c69893)) (.fork (leaf 0x2022043e879) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e29c4782f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c631c61883) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15a2744688b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c456891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21dc39837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1f63746d85b)) (.fork (leaf 0x13625449883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x6a054)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x102a03) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da3a472865)) (.fork (leaf 0x17a2844e895) (leaf 0x133836))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x2023f44087d)) (.fork (leaf 0x2023045f8b1) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19e3346584b)) (.fork (leaf 0xda1942682d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1c22844e899) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e27c4788b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f63d479873)) (.fork (leaf 0x15a2ac5282d) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1e639c728e3)) (.fork (leaf 0x17627c4d88b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x20230440841)) (.fork (leaf 0x1822fc5b89f) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3b873) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ae2644b893) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x19222424809)) (.fork (leaf 0x1722d44c839) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3945a875)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d239c53867)) (.fork (leaf 0x14227c4d897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x17a2d4568a5)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e22c457891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1de3446784f)) (.fork (leaf 0xf21d432855) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822f45d89d) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d636c6588b)) (.fork (leaf 0xde1ac3382f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646b859)) (.fork (leaf 0x1a228448889) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x87)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e234466891)) (.fork (leaf 0xf61ac2d83b) (leaf 0x124818))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e639c718a3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xee1cc33863)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e334658c3)) (.fork (leaf 0xe21b43284d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d03e0748e61c832054068)) (.fork (leaf 0x1c22844f899) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15e27c4888f) (leaf 0x129822))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e43a839) (leaf 0x122814))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b62744d88b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744a815) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a839) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c698c3)) (.fork (leaf 0x18622c41803) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1be35c4f897)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43584d) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2744888d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e22c456831) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1de37c6784f)) (.fork (leaf 0xee1cc33837) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762b45588b) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e2744d893) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xde19c17827)) (.fork (leaf 0x1822f45689d) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374688cd)) (.fork (leaf 0xde19c2782f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16e2a4538a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f636c6585b)) (.fork (leaf 0x16a2644a893) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12589a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1de2c45788f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744681d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1da3345688d)) (.fork (leaf 0x18e31461883) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc35867) (leaf 0x11a804))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15629451883) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b235c6a899)) (.fork (leaf 0x12223c46889) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10ea1b)) (.fork (leaf 0x17e2e45b837) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1ec3985b) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1622b44682d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1d6394718c3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x107607262))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xba16c2684b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61cc29833) (leaf 0xc4581300))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722a453889) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4b893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x10615f) (leaf 0xba1540e815)) (.fork (leaf 0x17e2ec5589b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3646a895)) (.fork (leaf 0x19226444809) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1de39c578a7)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17e27c4d897) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba3544a855)) (.fork (leaf 0x13623445883) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de344678c7)) (.fork (leaf 0xf21d439855) (leaf 0x11f88e))) (.fork (.fork (leaf 0x107147) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722a452889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d633c658c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0x1a224447889) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x2023fc778bf)) (.fork (leaf 0x1722dc4b837) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1f63cc71873)) (.fork (leaf 0x15a2944682d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1422744d895) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1a233c2884f)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3284d) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2744680d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1722d452895) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1762bc558a3) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17a2d45683d) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822e45b899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2022043f879) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2544681d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1de33c5788f)) (.fork (leaf 0x19631c61883) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d61ac3182b) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2444688b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622b454831) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21dc39867) (leaf 0x120890))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e2b45588b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22644a889) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1422741081d)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x12e25449883) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x5b036)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1f61ec2d83b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ba2744d81d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x2023e440879)) (.fork (leaf 0x2023045f8b9) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1822844e899) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15e27c4788b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1622b4558a5) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b627c4d893) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1822fc5b8af) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61d439833) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e2644b893) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45a899) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea354698c5)) (.fork (leaf 0x18628c41803) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c63867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x110619430))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x17e2ec4f89b)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239c728c9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15626c45883) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822c457891) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de3446788f)) (.fork (leaf 0x1ea1d439855) (leaf 0xc758730c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1d22e454889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1722644b889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822f45d8b5) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11b806))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d638c5586b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646b899)) (.fork (leaf 0x16228448889) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1f61ec3985b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ba2744d895) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xd219c32863)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19e2444788b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43b869) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1d62bc5588b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023846e8d9)) (.fork (leaf 0x1762744d88b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2b44e83d) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a899) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e635c69853)) (.fork (leaf 0x14622c41803) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2fc5782f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134838))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x17e2dc4f897)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232463889)) (.fork (leaf 0xe21b435865) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69897)) (.fork (leaf 0x15a2744888d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622b448831) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1dc39837) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x130830))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822f45a89d) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc3382f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x13a2644a893) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc5a899) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b635469893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12581a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x1ea39462865)) (.fork (leaf 0x17a2844e88d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1d636c668cb)) (.fork (leaf 0x10a16d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3ac718ab)) (.fork (leaf 0x14e29451883) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x17e2e45b897) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x10314b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17a2c45688d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x17627c4d81b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xde19c27847)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61cc31833) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1da3945686d)) (.fork (leaf 0x1622a453889) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1c23746689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10415f) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235462855)) (.fork (leaf 0x15226444809) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x17e2dc578a7)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d61b43584b) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be27c4d88f) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15623c45883) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722c454889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13225c4a889) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba16c0e81b)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21bc2782f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x16224446889) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x5)) (.fork (leaf 0x17e2dc53837) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1e638c69873)) (.fork (leaf 0x17a2b44682d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d639c718c3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61cc2d853)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d234464889)) (.fork (leaf 0xfa1b43584d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1c22844f89d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ae34c63897)) (.fork (leaf 0x13e2444788b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x104177) (leaf 0xce595242))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1762bc5588b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1762744d893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2d44e83d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c436831) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e2bc538a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b899) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x2022043c861) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2bc5382f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba3544e895)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c698c7)) (.fork (leaf 0x19a2744688b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822c456831) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21dc33837) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15e2b45582b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe619431823) (leaf 0xda19416825)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1bc3582f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1a625449883) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x72064)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x104a07) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1622bc5388f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ba2844e895) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x2023fc4087f)) (.fork (leaf 0x2023045e8b9) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b42682d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1822844e891) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e2bc4788b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2b45582d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xda19426845)) (.fork (leaf 0x1822fc5789f) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61dc39833) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10d1a7) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba3646a855)) (.fork (leaf 0x15224444809) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ce31c53867)) (.fork (leaf 0x14227c4b88f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1da394568a5)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d239c72869)) (.fork (leaf 0x1be27c4b81f) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13a2444688b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d432855) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e2b4558a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1c237c6789f)) (.fork (leaf 0x1422644a889) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xb8569236))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1a22c448889) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x5702e)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233448851)) (.fork (leaf 0x1f61ec3585b) (leaf 0x124898))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac718c3)) (.fork (leaf 0x17a2744d88d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1d239434865)) (.fork (leaf 0x17e2bc4f83f) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 95 [87, 79, 31] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b43282d) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10e1e9)) (.fork (leaf 0x1822844f891) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19e27c4888f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e42c839) (leaf 0x122894))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x202384688a1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822fc5d8af) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61d439863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12222408809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e636c69893)) (.fork (leaf 0x14624c41803) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1ee35c5b897)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43582d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x19a2b44888d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023e46c8b9)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x121812))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c6785f)) (.fork (leaf 0x13e2744d88b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d45689d) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ba3446688d)) (.fork (leaf 0x1de1bc3384f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16a2744a893) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1722dc5a839) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3785f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2f45089d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1a631461883) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d63346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63bc758cb)) (.fork (leaf 0x15629c51883) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224447889) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c234467891)) (.fork (leaf 0xfe1ec3585b) (leaf 0x123896))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f63dc79873)) (.fork (leaf 0x1da2c45682d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x132834))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2ec5789f) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x101147) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1d22a453889) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x10aa13) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec5583b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3646a855)) (.fork (leaf 0x1922a444809) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c4578ad) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1ee39c5b8a7)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22a223acae515d20c7a238cad118462b32237c9cb139a091a236c8b5115e092a233c307161224a222fc51f116a21ea22cc931125e305458d8b59071211fa21dc9390875114e4b5896316c9110e1ac833f08830c341878244887b109c486843b927a092a150c2a1048910e646988d7048d109e5aa890903e2243220ec48b0e59105e18283010489104e15182fe86170c2c1848244881f3f547f242f785ee3932205c2f71c95101617b8e4888070bdc7234285850a35921eac2851ac50f3e1428d6087970a146af43c9850a3572148c2911aad0ed61488d54875f0a446a943ab852235421c1c2911a9d0a6e14d8d3887030a6c69b437f853634d21bec29b1a650dee14d8d3086f3002c6944377857a335a1afc2bd19a90d6e15e8cd286af0af4668433b851a32d2149c29319490ce61498ca2852b0a5464b42c7852a3252144cc87058e0a2463c4333858e31d2197cb4d0ce909f65a5827c820f2d1c083408d968e023202fcb4b00bd0ca6572856b0e6d0c665ac8b09062f204c4fc42ff86a20cfa17ec62f0c622d9217dc7f7141620aa17bce410002390a179cd3b0cb234f2178c7570eb21d6c3ae824b119623345b242eb82ee2d3a173c08500fd0b8e4e789d1048d0b863688bd90d9d0b5e5448a0285ab32b465782d38ada2d4214dcd2d04a234ba148cd4b1a9a048e5a781230ce62d62147cd3b173234f2145cd671ad20a1e0a68b4e850b356412a8d5a84f7346c68c8b9319e1037606e8d048017002c68a8d0504fe002c15382bd1a2a09ec6638cd719d2002c15e828d1a2a09ec68b8cfd19fe33c46728cd505a6331213fccdb171e337213dcd05197a2e0c65f400b85aa0a1415e8cd9054e332c14d8cbb052632ac148827f050e0a2c147827b00163f8c7f08c3a8017002c624427b84f6315a147c28f18c10a2e1458c6e850f0a1c63f427f84fe323a148c29119390a1615e82a7051a0a4c14a8ced19de337466b8cc7199232fc65b8ca5192e0b5c144828518ee31e46398c6701b6319216bcc870c02320a16ac2bd054e0a346808d0319e20b446748cd719920b4e65a8cad16fe32ba168ccf119b62e2466e42c7858e318c1268c64858f0a1463342bd999a094c66742a7851a0a6c65c428d854e0af41468289050a32246458c8318ee31e46398c6701b2319215ec29519310a9e1498ca685370a6c14a829119350a6e1498ca8852b32440018c928527327c1278ca0852309fc1468c8c84ff0a1c13f8c7c850f0a2c1438c6c85170a3c1458c5e851f0a3c1488fe11fbe30e2148c00b188d0a3e13d8c54851b09fc1448c7a84ff0a1c13f8c6a850f0a2c1438c5c85170a2c1468fdf1fba30da146c00b18890a2e13d8c52851309fc1428c6884ff0a1c13f8c5a850f0a1c1448fdd1fb630d2144c00b18850a1e13d8c50850b09fc62c8285050e3f647eb8c30850f002c61f428584f6313213fc27f050a3f6c7ec8c32850b002c620427f989e09ee5a58c4a80172d1c61e400980122f5c005427980122f54005427380122f4c005425d80122f44005425980122f24005400780122ed40054005800a2dd40034255800a2dcc0034253800a2dc40034003800a2dbc003400180022db4001425180022dac001424f80022da4001424d80022d9c001424b969a2d245b0424996962d1c5af424796922d345ae4245968e2d2c5ad4243967e002a120cb1f001508fe552800a84632a840054229953e002a100c9ad001507fe4d5800a83fb20a400341f9904e001a0fbc825000d07ce411800683e3208400341ef903e001a0f6c81d000d079e40d800683cb206400341e3902e001a0edc7e7000507663f0800283af1f7c00141d58fba000a0e9c7d9001507463eb800a839f1f5400541cd8d16001a0e5c689000d07263438006838f1a1400341c58d06001a0e0c681000d06d633f8006835319f4003419f8cf6001a0cec679000d066e3208002833318fc00141938c7a000a0c7c63b0005060e2cc800682db165c00341698b2a001a0aac593000d054e2c880068287163c003413f8b1a001a09ec58b000d04ee2c48006825b161c003412b8aae000a094c5530005049e2a78006824b153400341218a96001a088c549000d03ee2a3800681f3151400340f78a86001a075c541000d03a629f800681c714f400340e18a0e000a06fc5050005036e281800281b3140400140b3800e13fc00240b1800e13f400240af800e13ec00240ad800e13e400240ab800e13dc00240a9800e13d400240a7800613cc00040a5800613c400040a3800613bc00040a1800613b4000409f800613ac000409d800613a4000409b80121394005409789ba0022047c4ab0011021e233800881030e04004407d852a001203dc28f000901e6129800080ef093c0004075849a0002039c24b000101c6123800880df090c004406d82560012035c129000901a6093800480cf03ec000406581f20002031c0f700010166056800480a301f4000404980f60002023c0750001011603580048067019c002403180660002017c031000100b60168000805700ac000402980520002013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x21241234595877e162e1f683ef049114c605e80c1048914261d283a3048913de20f842916c513a646488cf049504ee30b813b0c2513964848b5489bb12241c7847e863327845ab426d926613a449442379eb6283c7ae408d892209b44ed83be808b0414278403d96ae0fbc08283c2807708cc09984aa80730f945ce83de806f1c6438a8b64805b1c5c38e8b64805723bc26e4029906e091a013c029005600dc01c824d004e00b4001803d008a00ec04683190b1613dc59a8a73169e14242858831046e2d642fc82330a6213ec43c85951112297c171859d0afa156c2f5846d09ca067c3a94595906229cc43c85830b8116362d189608a63261c4b8834511d626742c185308b17133404645499f463e942a48ae716a914f63b2876116c90c665398318893f253c4a4824a88af20e44e78a56863313dc18c808d008a00e40158027007a2d3c0cf8589093e15bc0cf85f916b2142c22b88130b19127e29e82370b061d4a22bcb4f093e115c276cb9b02f90c660468039008a00f4001802b004e093427b89a309da0c62285ca890a1513b65a7822b0a7912a62828ac883b327244e38246825320e443b40919b4236d2046ca73008a00e40158029004e00dc01e824d005a00ec04884a9025202342c181d8811b00f401d8029005a00dc0488045007200ac013824d095204a404687cb0b3107665a784ed033e16240ec8753046e18da276c7950f56081c11987cb0b2907665ac8b0b0cca16243a6412989ee17e42b7819f09f213ec2a281d909da04a42c5824689db17e45ac85b9133a151a254c029004e024401680370076011401e8003005612a427687950f56081c3e585988bab15dc3a745958baa17242ca863f97c218722ddc7ef121d16660148091000600b42c185ba89db13e427d84ed0b72160c586899d125d12a627c84f70bf213ec5ac84ed161216e42548bed025a166449944a9933a12a231ec93317da24b22ccc599049518ee4888b5483b32d6454481d883b7075c0ed88768c1724cc5f7893089e713b427985e68a7f203c305453395fa14ca048ca7301210ff61fe8b628123024402280390056009c01e8003049a14fa31bcb4f03022e74245463593fa304c500463189fe21e229fc53f0f3e2d4229fc583161a14fc0cf85890e9914fe4d183198b060c643e5853f0c62141427ec19909f918c658681e7125e092c0c1874e8c5f067c2c487508c1f193432145fd918a17f2305cb59161211bc4fe46039f1e09747c845f7975a0812274c13f09d10246022802b004e09340488b4f0bf22d641158181093e048c5a8855f09c50246014802b006e13dc0138045007a00b412685f916b22d3c4d184fb12e2024411585f68a0f08ac28346019eb63d7450c8a1b049517f631389b08aaf204c58485568bf32d3c08f822b030117de5ac8181093e048c2bf84e28bcb092c3fa89108bc30d045e2833c8b7f3b1476945bb8b7e16ea2eecf1f04b23c822dacfaf0b6916c621d892c89cb21e4457850109c907665ac880d03b216c22e0c83114e614dc4458a5f05c6157c5a8428388ca0a0a2dfc4b7161a2644608874f067a0d040d488eb178a24b421d8b548b7714c42dcc8e311d60cf22a0c5411f7116d62a08fb68aa7154c5aa45b193fe2d622ccc1e303ca21d22c9c7950b25164613685908b2f224444588788b2b17242ea86188b271a7c2c745918ffe2d5a2c7c6cd03821b2a2c6cb5913f630b44ff458b8d36191436544ed82aa13b22c4c1c9038a1b222c3c5cb0bae1862276c4ed0495151e58485468ae316742ac456f8396071c364456d930e25c419f450389de140c27d45578a0a24a2276c4ed03ee21d22aac805126112a658484a903ce0554125455386462ee419244ed82aa13b22a7cb4f08aa122a2a6ca5b185e296218ccb4f0302122c0918b9d152a0c622a5cf5b07e23d722a4cfa309223e922a3c8131251151643b8c1710e9150e4a58b648a833ecc1398fb48a632c3449781e70a6114fe586874a833f06740cf86c88a7b13345a7818109162e7454a8b590a1729cc418850a8a0b23a4282453996522d1229bc61317e21852299cb0716c914c625b874f035214b60c1824a8a53202c123450b966a271452f4509969e122c0c08a9502462e7418ccb59138a0c62283c1a5040513be4b884ee89fb063c365408d89f213f43ca808c8a0b239c123418183022d3a281c79f16a114060b481c5049513fe45888b316c913f610387ab09f717a45f885e689f3261c4b8834089ef1e7c5a844f582da092a279c16d08da092c0f8887489e30f045dc83c289df25fc4c38b5506060cfa276c1f1049513ae4988c21125513a60fe824a8123204c04844e79146305c45044e58d9221e40e4846c887b10f45aa44e396b211bc18c44df91de16a42ac44dd91da091a233c83114b1042e3ca869f09b102464bf898716aa119c19f408d811a0d042d089870bd102364b885af0bd10066169800f001a2d4404686590122041c00c810a89b3148453986ca899f092c23688051151022e045856f16a912f65ab83bd078a01b41f6824889772d3c08f844d05d50a8615482a083cf24a40f3892e896f2c343a544b384a2192c32144b1823e0f6a257c2510c961a6c32144ad901e24a2255c20d175e081a254c931182a24ba24fca9b091705ec5a744858ed211b2240c7990f422d9223cc8a51826) (ReplayFast.packedGroup 6 0x1a947e446a786ee3f42301c6031f1a1a9c7c146038c063e5a351c6a31f161a9c7c046a38c063e52349c6931f121a9c7bf46938c063e4a205c40b0d523c72205c5dd1e51101620286a91e3510162ee8f268807100c3548f168807177479143cf879e100c3518e6a88071ab473c43cf8d563a1a1e5c3cb079e1a8c73443cf8d5a39da1e5c6ab1d090ebe1d783cb0d46399a1e5c6ad1ce90ebe3558e8287570eac1d786a31cc90ebe3568e7287571aac74042f785ee0eac3788e3087571adc71f437d88160df43788e2e86fb1adc71e4357880a0d5c3788e2c86af1adc71d433988060ce43788e2a86731adc71c433386660f3c05d8d43075d0cce1458d6e85ab0b541e583ab06fa350216ac28b1ad90b1e1ab869305aa0ce416383330d791e2e4e1864f0c8519c62fa8599048e14d4338478784f22c8c5a0446794e6119a3c2c9a312a20d0a07ec251071a040407e46df95c61b7a307c24d0ce10986128860e808b2d5c1f7804484af0004130838b04ad14e61288145023603f2004c0090a71137e127857085f7093c26f4005800a0bea270c45100120dbc25f84e08f0717ac5f385f08e6b08145d282088e672d4439a8be90e6504be12a83ef022a0614082812e89e313c45ab43db87b62d62398c73116a11cbe3978b508eff1cd45a8477b800e1f6a18fc31f16a91dde00087e884bb0974554477593c62d5a3b8c9fb16b11dbe5018b588edb27f45ac476b84e62c823b4c9f916b1136e13c84da8b37094c2cd4767921e2d523a4c90b16a90cbe091832e8e8b000412b473f921a2d522a8c0030aa11cde12c89b0877b0ef45ab472d84a203f218ec31d16a90c861908b5486470c8c5aa4327864e2d521c2c25907090c961928b548d1b0954346472b849e01fa01ac24d006905f60be8b4e878b0f145ab43bb87762d5a1e0c3c116ad0efe1df8b5687870f0c5ab43dd87ba2d621f2c3e516b10f8e1f18b5887c30f845ac446984ba11a20bcc179169d190e12886428e5327945ab471f93ce2d5a386c9e916ad1bfe13c8b408ab300245a2437f8e5a2d421adc9df16ad0a56127855884ff002427040bb86fe02ec6918d190c52346a05dc6ff06b6341413f835b1a0a1bfc05d829519ee337c1ab869305aa0ce416386bd066631c45bb8c7284ff33c467a827f052902ee66d80bb19b91c2e773849f1dd11c265a8856b15ca19643964707855a0acc122470587260912260c00909821382381ca5d1832295235ec6bd19090d6e1ad8d0c8a9315247d447018a923e9a37fc35b1a1d0b5616a8cb08d271a4c66046fd96a215a437dcb510eb61cc237ccf85151a3e1a37bcdeb0ebe37b237acb510eb2194439a46f39dce24fc77446f19c4e1f2c71246ef9bf237ac6f68bb08ddb3aac45b8eac8dd70cf45c38346889f2a6c2278b588dd3047c1f146e784d60c7a372ca6d0cfd1b8e4548479102a0f82347c46d0d1e092a0bfc17f169d1b8656f8adb16c91b7e5ab8ae515d22d5413583bc8dbb0d0c5de833c8db724ec49b8b648db32d5c135848907791b5e1a5836b068d1b162c184b68d87115409b84188d8320fc35fc51910ed17d634d86a1048d170e10a82048a1b06b40d5824486e70dc41b985830c250f7e07c812510e90de6198893f16a90d7e35786b1048d0cee1ef8b5885f3093428642d185ca0b6419e42bd906229ac43f42a796a21cd45fc873085372d641f183db00f6205413e429196a22b8c147c64f0e590a36033807904890a1633287590e99037675582f91d59002e14786bf050a0a441498d4905360d7c19d800b051a0a9c15e8d291a3234ac66d82d101ba337468d85c3195d037665a8cc901ba337468d85f5197d037666b8cc519aa33ac67e80dd1a210cee19d8ce506f209ec67c435f86f209ec1af8cfd1a26002c69546bf851635ca147cd851b061afc1478d748d7f0a4c6a283b507aa0e061458d7085270e0435f835b1a260a4c1af8cfe8d7f349c1ad8d0d1a0a349468d8b951a310d6e1498cfb19f20b4414ac28919c10a4e144833b19cd0a261ad86bf0d820a4c14a86bd05111b0616a8cb28d7f1a4c66146bd990214ec64146b79c66001c71a46ad9cda001473746ab9cf620d473e46a99e26268c78a46a79ef629d47be45498a923e943208fa28a9315245ab46a59f8a09e47e343779f9a00247e7435f867633ac1bb8693054e331a19dc35f0d4a0b5419d46a58d263312351ce5f102a398234ecb5115c61a6632b872c8d2f04540c2817e8d2b2d3c0c48053091500ae0158ac88d2732f42c28cbe82f73a947598eb51d563ab474f8bc31d3505de41e89710a2e21da034cb4f02ee01a40bd469195c62b42347c7f510fd1a2e43c887f0a3e078c12546898eb61d64236468380020a7c3414687914222ac2978673049622ec5b24673917219ca342ca8114ce296a341c26104ad1a065a8865716a22b8c3d187328cff297460d8a568cfb159439b467b8e662d4233cc6570e6519d67ad83fb1eb919ce45f824a8ce3167c28a850c8b3b16742cf82468cdf3d6c1f98f5c8cdb2d440d4819d0e5d07065a88127049607040e4872e8cd32d5c4f28c0f13cd05b609f816d0c29199e330876b09fd198e4838b548cc31dbc3b9846c8cb72c244e28ac88ca726f44df82468c832bd45a8413b8c2e04ec2fcc623049517060668371068105460d08151099a08b410145999086))) (q (q (ReplayFast.packedGroup 6 0xc401782ea947f08641098b62946f20142bd824a946b0d545aa8ae516a128be322864294472c342c186c503521d3a233c14b029a119c5398ab114b5286e5678c2f159916c62d881a5161a2d444cf8583113516c60d28b0d16a224245aa85830b61285e44d8a158af627924fdc75713f5284e5aa821b104e092c53987f510fe07dc31d4a1197ba21f2433c75910cd0af63fd82bc9407086c33c8b5094032d4410d86510cf527fe3218246838f071c33d4445888a2d8a4fec24b0876201449a49fb8eba2d924fccedf1de127ce11989f18296080a01fc05b007d09de13b8744939b03e40718614930303141ac833f054a0a7c2864241939a26020ffc92f0e9e07fc120875716c927be18f83bf13db02242c5424384862d924f4c805126607dc45549e393c6279e21d892e93cb11b412588051155278e5f7857b122127861aa833e93bf1fdc43d40fb8d9603ec36849d794ce29c45b249d58bea295a4e6cbf50d99272e10d82150a3e29cc4be88c9024e1fbc2fa86cc938f204c54488aa86f30de412449c39f0a11847c349c18d7a1adc2a086f1070216d41ea49b187d22d8a4d7c0f7024a18524d6c215007526ae40587f1137a1dda4d4c75b0495269e3ad859a923f247c5ac49a5846a2d8a4d1c2b1055614324ccc343177e0cfa4c9c71b0d91260636486cf04360a1c255497d8a3e25aa4bbca7310f125ae539896790f2302c43d496380ee0f824a8c1fd126113d62c1892f03ce13d430c489b9136251e3ad874e924311b412587f7057921ce2b489128b6321cc3a78c110eb216c248fc3e9088a0f8a48dc75b0af61d3a488c43b04962014499490f8a3a21e4438812517ca17ba486c7f7118e21ea485c55f0529242606283550685241e18c81c70e19240e1018ba3041123de28f887911e3049c36645138a260be2477c1cd036a1d42476c6510e661d6246eca6b119f1fec464c877022221fa2f2cb55087a10ec2b485e4917f147431185ee914710ec12587f50ecd22765ab8a6b136621a244dc1e70e9e1d6412548978c4215e430c4893884a1b0a448cb550ff62bcc272488f8a4229e443b488b8afe0a5221fc43f083122164bf8521110922263118500910b15ac3cf85e890e724bc439874e90eb084c11284aa90e71d6421d449195ee12445aa4871824a04442f5486f86fe054c33d486b8c4215942f6486996ae208c42941b996ae195c53d871e818706e40de82ea817f02fc0618244889f113c22a88a090cf19943a84641834a19023b2ca8114ca297a3b0c46d0eca1d82430c51705f118d631a8b5890bf146417c485b871a0e2c122416982361cb209ec13d02d2186242cc5670c4217b242bc24b08da201c455485396ae1c3438f87f70caa092a428c71f03e60c62423c6550e5d21063f8877690571e3c414c69f0f11209e5aa85690e62060c39f48258aee1d6c3a98bff0e9d190606286409047282c506824a89db2d3c276848a8e0b0e44382482184be1d1201fc03f018604d401a481f84c61d1240ec1190e59206e1d0839f048920660c281890491205e34f8a730cfd20461cb8803891211fa373cb5509222b8c5ab8b55082e0d44373464184560854099820e807300e45ac44918c8212445ab46e58d3e1b923ffc041029e00d21b4c36913022d523fcc2b5056e09123f6c9c11386091a3b0c4ff0ec211b23f4c9c10fcf202c3bb46939ebe1a4a3f2cf3b1ea11f8e79d8f4c88073cbc78584028fc33bac77d47df9d963b723d1cecb1db11ab67578ebe8d573a2c74e43ab9d163a8219cc33907551a9e6f88e048d4b37146ed46039b8a37821c1c3831b690a2e1458d928bfb35e46c945718516363226bcd791b190f261e486ad1b8d0f261c186ab1b6d0e0e1c183c91b450e0e14583831b1d0b9e127801306160b9a145c37b051635ea05ec97b04b217f203fc24f017a02140d1807e89ab23a42af824f0afe15c213cc7a104f225f453e8af11681119659e8a2e8213119408444a789ae129a140c4d70501088626a822085130a243d142d58512342416a86a71a410dee144837b0d4a342a2a4c6030a911e36301878c8d7b1af43c647dd9eae3daa3edcf591ed11f667ab8f688faf3cd47a347d59e6a3d123e9cf0308151f467718ef68f9f3b9477a47cd9dc63bd23e3cec51da91f167538eb68f873aa475b47c19d523ae23dfc3cf1d2d0bde70882f68f7b384c17b47b99bd237f23dbcde71bf91ece6f48dfe8f6336f46e8400b801636ba3d7c00b1b591e8e684837a85131e8c1448ce28f47337c67b43779f7a0dda1eacfbb06ed0ed67de8fc087033eec7e040bb8176365a199c0bb1b29002e05d800b1b310a4e1998d7c81771e8c1c083d5076a02ec1498d468f470ccc6c04793866635fa1bbcfbf06ed15067d885408a933e842a4478d9f3e1522380cf9d0e011bc67cd87008c073de430146bd9eee180a351cf750d451ade7b986a28d273dc434946a99ede1a4a205cf110815101678784048bbb3c342ee86a91e3117762ee8f24879f39741e743cb9cb60f2a1d7ce59075d0eae72a83aa85ef388c17b437d9c420df21abce1f06ad0ce670d83388d5b36cc355cd9f0793362c1c1c28b1aed0dee68f82d485171a9c14583c9070634fc68e837a85170a2c6b546a79a0e1a9666f8cf2858f31cc163440f98e20b1a1bbc40f06ee1a947e5437786ee3f4a207c40f0d4e) (ReplayFast.packedGroup 6 0x8540a0820693bf11b44ef824a894711b412587f710fd0bd6585886684fb284443f41c185ea09220ddc49d08fd026604c807e8117106c5b1407b845627c2018c0c503820d0c19f8999150a2a9c0dd808b169e2d441098219133e03141158203028a052c01889ed15122d64230811f146a12445728b5500f61284251827d16b201d403b832715220f8213ec24500fe02142c285531252020444a888313621b8a03dcae516aa2a245ac846114920f6c1f18015010a205403d827d0dce0a0415d82b8946b2a245ac811f08c228d41ed88150b6127b6062822b04060a1c0a58a730a99022e0458b4e92672c144f6413f925227a4499813f04952a4604089b08b632c34233c583125107fe128824681172a9c5a881bb0426086454280c5038226641a1899f067e022c2488ae516aa119c5448a8116b211840ff82a5053e09ac23a8327010a02041228145040608d44d88583154107fe58685b113da2b7c5398a230b060a2449481ff0d15119e0628343133e26645488466955b3d947b3854b1e923d3a554c2a5053e2a6a553c0c503761cd45a74aa59e9e3d820cbcd9b032e3672551cd8909ad2a365a8875b0ad20b52545cb510f321d5c3994677891e136a2eac5770ea51196232867685ab2d443978bf50e610a2623686890ba909ee144827b05a92a160628b57137606ec542821b042a28ec5a88ae314da1a0443788510e3e073412580fb050e2d3c101822b01152a1606281bb0e6a2d3a51dc65716a127be6cd87131b390ca6328879f06511bf67ad8a2b1eb914b627f852512cd040e6cd818d1b39022e06281c113320d0c19f808b133e2c342d880c502062a0c39a8b4e820711b44e38b0d018a2d3c39a8a83020614b429788b514762a4a081c0c5169e1cd4541821514e6086c5ac8b0d1436040c0628735150608545398b5104362d645868a1b133e1bf44f1846d150a03ec15182bf0582196432b854d077a11842358a8c82072d54545848913de09ac152829f063e0214169824506fe040c29c49ef96aa122410a8a7316a2086c296800301f6117c32c86570b2227ba550cb0d096e24a4091889511061b8a54fcb5714da2a2a54ec9b1078928ee5208a3b15a92a2e5a88b5713761a0432b875b10a203ec125457f8afe091a51aca35093a286a509cb5906762eec1f148f18a3e23c44be4a0196a2086c500865103921b424e5c6510e261b421b4c93d0af224ba0e0c35516aa07045728b50838303141ac835516aa0da450981bb03822d3a465cab7156a295a299c38107a9070605680a90e6a086c10a89cb16a2158c28f8a7312fa1cc40e087870d9a2334465875705e214cc5948ad5147626840044a1386b20da41aa80c50376284c39a8b4e942f37046e44a1396a2285c5094a77916a25f252ec233040d28be2fa8a2e94631d3c0d4874a93db2a3c004496394e6295a375c461169d06ee062808b13320d545aa81bb0dd62d4457281a514362c32375cb51161a03144cc835906d20d545aa8ae51436268c375899f06e2160c4d7892f0e9e27343ab887914de299436d8b29001228c456a41bb818a022c4cc835516aa06ec0d28b5115ca286c58641bb818a26641aa8b5503762b945a8489b8ffa232216bc2b1055609120ddc0c513322d445118a5c81170314045835913020d0c19f82a5053e2d4454d81bb161a000c50d8ae509222b8c5aa8b5704d60c7c19380470112091403183bf00fa162c1248b590802271416b41bb96a2267c58685831135022e0458a8b16a2068c0d08bad034a22d400180c5169e147c539897d08be21e45aa859106d20cfc3c28a9d151229dc5ac81bb146a118450d89ed15c611d40a48b57011209142c58962953b22d429788a495172a2c5a742d790260b5a54dc1a103460912113c227040d2a4e4528c11114d2a2e0458a93011622d423b899d15162a245ac846115192a4e5a88b0d143622d400180c515ca2b8c56f8adb16aa2d5c4848355133e2a445408a89151e2d642308a93046614bc454880b152a147c539845f10f216440ff84750b0202242fa858b0dc6023409186590ea21c8407d4a998a5e229254bc64b048d2a5610a8133040d2a4e297858305fa1852548c8b50a5e2292546c52f0d8a22a4091881507b52a2e45a852f11492a1645a897c95072d4450bc7591401022e5a7808b037e022c23b8b0d1436285c5a849c196b23d2c2a587d91ea63d944e049ed96b22b8c5ab8ae516aa05fc175802f00660914131807708ea27b41f04a7d9c9e16447284a359612128c5ac452d8b0626740f3892f0a5a1d3a50bcb0d15ca2d54484899f0b06226a233ca2316a22c345728466942b393c3fe8e508b6315ec49781830e9d119e5aa8a17133e2422045c5b1018a28d44cf85b1161a286c53e8bad037a28545868a1b133e022c40985831251022e5a88ae516aa0d544cf80c50b062d445718b57123e2d643ac8ae516aa12445868929125e1d5440a819d00720f6c1f5846108b6119c103821b0432084c3bf8b6301160cb41914a159506204c5448a1512512a0e586899f16b22a0c23083db102a160c4944a8396a22b945aa835509222c344cf80c513ca119c2bd8207125e253c06a832294fb267c5a88b0d0b06226a51ac343161a28d450d49b187d626c253dc933027e24a253bca891492047c5ac4a5d86aa0da42f24a4996b211841ed8077048a)) (q (ReplayFast.packedGroup 6 0x17f2626c7cb0f7612aa17dc5610b020bea425c84d1096091a625ca7303dd31263fd8a6b10ed10c60668998885b10c42168b62959f2b945674c4787360e7412240c7818e1caa622c21109ed310e325837e9883204c5ac4c3f8f3e1a72202c39b1509078677f840483bf077c0f0833e984b30945ab4c3d829230ee02d80349873206c5424c3794e6148443b4c3591aa2b9457c4c3391aa2c344974c0f91aa303a618c85b15420912616c0d1048930a60f7824a984b208c32a8774984714545754c1b8c9e190a60bcb59141620243b64c15964e2bc437f4a9d96ae136c54e4c138f96240a607c2e3180d302e1df83c50cb229d43654c09834a06ea603cae51775300e0ec8246872b0e541cb82449023200c4088395048903d65ab80f515d61a84329450f81ea2d5a17cc50f05f130061b8834897ff033c39541d98146027c0ec488f8ff6223a291c5230fa92ff611b8b5897f72fec3798b54972b3bb42eecb951dfa1772510ca211eb92f662f68bd90bdd072e0e5824a97f73b9c19b8ee89787152c3008b588fc33aac5e18eac88071f842014bf796c6111c0c5848a805320f40144bc5969e052c5e24bf3932e2fb64b68960892312445a84bcf8b02242a18bca89062d16a62d4855f179d03d632b8a6d063103c64d880f101ea162a3d5c5210f561b2a5f3cdd50dee377c6fa4b618a422d825f1c0cf0ff11a5e34b8b4e97bf2d5c571870c97af2d443cf86f497ab2d443ac82d497a72bfc51884f497a323844728246979f23942c0829486130c2412f829715092f2602085308117108404546ef9bf61bbc6ea8dde974f082c5c282028193032401a4531848a14c401a467587ea2d8a1fecf5b1eba19d41fe4a1987e20ffc5ac824914322e9a5e3cb931e812f1622a82ea97832d6422683da941f2d6422683e287ef0fdc5078b58977b2d541348bb882d3051c0b44bbb961a2b525dccb55064e2df41904bb58f2215ac2f44bb395ca2b525d5cae506fd16ee5aa89690b752e9e001824a9747203c3bb4b7780a62dda5bccb4f02fa2de40bf4841906e21025ceca7314c12e6e5358afc96272d5c12387ed162525ce4b98969063d2e6611c82ea96831bb47584b3f86aa0c1c4cc49ed90fe23240fb824a8b6716cc445443f899a03144f6441b883610fa2fcc6210bf12cd6571847504d62d5a30bc61717d6186a03ec07d04912bae32b8a6d0d95103e7a587d90d7a15042078f531eca1adc37885b5166a2cfa4e0c41713c11f4e29a885e8b8f01c4037848a8b8b14742e385c5134e092a3dfc97b130a2d923c9c44916921dda3a4cb5515d61d22207c40f1381148e5a087d28807148c5a084028d27103c34946a9881e1aa22eecb410bb90bce17987928673285419c43af942a0eba1e5ca1507950cce50a87be858f0bcc199429385e60a4a145c2c705e60a2a05dc2f3017515c616382f30ae10e0e17982c707050dee17982c706f509ee17982c704f50f2617982c7079237823d8c00b0f611af620786bc8a93103c2a4478d881e1e32351c40f0d451ade20786b68faf148c3eb47d58a461f52202cb410809102e5a08f0508152e562918f309727148c79947fd8b4e16ac1234591930a1bfa224c7fd0b222d5211ec4a108920dd411e84bf04fd2e3e2d385ab05c5047608e872c97172d5c124858b04d20efa5c4c145029209125c3cb570492162c13383be841b082c5c8820c94d3298c5348b6497071d6c1534b8185da0e145b1473f8e92302c39f4b7f889a046c1754b7782f22e9c0c04b75853e0a941224b73961a2b225b8c57b12592dbe5aa83550aa518a668d86291a312db666d85a519b9104e266841296d7052c5b4c22b04152d9e28a8b618f3e1b2a5afcf5b16423d72177c2c705e60e0c6c442ed85da0bbc5b14b5d93222582288c5270a220be25adcb4f04562d4e08f817e969b1c5c6cd4b4b86be29525a4c82d1066091a5a3ca7313a92d163ad85770e992d0e4188a5a967b283c1fc8b5894fb29ac52f49c38fe60c623d7c99f13221782005c2f30f5e270c6c386f9167a002a4e1c33300151be60818d748a473cac4e98f2c85e70bcc5a8440f8df22d644e18b4e858f0b1c291840e942b285453e8b5496833c244c38f06967f3f0c1bb4b3d852602ea451c8a316a915f62d9857d05292cee05b823315292cde0a08b2f88961062595c21b14760dfa592c0c513c12c865158a2904952c7e0a5814d14ad26b605b89ac88c311842268a5e963b2d442ae86fa96330d541a44b138fe20c62588c5b30b6e091a587c1f703ca24aa0ecc24703b219ac257489b92d2226a583cb3113762b52581c2470bea192c07d40db81d6048430a40d981b603643094aff8c3203a4309495183da254257ecb570496214c3fb81f910fd2be65868a1a95ef188c28e88bf15eb2f942f549478aee251a575cbe70c752ba655d8be5108d04ee125852f02752b9e31085770c31013e013804f00692b665ab8b51015602bc32a8853039a19ea569c44d0831137e2be84de95831e7c29084fa908f2d443ac884695772d443ac86550cf52ac65a7811f115222ac29d846105d51e6e3cd87a509fd2a9e2908a730bea163a3c3ca6f0f0d2a861318a8483df21e40f7887695232d3c02d8b4f08ba047c0a482ea838b0dfc0e28730950b09d43a24a4994d62d5a51ac52f13e1284603e8337049127c62c1853693db) (ReplayFast.packedGroup 6 0x34563fd84e49a271e9c1054be183da229a30ec0b1015e17e430e8be115cd3446425899512c10be6295835f05f2091a31acb5910461dbc31a88070cca092a5b6cedf1a023bc47668b6c9a1f2c5c18b468f92ce14743474d0d84a6092a5f9c84517e533e629a8616806b33e41254027804e00d2111c2110446082a685c52b048d228e3ad87591145229e4538be11155342610882250415341e29a8860917b22f41254d038422089410342278422089a66fc81319bd22ee3ad875913f622ec1254ce18a8216d42994cdf933a160c58b8c6483832d647a48f4f03812db676d81e11dda2f1c2ee8f531e7a3d947a7878d1ec2150435185330de31bc42da440f99c2103a177cdb116da0bba356ccdf0d591f1e66f87c68b7f337c2df428b96da0a2a2b8cb6d0ae10e0e5b68db1070509ee5b6827a812336c404843c99b622db41e447b19b621ec2005cdb1001636f46e9454199c215022dacce10b69340666f8ec099ff36c46dd4cfd9b6236e267dccdf1d8522464bf889099f3201c42b8be1114d33de4ce852f13c933d64ce85351141199e5ac8b1713661216409876e809b199c24284fe806b013401a4b8d867e0d1e5c6834699e70dc4066833c93531d644d44cef82021cb2021c043019533b632c837e821f043c3964b39967216bc3c44ceb93a627145698b5899d332541298b2099cf193c62745279b622db42b880910df20e0a289c5270a25339653589bb14ad338e4dd8a7c8fc31f8474d4ce19f562c6c7d64cdf9d76337c75d88d91d79337e5aa83071d791bbe6f286ee99bb0dd44d84c1996a222bc45a846d0a03159428085ed8bda2f6c2f841c7839a071a1efc3df024a306443e450186fe14043984cdb8202207266cc0c506b20cfa353cbc71ea518ee229863a86731a9c19c4cd796ae09ac24483c499ab09ac1dd4cd3845a03344814b85899a2e1260fc92d183e24aa668c5991525333e188833c999b25c44c3834686f72db41bd4ccb985a3a8a664cb5512fe15ac3314cc786aa02e41a14cc5907220fc1234cc396ae29ac386437b8c520dea660c99f0b0613aa5c8cb5512d218ea48ec43b123a248c57f4345868e2e441a24cbf903614e2357c6af0c8532f61b5834f068132ee5ab824904d212f265cc3571bea382265bcb5707121b6262cc6fb18b132d608083bc80b30c7c02c832698f32d542b58cb486af31e41ab433998f20ce21becc7906f91ef663c87bc85ef31e417b4cb596aa2b942724bf38b462fca659c5a312e22582658cb5710b6162c2784caf86ca2d5252fc9c51512297a656c423083132ae40a88aa92bf257c069833e98872d442b58c42995308ac10140cb8196015c01a4ca796360c5a652c48709b5328e2638b8499431dd442881cd0495327e4718bba87cf047c1f34c9d8a760baa64dca750a4207ba64ccae511aa2b3264bc5a10f221e2250bc9bf183523e66fc86ef0dee285a47ac15511f223d44f64c9587ee2cf41244b8596d62e1403d4c939b361c6c6ce4bdd900a24e430548c39d56230c75641cb81f6072c36848fd91fa23e41ad41c19ec23d8c11b8f390fc503767558ead01ba0702369c6d317ba1b4232cc65916a132461b48910991f01b41e24c8d8f4e1f2c1054c8b96b2047c5e044b18dd62a242584c89829a141a274ceab09d23ab2643cb0716ad32163358642990723ac5644c81969e08ac0a584ba98ff18e428e85e698fb2bcc5954c7b8eba1d3263cce170f4e385205dc0bb1b12364239fcf5b0e7e3d72375c6eb18ef2a245ac4c7596a22b8c1bf49ff8b5621823f6c7ed13fd31ce2628c7186062782637c4cd018a1782636c269077531ae4058535048d09c6138874489632d6424e84b08eeb2d5c3ba8c0d0e3d31a65a7813705d5062e0c5818716c5319e2b0829498cb24a460e892a92bb257441a833e980b297c6028a5498c72d4457282d498872d44572879f1885318628683950e59317e7b28edf1ea63bc40f08bc698bb031410a85f78bee081a62dc37105ae17825d8c299176131660e2824a98af1eec2d0861898ab1f2c115874e90532ccc3dd85a11051314e599835f0f7631462d087889287239c25645439286150a312c7b50c4a1872307c0a10c1d2ec61a88346873b050c614439b87360e743f749d5933a27c2307c5f50c1d1ee653689d48f671ee43d98deb1bda378c5d88dd4989f2d5c571831897272d44571886e828717ac0a185e8953f34145b6827a942b20fc4598a810a6a2a4a476c12501ee186a3ebc8ed16a11f563d38a9e8817102c3eb43af88161f521abc357075d0b1e1638da8817702ec6d547d797261f5a1e7cb931e850f2e1e58a15079e3a6261cc3cb1d2930b61e58e928fdf033c61647a78f4e2d422ddcb5512d21fbc41b89ed0b7530960558c24980f005461c4793814e273c3c94a01842a2802413c82716a11b9e57286e68b6723442b185b296ff0aac1808aa095d323546034317862e2d6250cc14716fd086e10a821b14761b2a4d5cae916a1266e1c58aa084cb097c1328263149221fa4c0cbaf13011ffe41c89aa8c83132432041b9884606e23f4c8e70fd10aa615487fe8dd32d6424e86e885cf00341734405855a10120ecc0a703b10c261cf83088ceb23942d9466f9eb63d7433786748e7f100450c4169873a05a22b9c73f16a915762ae8573052924ce4cd8932969b2d346ce45fd85e6)))) (q (q (ReplayFast.packedGroup 6 0x126c2604dad82461b12318c8310c6136ae0f389a89b271f2c6c94c518f7631426d4c359088202e227acaff09e926960c5817e91df07345f788ee817f02fc19f46998ac61a62447c2251349207632c881c8e2f1c5c5bc46d192fe223a0e4cb510ca21b440e487329b4f094c2c54da583961c7a6d1c97f0a421512628c79518a136865ac811f141d367e0a58d9e828f051c122805b0975367e26684189b330644124483d96ae0fd653689bb06310fce1fa83f316c51afe41e86be8477128411d84e09b2f20541f04d95933e0dc45e94aa58a963d8211cc23909751d9e5ac8f4b0a962a922f2c5e508761d9a0a3c14f028d364e09182ea9b1f2a8c37c8d4a9b1b03ec4f14a2194423d6a6c5c36f06811b3e4e680db0d9d1b0636086529b0f14441234aa38bfa2a8c64d4d858c9a0c626c1c8151251051e0a38244916f14845398cc510ed0ba602e8371116e0ba2242cdbf1b9212145a843479b020b0416283469b030b04162833e9ab730b46ad47ed8cba19243f64d7f8a3a188c2f54bb58b562ed2664c5830e9d30760c68550952b307466448bb9d661f1a30ec5a50c3922e60628a948d573a6c37686aa89d322e445d434f869e0db41a140dd81ba094c2744d7d869e26c26bdc97f0a2e15126bcc1ad035614345ba87449a0f0d5c5f3cdc917cd1a3e418868e99ff160c4974c79882e33fa4e4c0d113921fba630c2ab18c130466ea8d06876b25fc63c4377876a0dda496c92f182224b2227c53b089d35b617a8d6c9acf359c5a84d7781c621f26b9c5a50f4e17b26b8c50d0b8535be123864f0cf534ae57985691a5535b6412885788da215c29784789ad71fbc2834c018bf217b205cc0b9180131760a08c5c9ad330e47514d678ad61e440e24873927a21ca6b2c1c904952fbe5f787529ac7159c49e8912890b180c3d243d596b22c24242438187020f523b5ca250ed535865f38356976b25fc28b8bb496e330445b84d5f853230023f3c9bd0fcd357613d84d69ab73a8c6a4ceb3194d34c676b87a29a2b0c0c67fc35117192da679f8f4f1ece1adc2a4838119fe0f52339c13316d118e633986389a0f2d446df86f71a2933fe69d86a91ec23d8c2a58f370fc533f67448cbe99f72c542ac4cbf87561bb46a34be986da26c231cc6390e6d2e464b48b910ecf2fa43b3493182c618da3f9c93d1261169e2d387f2960f2c345834c9f9662327a630c30d15090be62d5809d05f1272600b801318c120a60d58013197d1ef63ca88288c8f272432345419066167c68343cb8f7a0f2a17bc2f707950cce17b8332876b15041da43818a820e023e3ccfb0f8d336e67d8ed0994f33ec76742c7858e33fa05dc0bb19fd326e6d38cfc98170f146054ae195c22d52469ca891a611f9e46987e6984b1274653495f89a6257a603c4231935183e04e860e937302bc61247938022301a052c0a50f25236e1c38137084a2b4a15cc8350571087e3d3821e9123236c6a44397872e336a154c9b90551137e2af84de87bf22445aa40f981f20f7a5bfc38b16fd286650c8b4e80bf14ec02f41078cb2041a1ffc3ff103135661818355133109be137874480870a94021428f851e2d4209acb590cd6343a021c135008535166a28f5a9aaf3b5c76d4d5586060bfa694cb5714d61fec18c4d118cd61b125d8c8131a512e5e1aa841713312b9e2bc859a8123024430145c18532170254fc30317611636598883b132a1632537c6b70d522b9a4b6c96d0b4634422dac6b70b69209e39e87888f4b1bdc6fa4427884e07144134591964629bc3d28590881f1f3476f840e8e032a7c1bd8b3b19e114ce2a085328b6b152435485410e020ed42da8376878b0f145ab479b82662d3a1e2c3c5172e0efa026cb51009a1e6c3984d5389fe22925f5c82510ce092a5f0cbeb0509201e5ac880717c21dba6a8cdeb1bda1d7a66dc13119b5353e1ff83c491870f3c7a948bd9d563ab446188bc9a9b14bc30b4d0181b615425a0cb411a01170e06285c2992b3a7c6a34be183f22f82079c0f301e1103e778852303c22f1c207437d9c1a0df231fcf5b192a3d7209dc13b0bf218fa6a5cda519f935262b1857c9a8f3ac4680468f92fe1a3a6a2cd371eb9350e3328a0d0caa1d643464d418122372a69fc0910d4918762bb861c8a6714cc69ec6a91a771c042da4d158d4a0ce2570cae11a2934e676d8b9486af38241ab4a7d936629f269bc3ff08020922347c46d0d1d34d628e88789a673d6c6748f5c855319ac60d40b580ae02d41544d31938a2ccc356c69f1739197e3fd8a6b0d59191e323865f0d5d336e0d38cda8cc319840264d2f8ca21cca576caf115da2d92356c65513d51aae35586ac9a5b1e8437f4d2b927a15ca694c59919e91a665a88af30d3101be101806f0409349e32c80fa904f209c1254d25933a160c30c4d238a36188c3c14d2199da091a5cec831173933b612686708b1f1484539858e9923267464843c1878a0f042488cec9a3f03344f946638ff6198a5b8c93d16e134763e58ba69a372d445798d198cae0dfa1a6c36d069a0d02147caf3051d343e6878b5898cf261c4b6833e8fe7160463347e78fe61f9a448c56b112133864bf87fb10ed2db63d38b6a95cf15243808ce0934329ac4188a608ab326842ac413b95ce04ea0bdce9b1d2205ec74f8cfb16823b3c5b64d1784a620622b0c56109bd) (q (ReplayFast.packedGroup 6 0x3861388f6d0296113462a85ab032212bc5a840df91aa2d5447588e31eda1334592889711d2002428288e71842104c2f0833f06a6261c1a580df0f9608ac3628199031e038461082330b0631543e5822b14463db4266899f112e236c5ab8a6b106228d425181831255038626c879f16a1037e7b684cd067e261c4cf814b05c6042c7b684cd067e261c4cf814b089a0b8c6798375106216e47b6814b089a0b8c2668a4514662a3c06f80e111b62d5c3f685fb0f222d422fdc7870bf6048c50b8b508bf72de417589a5031a14ec13988a909fe11b4319876081bf3db45218a45040e2d443d380df089a236c4ff8b570db62de22dcc8a10a760bac09184af16a1042e3de810a85c3197451741918a423db42268123031e3744170871b03220924129824b106207ba2d5cb5b0b2f33fc3a6452b8f9614ec24544f388da20c469a892089cf2bdc12542f18e9a1a340df81bd141a28ac507427184b609c20aeca751eda17d40ae419597b621ea0bac187032a0b820aecb6111b62d5c3fb8c4e82173db4226820716a21e9c08588db0bea037a085cb510b063db45ab8a6b15c6193c2c8871f10a219ec6c7851d0216285c529887905e21f244d7410b82461ce4175853b13e1038608587950a4223dc3228597099e13cc2bd892a81bf192c26c400991c63db4266889711aa2d544748c2111d6239c00480cd082605745928b8d19e617844c3899f169e08cc0a58f6d169e11342d58517107e081c5a887a701be14ec45484e70a2222c445a88b3148a290c51e8a33151e038429d87a716a23db4226817513fe2a9c3668717099e1b8437d40e196f22d6c2fd40df96a2145c41f8f6d01be3db42268b51148a28f451988790b2e320417588b50d1217ea06fc8a101be0384295814313ca163c46d85b916ad1bee2b286fa93ff113446d816316ae10641cc86908bf7048c3a6857b099e163c46d8b5715c62b622d5c517107e027c7b68b3306be0be42d58515169e17ec46d8b57137629ac2cb8a608bf71e545398143154e165c4f245b995c62aea28ac83f06be27fa288cf6d0d121d5c3ae8a9314662a0454787bf10f1112e1168a9b040510ae7b68411080e290c51e8ad10d22124465d415d9eda0abc41f8cf5148a1502004cf6d001220d41578cf5148a1502004c8e31eda133444b88d516aa23ac0ae8f6d001229142a0415d868a16e44c38351107e10ac41f8f6d0a2e0e6c5a7844d1b3e29d443b8449029610143f7811b089614ec0708c9d02fa07a40b4865902ba2d9c5a8444b907e183a215ccf5148a1502096cb0f03e221ea004c5110012239c47485f48013267c473809f11aa2d5447588e31eda1334592859d112e30846608009112e3db422588e7013e23545aa88eb11c61334592859d18420504215883f10c2144c29d8b4f1902236c5ab89bb14d62984559851511ce027c2ce8583184223ac3e581f30c3228c409685f903e22ec228acc9d02462d444d58b45049607f4429400980122d42288c84919e9002628a8f6d0896160c5aa879f15d62d5c4cd8387107e144430785fb169e14ec3e58ba503e631546cf86190012048c3ae89a914ea189c0be8c070d9a261401645fb9eda1e7c28a8aeb16ae0e1c22584cd0c1e2d3c29d8d9f19022f1450c8a7502461fbc5b386c50e9a15b439185fb0bdd2ec65ef8b5088571334209839b08552db65448bb0912f239c47485f50a822db20f9c7cb045612da096c517024613340a5809f055e11542ce851310c214ec64e8d93025a07cc0fc81fd10fa3304666412d8bf2092c44b812d199a17ba5b6cb59138a04d428240c38bf2315c30d853b0186092c28e88ed10f1030e5a7818302aa1d342f680c316d9370e4e28dc29ba305fc01982ea918f231c52c4ba19b2605e65d0817898ef274c1c7838918ee2d0a61fcb570cae2b8c4284325864a0b4c61f8b509b8f2b8c5664dc58cae2b8c38f425784ea095a4b1c69f12c51a6634c8b509b872cc4544884518091e0e3c185f10bd60b4c4c3831e9ab33ba477387990f422e8e4a2894d16c92a963f88ba28fc703146ac44bd92e22bda133cb570492099c25e46938fc61a4a1e4c3c906ad1aa64c8860a838334ec0e087e5154a1aa26deceef0bb936ee4ca84ac97572eac5a84db9969e2064124811516f136de29d88a09b33195c6274cb5996a2d5a36dc123183518ee3dd874a8b6b1b6c31d41c19e923cfc7a781c11ece16d26c7c86f038e092a6c2c3670865231e6158a56909b2d5c426884b0ca63612462c8c7118a0bc26b1cb89187526965a78133134934661798b4f1b1236446c748f99b92379447c4a4996a21e7c68c45458892098c5248544867b169419e4d29933e26541a147a5813e1fb21e4c37b05e636446a58dcb07921e945a846d58a4229e436a40b986aa02e23d6c7bb14451dee4bf8d628ec70dd41b6818a8ec31eb43bd87630ec11aae74486aa99ff048c0bf45758aea0a520a9c9d3071234a2096c153025a315256ec99519fd065e6cd8d9d169e065c6cc467790622a2433b458d92e2238c2c647978fde2a6c65447878f2e2b743c34677902626744504433886619da6dac303190536ce5a88ae30e5d2cde1168a9b120510ae2158b369b63109459b4897933e0dc444b49e79462279a463c9fb118e0bc26d7c97f0a42179a647c5210d99321664783bc88df11bc64244c186de) (ReplayFast.packedGroup 6 0x27c430b862510f615143e486271166261427f853d15ae1daa09dc805027617e43e5861b0a76225444c8cf71a2e122a0a8cb5102032b8c4d540f1819a2d5c5a888151eda133406880d302ba09440808247169e03c41578a15102615046358b59149629444f886170c4a20a43e486270dc22b42078c8db1881021e47388e90bea03c40ba818f11d623545aa88e30f4e002448b8ee91dae249c4928ec9184205ec0c78f6d11d623545aa88e3082603c40ba8b510422085c3d38009124e249440a88e91842239c0438813100a2d640a88f6d099a20c45a889bb14d62b8c4d5826109e6092c236856d056a0adc5a78b371a3e14343488a4303ca22941078d0a83cb2d447b6874f096e1a240918b4f114a08cc22681e482a32d5c178875902a21d3432e8541048d05ee0bd8b5115c609844d58925100a15041258505041e28d20bdc21519e23db40a084cd102a2d5c0bd881316b20e1c5a78273195108f61238cc50b3a145c0f785f90bd505ee70084131d1236fc3d8837b05e602ec6e687b306662d4437b8ef91baa378c6fc837d185a08f479c8b570c5234141bd8b510282133470080c30a963a6c40986ed100a1f147a58b4f1b1234642df88db0a4e1f3415a82b7090a304429183570fb205ec7cc850d04061f2c62a8a35135108f64098b5882a32d641c384cd19a6054411e81a3037a06fc3fc833b17d21782178c0091eda23ac471808710262d6448b88d516aa104c0788175100a20c45a8892718420bc45a88f6d028214745a78233089a05942d5852f0a210bc612589a90aca17e42cd4273837e322a130c6fb16a1079629d8c68831f03c43d388e911ce314a078c0f1031e00247b688e311d2239c1af89bb166626844418895100a23ac46a8b550826245c49385150a0a04b40f28779041d0796599883114d607943cf8b5083cb1e245a882910b8a0792107cb5115c61e2c32787390cf507962e58878831f2d3c00489271eda05d46108925099a050410382330bee1f2c3a7880516a228d44d440f184c203c45ab81750012249c49288e311aa2d544748c2111d6239c7b684cd0282063c2fb835f03ca3db40a084cd084a1f2c3a3820f169e068c0d087f911b633ac68741e5969e3db40a084cd0bee1094115820f16a2068c0d087910ff21e2446d8ceb026a1ff20c7cf6d028213340c787cb0f76081a0c7cf6d08262d5c3a784b714622d3c1398141099a10941198537031e2d641c38ad3106a22540f2427385e22d3c0918f6d02821334212881513ee0e1c061844d15a60f846348835100a162c29d825316a209cc12542f190262d62139c51d0a2109860788b5702ea002449389251842239c7b684d31666293c5218141040e17dc3e584b714622d3c0f2c1230f9620541198537031e2d641c380c3089a33dc6d383e0831f202433585f9031d03c60ba8f6d028205d40788f6d16ae00240f2840d10262d6446d8b4e83cb05d407880030012249c4928c21102620145ac81e5003e006c5a7881916b603cc62b87ad0bf1079610385f70f9607943a741f380aa122a0f2c9a916a103ce5a782330d2903c62668f6c81df03c407980ef0b1507465a886570f4e1a0407d89a883230a8c20987ef073620820c7c59d0c31060e0f181e510f505d653988e711d217d40ba813d16a105d62fa8541048d05765f180cf01a21fbc382881e827b192c5b04087899a021a096c8e911ce1fb4282410b8e721dfa070c9b109e100260048b4e81870e1c26682af1b61021e1578cf280132d440048505018619740c780870d1211b43cf85650efd021e7b68897089a052c0438835055e030c09180090a0a160c0c7819911aa2d5461080e104a61d6c62a82eb1ba214ec5498a330f3e2d8433e8697157210aa070cf6d010e0abc41a80e11eda225c226814b010e20d415782a30186048c00485050cba160c610853b05d6315429789a9133a229c519892b184207c40968bdb13d903864ce88a881bf2d541aa8085063d030e7b68087055e0024282825117c61fe415b82b5106a23a41718c210b063db40a58251099a07cc070819302163db40a58251099a037c52187bb04061e5c0d680c30e99037e3dd80de821712dc3cb8b33192d03867b6814b04a213343578643148a037e3cb874d0d12229a061c72515a1021e46a8b5511d6238c7b684cd164a0024282825111d20b8c47388971842037c06980cd07361fbc04382e30186197451740c3933e3db422680cd0b06034c0a580c31eda11341cd8d9f099a2d44325815c818717e430c861b0a7632046c9874d16a214bc4d44087868a0d4c4c3834b06a2021c2c182510fde3db41cd80d30296113417180c31eda133446d8b57089a367c53a814b05c619743f6864903e6294c522835f01c2058c0c6820b05e21d645a840e1829611342458b5b0a761d340e68729089210144ce88a08187030c4c382711eda133446d8b5701c2193c5a840e19032094c7b6844d1b3e13345a8815d09cd030e5ad80c31eda133446d8b5706a2261c1cd844d1b3e29d406680d3029626742798621027a14ac30d40c398aa165a043c5f505c214841388f6d089a367c53a85830296038406181230e7213f40e8810b0a4229d427e87a9031e3db40a58087032205d411a8b6304e624cc318410b82fa14ec4ea40c394ea160c7b6814b089a13341308b57133a20c42758c070185))) (q (q (ReplayFast.packedGroup 6 0x1e9c3c7820889a30e04268837698a729fc5328a608cf32d443cf8678959f23545674c4f92fe2fa20bcc17905d5312e4e782e313a233b2620cb0d1991200609b8ceb084a26ec5ab47eb8fd620043bb498f91f20df2316c62d0b3504a653587f1025120e641c86448c4f189c4c7861a960f261c4cc402b961627140ec802a8227044c5a7485996ae25fc3fd88591afe241c12547c399ce2d5a12ac25502a112d65838ee6886f085c25a8437194902fe1aa80be8f831f043e187e11d4502e616b80b889af0dec26b4c318b06267430f4c2b88920ef2613c11f1341128e3ac86890945308641889e4973311b4251cd35094528665a7811f1731282e5ab87f714161c321abce0114320d5a5f6c8d117d930466c88d4a97f32dd41ac80be8e1b1c345ab4bef810a1caa1aec35d1af91dc65ac876d18561dc25f4c52118950e7641d8a7307392f9e4c8880b125128966f18df8943f287c5128b6497cb29cc6474bb19d361bb464a439d92e214842c788f7073927be64989ee821b04340c043d98bf22ec21ebc3d707b1044e089818514a92f7e4188856912f14bc44b4bc58e3209725d8c79115cd2ce60fc8194934326845a74a47948e292c0d347958f2a2ce25d4c0f711552e7e2c1899503cd2ce634f8b3897371eec2c18a3097272d3c02e8b91969e046c4d0c45d05d509be29086c884b7096c1374029848e00a44d04b7b9dce0cb47744b718a76048c5e24b6d933a271a442c18d16b5159e2b3888496cf331452b4b53824629525a5c627131a1862394c53b0dd60baa386c70d17f21ca2583cba31dd12b9e2b285ec95af15941254ad194f2195c5b0402d95b600b2565c6b10a81222e474888a957712442448296954b3ce45e341f3969e06240f946cb8a421b2a442c621127a2b9a0d4c5171891043e33284f481ff03fc087419d833a06a2360cb9b16ad04165ab84891a6e1b04278810504911b065ab82691a9d06a60d4867a8473274436040b584f60dec68280b519e108a645082291151053e5a7814f00ae08e2401c8310da11306181880288a322143cf856b17e236ba117c22f08a2130254cc8d5167e2d5231dc63b1a3a1d2a01ac82510ce0a2401a446f818201042374a55969e05fc5bd8180945f160c58b8dba93df27bc6868196945b143423f4a2b8d3e0a1c6548b4e943306945a88dbf17cd136e10c84da8e0b26ec3824a17900a3192507c70b00060542506cb570cae29b443f85f51b4927fe4cb882f196527de21d880511a21aa21e0cb5704d20fb41e049b7923611b24d0cbd10c891c1657182968127020c049872a856f0adc15a87050ff10116022818e92db2d4432989a1054e249e5408a8f13f51c1608d8704924b0a8c6cf48ef854633623feca790ff921f6606887c91af1c1c3614897916a11e2382c2450e0a33ba0b9c185020a05ca441c8b5153121fe5ab865714da2142434cb5915120f52309c7cb0b06184a431c9c515122952414c2031051210e4e28a8916950f661ec82ea90531f2c4ea47fd9b322d5a3f6cb0915911f9e411866514091ea62ee8d311ddd1e2e2bd893d161a23545b88c328f0f06542b2846c8d2326ec348478590861f9a0c7cb570492162c0c7477989221224643476b8246047c3a5476196660b8c4b14751939e0b8c29a851481730c0c05c473996ae10940224717969e11345a94195832a21fa204c40916f11bfe282865a8df704dc56942058f4e1e4410242c7858e366c05d82931aea2ea46ce46df96ae2d641f88a2c894b2c3425245b58b6a2d520aec15d16ad1b6e14c8da8828f051c5a745e58bca2d52360c8d112d90b8605182e088df00446b143c9813e11ba1c1c38307911abe61386c08d2b238c583465f95e6197a17cc0a105f10bc605382f08d0302745b64515813a1452324cdc516ad08e611c8b4e8c8b26dc5524643836a23ba1dac3b516a918ce6958b54834f1eec64b411d8742069c08e429795a230845654257852e095a10ec21d1b0917ee5f78750807f0ac401f459195be16422f5c7c919f50e7e1cf8c608b4f235c2d345c5801e20a22dcc9870f0905460a88ee6895313141518d14803f02840538b090951006e00f801b032d16ae0128021032d165e2488ae50dbe2d545e58cd48b2701dc03c83da8aeb2e445aa455b8ab615d22b6cb57136a2b8c43445518de63b243d140d381a62d522a2cb510cae1e7c63a4467962e119a12ac2550e1514f63d486fe817b25044c680bc8a5703ec6c7452796a22d5c57e864f172514464e282e313762d641268c3116ad139e5ac83e5173e0f8225bc4cd18b912163fc8c7288570e3c449439b8e0a224a1bcca730a42164a178c5f514e604f2139cbe51b6509c645a8550842314ec25d41e58e361b320c9c3530696062a0c8c353069626c20c7c269078905ee431846d10ba050a0bac449063d057669b8c6d049105467748bfb06f104ee2fc824b0af2186a080c4cd164903c60a584cd07362b4a004c009169d034e12f831e810f04045a84009810e239c47588e911aa2d540048c21124a249c0ba80f1019a034c402813b04a231ac30b81510bf104ee7b6800910262d64226808711ce23ac47488d516aa238c6108925124e05d4078839b1062034c066814114d626ec48b881517c605743f7819104e21d14224813b02f6027c0968193189e2d420bdc449106229ac1238c6b0a2e) (ReplayFast.packedGroup 6 0x2142b64ced9dce0cd47744ceb9d1e20ba673c6290bf9038e07580e30d99336e24f892a99931c4425a40e981d2332266cc11f08ba05e209cc139026e218a1cdc2af073520be3b9882e99af19443694aa5954a3d4a086c1850219299e169856c94b32a045338a588d97195c3654cd58cae1b52407c5a9101d332607185f0905b2d541358489064d15b65aa826b09120c7a059c0ab015e02cc2b647e9905a1fa2660c8e30279329e46a8ad499370c0c1a88d5e8bbb177479e4c978932124c5b14841944a370447c480f848e2f444078840992b13245f34c8f8892302a643c7f911b53216473880b179b26742d84ad382962b4a406c80d11ce119e4ce8466827b25c409e4ba18f961eec101463584c218d25b9cd1304c128b62448a2c964f2d641ee8bcd07c12bbe53c8b2715de25bc6964a5d816e2972444c73106fe22242f643e7889a0f9a3f4c7f10fd12b864bf8ae0944f1d3c5d0874c8f8f3d6c5138f5c8657239c5b9432391761f843e3419396aa062c0c9832b064520be6a4882f0fc31f8474f4c73853a091261ccb5116aa15ac572851d084d131e15784551b3d1066263838f083100ce5a7814b16b600cc64046cb94f21b2a076cd4501da0ff21bdc37b1936362426b4c2d8b062a625f3c0cd0466080a01ec03d04cd05e60bc8b4e976f2d4465c86f697572d54135848901bd079628f81e496bb133428541978672065c69f45dd8bba283c7764989969e017411980688ae33414314857092cb352c37c827a92c326244b289608d4b34fc37c86a48fe715e43f94aa388921e4a0fbc1f103ee21ea54cc99d18c913a627489a8952b2d442b58af3149127de290897110f125d61e18bb7077d01f666b8c8500f909ee13d8c9b1b1235721efc3df16a9258e28c865291bf17f46a08c731ae90f7e3fd8af3152a0f7a41bc7b11981128e3ad84a2851732ec145482f9d6a329a3feceb519b51f1e75a87c68fd73acc66d47c198721f023b9cc391d490b1e61687c080170b1c00540bb817637323a8c0bb1b9d180e05d800a85df0bbc30146a585de1a922fec2ef1b950dee1bd85fc85e70dec179427b84f617f2015cb3100550ade09b82b68a9f267c2a745978b2e2d5a331c66316a900860108b4e8e0323845f34681816627da322c8e31531184e3fe8b5688df08cc309429d853a11ba170c0a705c10be604f82f881fb04c407e440d906a10322b0c57b190d10de46f8560803b00745a7436386c610da29eca71164e25d429e4515813e1a02225c0a10a290bc605182f085ef26545e88960846320dc4708644827b20bc5ae40b5846236245a7813d050e1a7c17b8359096e03142668aa312c617dc13d80b50be61e9c6828bab16aa163438042f79c0236241638c8f05ee0df45128dbf1b9904f66c482c70f7a380422587bd0279112e64782f706fa28946df8dcc827b08c45a78a73096e2e1455181a1034602d41228001027a135433842319b120b1c118869f1c021d44118869f1c0236241638c9505ee0df43b9879f1b120b1c6df8dcd11f217cc5d58b55169e1a8434d8041016e0d642c6870109a614145a786a10d3e010405b828709aa17d41718001089613245648b0c8ee728946df8dcc8ea3341413d8d19192e373c17b837d1b7e23e2380c69f050e28ac2fb844b15520c040ef45f38d6a1acc6ba8d9d05263042118c8310ea238043cf852114e63624163800b169e15346648cd5165230bc06284d312c6346413d87011a0a35d42c7813d0d9a010414982311b22352c5a68c930be617342ce80010fd636fc6e687b305ee0df45128a9b08961cd40a280d50dce31622f9ccd90f3e14843f5824b0bf215942f9897b0f7e1b843b94cd989aa19c266aca7314ae135462547738ee61cc2664c75114e633245398a5713a215042824cc9969e134c2a089631a321c0409e850492c738046c482c7192e373c17b837d1b7e23e23a8c83109aa2ccc3a88962979f23a45e74cc18f663302551ce0105e602ec6ba8aa3192e373c17b837d1b7e23e2660c98f05ed32ce5398b311076295a065c849196501060208149054a032a65dc27b05e51b9659989bb0dc932ce29a860e8df70e6437d4a259baa1bdc5124caf8eb6159a64bc00b1b9e1eca0b9c43502e5325600587b31b7e3732647cdd500161edc3d986f71b823732425c84b14c100d65f0803494fb2a2453e40fd823603f25d5c56b1755322e74d8e9f16811036375840d0a9907465a88b57187e07425ffc58b1a6e21a25d0cb4f0f96048c5d0413f975204fa3f1c4c90fc507065ab8f391e7a2ab435b854903820dda4b9c98712ae0d0a349c87b10f211244b940958d2634ea041c083012a0c140d18bfe84ff128413f44b189622d3a331caf30cc512fe15784bf1b1530362c18995125126e628f86cc8adb2d5c57189b50ada092c60689b897532ea44504c878ad21d6c49e859a98eb2d442b48d1a945314840a143f79eb63d7451483f713dd31ce0818b4e92ef33144bb4c6d8246046c687477b88721dea17fc013001a105c17f4c69898a0e6423f42418a3e0902069ccaf01a528665a7805d08ba2862630c44904c61f0a62ec7c31989315e224827695eb281c12e499794f2277a2a7c5831255113e4cf899706890cee5a78181089e05fa010c05d0a9d007609b8025004200742268db8822f2d6408b83ef067517be57a85ee8f1f)) (q (ReplayFast.packedGroup 6 0x34c2f1841c81a72d5412f80d317722c341698d3c92b31ef469782330d322d540a4830b16b2267467783891712238c2d888150d0517f62fe8959102a303269ec0fb0efe1bd424f89a9100a307a697cb550f7a36dc6e58b568d3305140d58ba683931e1432b8af30d3207225d8c7591a5d2da60d589810082110251fc8f10fae267448841c98bea29b40e447eb8dda1faa3fec6ed11751da65258a450ed100a611885f5005104460888d5e805329e410d82a90a3200a23d5c7a7150621bc4f2458194da195c17885a90f561a846d2442d96ae29b432b87a7043603ec5718519085a1fdc4d48a02885b2d5c53686570a1e0d6c4df8653161a2f442c081e71b1d01f61358489093e0cd4001807c8483253424f8945006e090203ec42d00f90fe67738ee9065a0cd451f43f79e962d6413d8cbb0ea223e41be8ec91ab63a245ab8a6d0cae3cdc6e48f6d1baa358437b8e8f17623b3476d8c3903c21a9c3ee85dd0d6e15241c08d3d15c626ec6c4871f1aba065c79e8b691e9e3d847ad86fd07ee0fe469f8a0f0ff917767a58b591eca3d9c7ad8f5d0dfa3d3c1fc85dc9b971ef453680b709920c0c4c08c950e6a053410d85e315c62caa198cae313762eea0cbcec916aa2e546de8ee71dd22fec3d18331032e1aaa6dbc0b716aa132463883031b5226040a28c94807b2d5c21a803c99eb283c6db4c5f853a2d541858cf49397272c62f4c8f991e21ea6d7ced71b5d2a8640984668df31be460842ad855a2a826e2cb5506ca15b266dc27b0df20a2a5dec3e1022a2ef219bcb5501120cdc2a94bbd84920cc45de42e796aa0c0c1aa848505ce02142c28cdb0aa515fe4ce857f0aad33ee3ee8cfa8da71b4c366864b0a32141266acf3d079e33545568cd78d7a335a673c7d913f21af40f086a719cd37064fd87309b7715243ee8bc70a963d226dbcb950d6e3cf45564db19d361bb43e24c5f83ca092a2d5c80b0b61006e74488f91b920df46ad87d11b5e148c76687d917621af474783771a561bc400d85ab0d6e054462f4da79b5e3a246d34daf8fa23b6c29187b70fb2078435e86a706ee3d943ed4d998f9a358e4fc8d0f8a460784685c7d90d4e33ee35e8ce79eca335e1c087db8d6e1bc2387c70b0e1e335a1e7c3cf0fb533661e78f54978f2f1c3ed4cd5978e3d5261ccee11de51f4676f87d08f6f3b7c77946038c061eda005c00b0f6d1ec63d887b68f67180c3d946bd9f321af23c6cf990f191bc67cc86f0852b0b4c14a4955930e134c4aa8342808b01145aa4bf797ee2d3a321c64316ad18ce3198b548cd329546cc41758cd205d2467c8cf16ad13b62d18d0e891713b42454c2797b630e2025c13300952eae67d8b5495c309ec67349758f3e3352424cc27169d1e9666c8b4e8d032b845aa4597861e2eaa25ccae30b2d029e05387a486cf12e41b345fd8602342a1e4c97516ad0bbe2fe82ee815b02b4340429d801a0a72051c0a307910be642482f892bb134c4ae45fd86f617f2331c66307c5349e1c38925889a2492207cf99081e35846df8dc8970f2a245a148f194e623c2403cba9100e092a133c00304ce2e1c53a8d2692fb20c44be824a98631eec2d08c308a673d9435b8f3d0a921d9c299497d88da25f26a7cb171ac5038e0718a929993239c6644d4b96aa0224496833716dd3326405892885170a2c6a542db85b6207a17ec2fd099d0afe15f8d4e8e1f1c2c3878cc895eb3a2457a4da996aa0c0c14f8cef17f1360e44189e49acb1b4c07d8d64936f267445441c981f621bc0e4824a91b3072c47e447988f21ca445546639636360c2734633927a15a4319866311b22c1a433cb1710ce26da321c6550c860d6a6d3ce8f17623b326d2cbd10ffe091a245c17d0916048c3e5874a98f72c0463d49938a3e264a6cccb7903021bac6db417582ea1c7a6afc1270d9130c629786231861136e187844105ae30ea247c1ab01f90d9e210848f06ce136a1e0c3c10491249621189249ab73a2474d86ed1ab51ff63fe840295eb3a3c5d844bb8a7612ea42ec85510ba1c323fec3391abd1f863528af487b3168405783d882631fac3f087fc821b04c40864d8594421f1c5b2405380a618da604ce9b1ad236125a0c4c91811103e5ac8b570a963ce474d8f6d0f8235a46c285bf081d05ce7488e9f1681012e10a804b02e536464d48a2682d705ac2784d8b87520e9c06f4d858dda35226bec8d5161a279a6bbc0f71aed358e433860d0509357e35587a28cbf190c32f4af586721aaa53fc30918e5298e53f8a6315e9353e06f8b748ccf2d6454486669a77125423f4d2d97a234b2467cb2110a521ce57987fb120e25a446888cf10e62bf269bc77510a2363a69ac42d08d130261c48c089a632c2464c4d2d8aba091a695c091176d34764b88b06803f196c41888e9003d25966c8896490cf2c5c433484396661c121ecc0b107b1007e59989c5003e210a389c71304951dbe5ac881315121dbc0da83168cfb26a433e4d1b833a21bc125442b855e131421546c3855e1b0a68cc987063d30261818489181131e600b801516ea31e268bc44904d6065233ec67d0495344e4bd88b110f105d6386849102e9343e4b8883b05ed3436535865314ad011602c804482af057c0ab86369a170a7c4104cb78cb232da664ccc90e151a56571869499f709ac244805899eb31cc677cb5506ca) (ReplayFast.packedGroup 6 0x1642c586e3191e048c143863a83ff2d5418187bd099226742c18cc9018a1cd441881ff16aa12243d38a731062052c0a680b71196280422c81e702a907fe5d38ba101a63154511891b11d202dc4d484cf100a14d40ff82e68ad3052c0a6821b0a32343205bc83119922b1c4748b4680eb027c5aa87bd1aea0694181858309922d64418899d016e15a45ab838900622c343e48d4b125a24a40f38815101601d4001858b08ee00e203acb5506062d645ab83890f7a13242448b0d018a06b40d58485034a0d54638858314e620c44d4874d024601d425587a708ee0f6c20684610bea2adc5418b1d049501d60a68b8914b201d418f8bb905a625344a2849f09021bd22b4c7ff14e615a426f85f48ad3195c5b04563906229da04fcb31013d0d960698bd30d9e1a6c58841b5836a1d3204fc36516ae027c46a84528aab29cc418856b1b46313c4798c5888a72d6403e83890f3e0fc64ce8bdd14e6160c5ac8831176225f42b483690fe61d6c2b0893d151a18ac316877f16362c0458a881515e22bb427f80391502259c1f886b904b91076178867087ef20c44ce8369147d0d9604f807d1005090e5798a8d0356160c3c280c5106226745ee81c91352092c3d382d5189a158c018865f0882093406a409f8f7a03142658b5910622d54181809f0486027c418836516aa1ef406284cb013e0c0c41883f7042a313423d8ac500610fde56287ff07ee137c2fa43f78cae29ac5b04365958a2d545ab84cb0f7a03141818b0d16b20e242c1899d0062352c0f38929125e313440a87a708ee2ad401c8a830b16000c0aa42439742090c5ab8389158a00c2121c4cb0f7a031439a87a717422f9c51d8ae303360dfa0aac24b02aa3162120c5831dce3ba448c8917129231544d486890a5e26da05bced71d923a6c03e86ed1d121ef470086f71b7e37543d883330f8a16fc14980bb144a0df46ad87d116aa03140d681ab090a0c0c77c8b5910621f2c11980311a0a0e2479b852307ed027e03e87bd026629cc06284cb16aa05245d2814d02960d541818831133a160c04f87350f1e02dc5ab8c7709122c345948ac5156a16c45918c2f0a9a24bc5418031112a1a1412087b5064e150c224845f099d02de539865715c603ec562883114062a0c43787ab0eba1d5c4d48921151e2a042aa89410485027e5aa8355060603142658c7116b206b4286881b00ea027c539865716c1027e5ab848917720c7c1698ac506062c342c18a73018a132c418899d006224bc3e48ab516462f54120407d80fa337c03e809f11a202dc5f9409f8b0601f404f899d0f7a13240628365083a1324062807d016e05140a4844316ea093c0658c0e883b141c5d08a351af902de59884cb0b0601f404f899d0f7a03141b2841d0f7a132c03e80b716b22d5c1c48583133a052c0a681450292110441888d518662ca45918c2f006224ec49b86850f6a2d9220ec507174228d46be436588fa260205bca9500fb01f405b88e3154102de26480b681b7036c4e686c881a736ac62a40b796aa0c0c3de80c516b201f41b2899d01a621d42298b57091209ac2cb8bab105a0e242be81ab016e160445c8215086a020411a8a9c816f114c5ab8b5901a60e245aa83031b8a0b4c3de8b0d06ca20b45d580c50a0e21d42c1807d14e610742558c4d046a28c405b88e315b915f65ab83890912031428388750606160c23f8ba111c6288c24c80b708b110760d580ad0b061c042fa8b570f4e107469e824d152d15662af867488df26742db853508dd114e34a807c865b21bc50640d396aa0c0c5ac807d108a051419687bd029204cc0a680c500fa29b42298b550606160c286879f01a5114e39a8ae30436178c595432d96ae165c1c48b0d16ea2e2453988210bfa205458f8ac7181901f619687bd099203145aa830313021cd410987a70dba31c41b2809f133a160c03e87bd099203145aa830313021cd410a87a718e205340a28da916ae2b8c57585e3165501f62838ba7174208d403e87bd099203145aa830313021cd4571819b165501f65ab8da9175620b46e28389161a171404082d31446196403e892f15720dfa196cb590a2a2a840ec850484bf206c018419b8b9a1764692409f813e337c04f85151a5e2a840ec8bd0813f132404f40d5848e066c3a940899422022418e40b7865a01f2056c8e50af9027e3de89ad016e08cc12f80ad09561e9c5d38b69008216cc28680010bea2c3404f40ad8e562d5c3de8149135a02dc119869904be03545ac8389015a05343c78b0d013f2ec4448884511a2160c3808add192224ec49b8229013e192c5818a8b0e6629c44eb8927165a1f242ac42299622361a056c50d088221144688583133a15ac34188150fe62a6430580ad16022c5455789370f321e8416a8bd5124e1a1a056cbb1015a21144688583133a1fcc54c860b04962c0458a8aaf126e14bc5d482d504521d5c493845313ae30522c0c3590b011cae54a825e8b032dd41a440d58f7a052405b82330d322da4221844104122dd436e80e501aa1caa12fc95916ae1ef411980b704be2e9c5b484ab135a16024acc7bd016e08cc12f84ab0d32010420ecb55061603546e242a1889a0a84656425f8f7a34bc4ac8b57135a29b411986990292053405b825f16aa160c185850d0f3e034a12fc20915c6086c2f18b2a81a729b432b8b5515d6))))) (q (q (q (ReplayFast.packedGroup 6 0x29cc58b87bd0a1a1cd4014824f11ca2e2411f8ba680fb132403e40b78f6a1f245b2407d8f7a02dc0e48ba704661f2c03e81531122160c4ca80c50b861cd406a8b0d0f7a02dc0628735043207245d38225046a08cc115858302a601f4468899500ea2d6422e863b18ca2b740918815127e2c9c1f583e906ba03bc4d8836b170220ec539896904bd03565ab8af30cae29b406a89bd1385072603e8153016e05340998ba503962c340e441cb96ae29b45ab865711a21ef406287350f1e31f463a8b0d15ba2e7c46c41c9828a052422087bd016e031439a821304322e94099878f00fa160c0a9899518ca20544688b9f15ba0da40a6807516b2117441d8a731396072447887d7087507265ac838906b20a641a4836f06d626c41f28493192e0bb469a41558d9e26a206ac5f516ae29b432b87a704360364329832c80fb054c47187bd018a02dc06a8be7174e141c0a9883b14e601f43de80b7018a1cd410a8b5900ea03545398ba717422f9c2c187a702a626540aa83a102361cb4586865901b6034a0aacb5506121ef40628735042a29cc3d38a7f18be093c5ab8ae301ea21b43f885f5043501f6586807c81ab160c3de80b7018a1cd410a8b5506aa0c0c0a9899500ea2d6422e814b029a29cc21681cb09122c340018459173e035441d88ca81ab1e9c5418154816f1ef40e48215135a054c05b81ff12d223445ac807501aa20ec2c18995018a00fc45c8c4d1ae20e7c2248279161a034a13cc9af139a35dc07c8d0084bf1f2c2c18c6506d2034c51889af0d1507260a980b7107607fc53981c9161a1ef40628b5902a6035405b81ff034a224412f838914e6234441d899506d22b7413c87bd14ba1e9c1f8427980fa12ac3d387d711ea10ec2dd85f511e107264b488d1132a072212fca7312d220ec5ab88730ff61aba12bc7071125090e3de807d117107fe5aa830316aa07fc5ab8b5900ea090c02d8b7f0a19090e0a988e303fe2d5c5aa8489161a02dc5ac807514e6054c41d8583132a1174121815303fe2d5c0d28b55161a2e7c5ac807501aa160c22e82331342048c3a683551352000c0e5424384861f2c06980030a3e26bc0e58b7d0d25090e0a981ff16ae06945aa8b0d173e2d6403a80d50b0611744d081230e9a26a40018355039508fe11987cb0b0626541b241ff82a61a5203ec7cb0b06265460680d317a628c448d89af00f9072e5aa8b59071212245868c0d15ba205419b858b177902de0d58b5900ea06b463980b716ae0c3412b40b782a62d640d581ad00ea29fc639829d01aa06945aa8af311a200042c18995018a11041cf86db04ae112405b8215189a1d242b584e5108e255c48e84f4816f2bcc44888d10b0626542fa8a6d0cae2a34287884d06b626fc4a881cb04521e9c05b824a83932c3456e836911fe23ec4808bd513d903560d68b8900022d640a481a50b0606ac0a98075134611041cf844901aa04cc0a6865714da2d8206acb5704ae266c5aa883b14e623444488969113615d435f887704fa179449d82470eb21f5c32882e10cba1e643d086bb01aa1d3434687c9155e08fc2da40f58a1e258c07a415380ea1ef43f18b55018a13245ac845d133a054c39a821303fe141c5d382350b06090c1888999161a30b450b863b102a07240918b2706ba2d5a121c0750f7a1f8c5aa84c9018a054c39a8b590f4e26745ee82430f7a132406281ff0b06054c5d382350e6a084c10c80750fc62d545ac845d053a0a641ac8cbd08860d041d0811b0e5a0b7c32c83e107b626c41f98b1b16ae24b453688fd18f9090e0e48b5707120fc20e4c2150f4e07220ffc1530f7a13240628735042a01d40a28149088226641ac87e316aa1e9c0a68b0d0c8a0fda0a9c075018a13243228b5902a62d5c1c487bd099201d40ff82791062160c0d5899d0fc62d540628a730ac60fc43d387990f42081c62680d300622c0458a852d09b5054e2648b5900ea07fc13c8831034a268c0d681ab0fc62d54062845d14d62bcc3fd863304860c4466782d1160e0b7c46e8877057a248429288870caa2a0c2988c2d02a631341cf8b1b0c860ecc1f242438f7a132403a8279106206b40d587e316aa03141218215007e3134220825e84872bcc0d284c90ac6195c0a9824284f3268c0d580c509920a7422141ff80ea268c0d681ab0fc62d5406284c916b205245c4844308820e7c4188b07089209f44438b0d185902de6268642813f067c3a64075933a01d428a858303b2155a03ac07511c601d404f89fe80fb255c345407580fa1ef403a8583099204cc2e1809f133a09e40ff81ad035603145aa8485016d09e603e8a730f7a01d43208583099204cc2e188b90f96027c5ac8831133a0cc413c856317ba279c4d48b01162a0b9c32b8bf516ae0e241f84331899220c45aa830308f600c205bcb0d016d0b9e545873309fe1b1c4b34075813e20c403a82e711ca23842fa895b12a61f4c17882f685cf01d404f89fe8337315467f407583362d5c03a807d08a607fe2b1879f0aa9066e03a807d10621b4203ac5830f7a0314264807d14e6027c5ac8831133a2d54181835503362d542c180c5013e26740d581ad090a01d458680b683371cd43d381ff0f7a0314264873515c62cac5398831066204ac2b48be71742066a0ffcb57071212245a08b0d03fe000c2978883116a117c28f86eb0892) (q (ReplayFast.packedGroup 6 0x2b8c79c84911d921ef47008d75052609ec3a88a2506fa02d46e48d610f8216fc0058ba70dee37545aa8b590a963d2c76b8c6d00c60f2425c83e907da0fbc21189ef1eda36246ae8d3f06723a4441787d10a4633ec35381e113f20fe40a8845b1ba1005e1228b75054231cc0278f6d18121f442918cfb0d4e07844fc8bfb02a209542c5811511061bac1f040118022005c14f89c083872c345648c8311d2239c2098b4681b7160c5868c550f962be406987250e42036a070ca73000a2c343de82330082091412880e1099a134c56481c30cfd03861288a7306aa03145d3820700c6086410980e109222b8c25c83c905820d3466e834081c32be41838505068e0d3c66386a10a320dd410d80e083871a84282408384f63722040c44904d62d5c32b8ae307e901fe5ac807f01060202087cb95118633ea07dc8e3166227143f640818b0a020204ccdc90f9a35842918c0919cd02062c586628017002c0a5814d02a632ca00dcd59096a1c3c38a89b8801720c4539814d00162d5c32b8b608017001461a8b5506aa05140a48417021e29cc0a6814b0a9a03145448b590016266444f888d16fe134c5c48b1f049e2744171852112ee174c42f400b94e6002c2698153163d002e3de80c500361cd40a48b55028a2704539814d029615345448b590dd6002c08f80991535002e0028b0d0dee1ef4062801b0e6a05140a48b55082e26744e089091d3629cc0a6814b0a9a2a245ac854b1e9636245478a810dda3b240878e890dd63b5c77c8f6d1aea0a4c7008dd500160ccc3e285bf01f600546df81af017606c451284a706fa356c3e881cb1a0a160c1ba808102461dac63d8b450e9a18443da87590d1222a43df868a81f73b243768e9b021e3a243de8e010dee052c0028d891baa002c19987c50b7e29cc0a6854d15122d642a58f4b151e3b5c77c8f6d1aea0a4c5c4824f1b7e02ec512837d1ab61f442c8879f05e2312c06581c90a0a2be204cc1bf0b25020603b859307c2023c252401b9d921bb474d810f1d121ef47008d75052636fc05d87b306661f142df81dd042608640a48b55018a05144e08417121229cc0a6814b000a15345448b590a963d2c6c483550dd63b5c77c8f6d01f6047c04c8d0504f635740e1807704c6164c27384a1136209640408bb90aa60b4c24883b105aa3ce44938b230035070e5ac811f0292052c5c482b917de0aec0e18281053503ee0028b0d0dee3b243768e9b021e3a243de8e011aea0a4c6df80bb0f660ccc3e285bf03ba084c10c87a7028a05245aa8417133a03144e0890914e605340a5854d15122d642a58f4b1b121bac76b8ef91eda28941be8d5b0fa2072c682858301ca0d3c1ba8bef13622e2403b83e102461dac5a2874d0c12184442f80010eb2133c07d8b030e46222a04cc2130432052406281451382105c4848b59069e0dd404c89b1171201dc27341cb9d920a4c05d8a2506fa356c6ea827b1aba37246b08af51d9a3b6c61c819703c2230c2058cfa83933b5c539849115c63ce42918cfb0d4e07844fc8bfb0e1e000c28f88b517fe323a087c005186a29cc08784d3163e054e26a8c4a821f05140a48b55082e031400289c116ea0afc127849115f20bc4473867081ef195c5b0407d8f4e195c07d8a0100fa127c40284ea81df094c5a2881916a5036644b803510ad030606082b3187902e65a28822815b2dd45e4407d8f4e0854501886f1ac901d637c837a80531e9c10a852a800b01f466f80050c821ef40028133017201f40568b5700ea1ef45aa87e3136629ac00289ad026608542c18b17005203645d780ef0f9622e2077c583132a054a056cb5506061ef40028133015a02e206cc5bd16220356626866b0e9502e626485c2815b001403e8075162e160c5aa83550f7a06b45d7813316aa03144d1803f1ae22c64056839505b502b63de81ad175e2d542448133018a268c01f8d7116320e54131825b0e8a0b7402c88190915001600287bd034a328c03a8b550fc6370c03e402991c228ba002c4c9018a1ef403e810f00ea2d543f1883b14e607240ec80ef00fa043c03a8b550fc620ec53981c901b201f42c18b17050a1ef40d681ab14e601d45aa87e3107607640878995136608c458f8b1101722d5408780750fc601f40ec8005049a13b2002cb550912043c03a87e3132a20ec03e81d904620c0c53989b3163e160c58b8285035a06ac1ca80d504c62ee405687b9005217d41148707189a2fac24f8277161e001205cca0b01ee26cc5398a0b0fc6265441d81d904622c441818aef0cae160c3d3802911ca157414a835512c2092c0ba80b901b6281c50480b681ef29746268aff17d503be5ab80f7174e2e8411988e301dd03de5aa848914e601d43f1883b00fa076458b8583021e0a140e5824d053a2f445178355173e2b745888c031a5a0c0c17b8295049625bc28f80f6839706b40d58b55091229cc3f1883b03b22c5c2c183950a1a0c2c0008263177202b42fa8229118e127c3838277183d07260a5814d118d02b62af80ac82a72bfc5ab8b170b0620945f5882310121c340f88c1e824b1fdc440410f80ea2d5459887e281ef160c4ca86930aa6233409280f70402253405b861e81b329b40ec8583132a1ef439a8ba7174208cc07788e511c22f442fa80d9043503be2c18995145e2c4458b810f0e95035632b807d0462) (ReplayFast.packedGroup 6 0x3c5848083159223a447385f50119023e5848ac911ce23a42fa808d95122e72041c005001e03ec26980c51a622d540ec801680ef1f7467d86bd1eb63d741c0840119ea1bc2027c70b00063b9c5fd83130b29005e409880d08ce15fc59f8514801f001461a8005001e2cc44718ac91619003e0078ec916aa002c11487bd018a002c00284d3001e29cc5aa83551d9220c4027825103be01dc5868a43002e1f2c119891b133a288c14480db11d22cfc67b8cd0802f3a243de8e011aea0a4c5ac8dbf01761ecc199800b018a001426981df144a0df416385bf14a2290c1b3825110622c8c5948ef914e62e9c10380630f4e084c0468307167e14140808519080e086c2788f39002e038c6828082811b1ef4062800509a6081c3d38e891c0235d41498b591b7e02ec3d9833303be28941be82c70b7e2944521883116462ca477c8a7306aa2be45718adb1e7207fc6e48d6101c6077203bc0051b123db474487bd1c0235d41498b591b7e02ec3d9833318da20c400584d31df229cc7648b550a963d2c76b8a250dee0df416385bf00ee08cc682899d01b62cfc12087cd039501de7648e891c0235d414980bb0f660ccc512837d058e16fc37b8d891eda134c77c8a7316aa2d642a58f4b1dae081c3d381dd0022356c18388e911ce1f4419f83430bea072c2068d0501ce0baa027c00f0f7a031400584d316aa0d54764804f195201dc3fc81010f5e0c1c0e4407780161ef426985f70f4e08ac6df8ca916b2047c4188ef914e63db40e180771d121ef47008d75052602ec3d983330dda3a6c3e285bf1b122d6408f822b000a2c8c59484d30a963d2c76b800b15c62b6c79c808911f20df46ad87d10a4633ec35381e113f205fc0df4077811a0c1c47488e7067e26742fa854d081a2804369872916b63744175871b005e133c122825300ee2ffc273408d800a2be2027c00f10620314005800509a629cc7648b55161a02343fc8101148629443d7830714361244571804f0466036a027c7bd018a1fe44e0804f02020c0418387af18de0d9c77c835516b200145d38207035e1e9c10981b30362042414184a7011e030465e84bf0a4a26c42d88887191d023e74487bd1c0235d414986f71baa180c1998dbf017628941be82c70b7e3ce40028b0d16b2152c7a58ed713d2356c3e885230fb2023c08a810702a22e2c4fc802303c227bc3538f650f1a134437886a30ece3cf45ca8edb1d9a2bd46b08dc918223622047cb59089a0a6c04b84a5011e0f8440a85b0811b003c74487bd1c0235d414986f71baa180c19980050dda03142698ef914e63b245aa8b590a963d2c76b8f6d1b1202341198d05133a09ec06d8751167e289474d837d0f8a356c2df87d11b7e072a046c005001e36247b68e890f7a38046ba82930dee37543018333161a20c4062800b09a63be45398b5506aa3b245ac854b1e963b5c1038dbf0f4e02ec512837d058e16fc046830711d2239c5598b3f067e26741a185f51506356c20687d1039634142c180e70c6e0bac0f281230ed62d1430884ce811b00143de84d3001603145d381af03660424103821304321e9c6df800f161a20c477c8a7316aa0d545ac8e011436004422e82d7172e32f41a087af1876016c1b785b10a4a01a44d88887020e023443d422984521ef45aa8355018a08c426681df0ff20cfc6da8b0c847f23a44738cc5168d08c653980050cfe1a8434d850515922c32114cb590a963d2c76b8005161a1a4414b8ac91e722b6c56f800911d2239c2fa8dbf044b3a243de8e011aea0a4c37b8dd50c060ccc05d8a2506fa0b1c2df8ef914e60314002867f173a36242668a8f01122cfc6e48d5b1ac2369a10ac6a71d9a078476d87b684032d641a08cbd133e0dbc2d889b11b2d020e0418d6081c72d642a58f4b1dae356c3e885230fb22bd47668edb187207843538f650f1a134437886a30ece3cf45ca801b0e1e233407141ff811236220efc1a1195107765c882e505b20d020e4cb59023e06fc5e088150b61070e5488b9682ff247c5ac8bfb07f2116c08bcdd117fe0f8a044ca731aea0a4c6088d9b1b3a2d34290871d0f7e18c2008cb0d14362b6c7648e891aea0a4c37b8dd50c060ccc05d8a2506fa0b1c2df8d891eda20c45918b2916b2152c7a58ed71ab61f440e481cb148234144ce858313d2220c4d4874f0c221ed46a9400f800a003c59888e315922c32007c00f161a001456488e711d217d40628b55060e104c539867e801f1ef4062800b001e2d54040835509a632a42fb80111552077c54d8341060e013c4cf8005161a06fc57c85b10b06124440a892d022e022401c400f800a2c3400780e19662238c564408996aa02245ff4017869e3374663400f96aa031400288310386134c008800b16b22d54070899d0b0620c45398005161a03142698b291646003c3e58c551236288c3ae80db060e23a44738b3f17f223bc2fa82510d0a091c29a82fd0c29003e3de84d300162d645aa80e1133a34144188a731df20d540628ba7040e1e9c00b830711d2239c5598b3f17f2360419f85f5150609440078c6d00c6103436982471ba205fc64e85190e36086c26782531961005e76487bd1c0235d4149827b0ea228941be8005016a002c0628dbf1b9235843e085bf040e26742c18831161a2d642a58f4b1dae2be45e681e715c6205479c8017000a))) (q (q (ReplayFast.packedGroup 6 0x3154009875f025e36245078c110ea228941be8d5b13f201e477c88e3048501e63e687051e720ebc586840f03c228f402080091591012e3de800b1676341465d801b1c020a8c6df80bb144a0df400280b500161ef445c87cb1676380476b8c350e0a2c345118ec916ae012c5078077081e3be4070846f0ab20b8a03bcd05197636244b240419e962d645ab8f390a96342a00dc7bd0016134c59d88b90f96288c586891b0b063154591899d106a004c4938a35017a26a2009c99d1b0500365728b0b194d002e002800b001a004c4e98d30802720c40098b55001a002c4e980051512301420880fb1612320c08040178d4e01da009c00d166203145aa84d303b2005a008c36f098609fa007cd690ff90036002800b16b2003441889d30e0a2c345ab8ac9070e23a44738b46801b001461a87bd000a134c59880c516aa00341aa899906020c145c48b3f16b2002c57c8ae316ae0e3442d8a7318b60b5c61d8341133e036c06b8206801b001461a800d01960bc4282400d801a001457c400d800a29cc056800d00fa1a6c350809c801b00140058b59166200345ab8b5514e62aac56d84911d920e1c7b6854b07160e3479c8e9b0f7a031477c84d31e9635d41498e011baa1bdc301800f050e29345208d89040e36fc3d380bb144a0df41e58db10b7e3b5c00885f30d6637246ce8d6118121f442918cfb0d4e07843db8edb1d9a2bd40b98081067201e469f841700fe3572008cec91aea0a4c05d8a251baa1bdc30187bd1c020df41e58db10b7e00145988ef916462ca42698ed700362cc45aa80c516462ca4269808100f20c1420b8b75002601043d7853b13d222942c18111125a26a4008401b9ab602243e88dc90a46358467d8af50429003e6ba82931baa1bdc301800500162d64598800d16ae2d545398aab15b6124476483871eda152c1c5838d1e721ef40628ef916462ca42698f4b13a6380476b8b610c9619443928dbf017628941be83cb1b6216fc00d8081001e01e41828b750f5e16c42c181ed0e9a026436f400f9dae00145988b5506aa3b2477c8b2316521ef42698d751c02020403c8417008234142c1827b0e9e24b400787b5063a127c5d188c115022f12056c233133a036a04ecbcd09aa14a203ecd7505261ef40028b3109a636fc05d87b300162d640068b5714e62b6c764854b070e3ce474d8ef916462ca47a589d31c023b5c05687bd018a134c5ac811f001600345ab8b5514e612441c38bcb07160e344e9808100fa2e9c55487af013902b674486ed06661f146c485bf0112263c00d409d837e16c440a83dd0dd62d0a04cc465065d006e7b68d5b10621f4434285230036339a03cc0df17f1003653686571662134c00680790466026447588d5157a2d5448488e90b06239c4ce85f5013a07f40f6854e813300145718af880f3003457186570f7a2cc406284d316b2002c4e980bf11d623545aa89e100f202b45aa8355018a0e341d383a900fa0262056c87f0a1e075c06082870159030653680f6817f00145718af880fb2d540a48b89082e037a006ca6d15c6195c5988ef916462ca42698f4b16b2002c4e98f5d0c9227ac1c3838d074e0e2c1d48f6d001a08ac5d280bf11d623540eb883117722d546c58dbf12122fe44cf88e90bea01f205fc00515c62be2006c00b14da274c32483a916b20e2c1d38ae30f7a0314269800d11d6235406f8b5517120d5404c400d800a003204cc207063e0b4c595400d95c62be2005c00d16ae0014571800b13760a5a014c5f50cfd002e00580051869002e2698b31018a2d541aa80bf11d60d0c4cf800d16ae2b8c32b883d03ae2af43de84d30016031453689bb10a21c7c47485f5013200a42c1809c817f00140068b5715c62be2056ca6d040e00a4595812b0be900a60148206813b1f2c0aa8c54813300a452e40979e7a3d943b3878d0d461bc4268408f911e1382046c79f17c9021626684d3180900ae598802b03b22a2404e86a11095020e58680e080ff010468240318f3e098200ac5ad17d9004e056824480232674418888314e62a4c45988b110ca02dc240816d0eaa067c610400d82a60032007c3151b7e3b9c04c400d801a0014047800d000a004c006800f049e002c182808500220c143de81a3170a2d6408f822b14e6093c418899d08c22d1c6e888e700fd004e5aa8ae5052d00461aa8b590a963d2c76b8005186a2c3434882971d922b2479c8adb15be2cd400488e311ce17d46df8224801b001459884d3186a2d54062800d03b2005a006ca73000a2cc43de84d3001e0054009800b001a1e5c61a8b5506aa03141828343133e02145b7895d172e02fc5868dbf1df22c8c594824f16b23d2c2a58011000a1b9c57c88e708390046008800911ce2acc2fa840d00fa290c018800500123b5c61a8ec91aea0a4c05d8a250f661ef4700837d079636c42df8d5b0fa2267c58686f7150636240e58d051106039c1198c2101060baa018c2070f96220c48d8a23184100460028c351d9235d414980bb144a1ecc3de8e0106fa0f2c6d885bf161a2cc477c800b09a62c8c5948acd00622b8c56d87cb1e72081c3d380111486294407181ff1a0d020e0918b4480fb3b5c7648d75052602ec51287b30f7a38041be83cb1b6216fc6ad87d10dee00143428d890036072c4fc8d0503c2160c52e840b00fa2a9467d400f800a) (ReplayFast.packedGroup 6 0x1ec5b580cf01a21e9c28484c70232311407a8ad08233120c69d408b898a2d3c22a830316a213741c7842b093612541788cc50456052c263808b0f7a2dac2e380710a7629543078119048e00046b542418b4a168403d423f8a3a243c438887c843b0874568408f8b1a2d54181817d098a0abc36b8b5119e613542c18b0d169e052c22a823f16a2135458689bb15c62b54473822916a22d3c5aa830302fa13141578cf309aa26ec5868ae315aa239c0d3814b0dae342404781ae847f2d5c215841905e21ef4662823f055e2d3c22a814b08321084262838f08360c0c26e82ad0926325c447806f041a1fbc038811b14a908fe5ac823f0b3a090c19e423f8b062c3414289c514ea164426a824112f633344cf89430bea300c5308c530c1e2a1c4fd823f16e21d32121c99f128509063cf8af7180e28a412542298bea2b42047c14b055e0c0c2628399165e107c2148c9718d2120c0478b62834f0d7c0d341d9899229cc290879f05e21b2c32b89bb15c628ac35085a5019e03444088649162630fc2b7855f1801064e4188a5e82df05bc0b88c2b186d05f60be8b4e831f092c2b284fa82fb1ef42648b55060608a45ab848916a2064c12081331a1205f45a0822b0a0e0e5c3398b59019e03446b582170b1a2c244e282d710220e5413187030dae126c24a83c504ee1bac5b1818f134905f63de8b51026616342c184c91a122c34114817d16a213540c9822916ae2d5407e8b59138a29cc0ec8b6682fb1cd41018ba1042e08d462a874b128e1d7c091817d026909063cf84d90cb229cc22b858f05e2135411e82311a3a274c4e28b5916fe14e43f7423f8b061f2c62a8b4b13f5064e5a884d50bea07220c7c3fb02461dc20becb55060626641a58b57091211741c48191025e080423f83c5031e124c64b831b032610bc0be846905960b3c2f0423185e229cc5b34229937629ac33f822881eb03d43f885f4823b0c0c0c581590dae047416b422996a22b8c4dd8bbb11ce23a42fa422584a21f0c3f78449073d03f65bf80fd0fdd08762908ac10252157c2fa421b8fbe1ea210ccd571871085676b87d0840308045a7421396aa235434041a992fe26f44df8247198a06a2100c18900aa05f20ffc2af0dae13dc36141ed8c5234146788dc919b62d3a0f2c3a3074a10443f784ee83bf14142ad40a38c9a028a084c42102110776186830f171232520ebca73170d072e6788d05017e1a92051c69b014507264ce88e70b5506ce28281b2838722644ea404f9e72013c5ab41bf8f9618720d7c99d035e04d42bb859f0a6a188430d413596b22c2c4e288311512267440983d50ede160c09a846d115a14d42978505049607f449a41b394f609b4236852f115905fe311817e8363188c6a641af96b2271440681350afd05fe297827082db2e6c00941559aea33c431482ef197238043de412b8a4225aa087c2af099a1782060c83b14e627da033c4d31662019a012c8e3161a2b72011cf3916ae00940118151018104261a98ca4820f098c3f741019a46092a034cee71dd22dec0a8833500d2118c5fb40fb81761eca07bc1d50b61038e7a58f3903c21a9c04b8b950aa236f2070c44905a6241419040df819a0dc42f0409d9d92027206dc607095a167206bc6a70a65034e0668c9a818b0b0c16283bc818335146b140bf99e215c205ac24b027615e42d28c130a6d0056422899105f60054171409796ae3ce42a58096815b132468a4089972a02244618f3700fe33ea04cc70b16be043a044cf3d19b2022404c8cd6813b3b3400d400d83c2102c5ca88c3001a1f742a586bd1e6e13443ed80999eca08dc2ee4089978e1f7411b8f4a810b18842f6407f8a962ff203ecf3916ae3cf466c8aad0d6e1bc46dd84d080f30a8c6aa40779d92006c76686ed1a8d019e77c8d0e809f1f3c5ca852319a9006e76b87d11db630e4687400d83c2102c1e788c30d7a3d943ed84d080172c3464c4005800a002c3de800d096e054c118400d8f7a0014115800b09a622e2002c005001a006c0628b0b138a013c5648b5d0c89013e006801b018a134c3228aa08037001461a801a807f1d7c62a401b8036001401f8005001600345ac801b161a030c4188153009500fe3828b5680373b245aa800d16b2117400286f71baa1ef400581331c02134c5988b3b1df2341406283551172170c01f8cbb167e340c5cb89990f96180c033811b00c636fc76b80bb15f2288c512849115c60df45ab8f3907960874061804f04023db414c8e89058e16fc3e68523008207844fc8ceb1ac201dc6e4400d800a30d4006801b10622a2400289c516aa01e407d80051616320c5aa8101180901e62698b31164a23ac55040538312014a00dc01b000a01e43828b5680f3001400d800b001a20c45ac802b161a054c02540538466014a025ca7314ae2b2434d823e8057133446d401b800a006c3de800b09a622e43e58b3b1662031400689e10bc223ac4cf8b0d0b0628d4069401b986a2d52006c7bd000a006c02589c515122c2c641800d16aa20d40058a73180a0214015843f12121f2c4cf8d6c8097054c0258005082a29cc00d883514ae1a8434d8b0d0a0a2b22025c005186a1bdc6ea87bd00162cec6828cbb0c0638040258e8906663a6c37687c51d9216fc53988b90f962d6400d8835000a040c76b8705161a160c5118b57128e)) (q (ReplayFast.packedGroup 6 0xbc45948591157e2b1426584df08a233145aa817f060612242fc80e10c122e842f785ed0f062d3c0a4814512aa0b4c131824501ca031a046c06f14e614845a8879f011e2afc2c1808d0b12027a046cb51011e2b0c0378ac509be02f42288b5509120c0c1788cc50b0629cc290879f1652164455f84cb01c21ed4083817f0bf2060c2f687830aca098c68b824b118a044409388ed0e9a196404685b902460a1c4e44183839216720bfc1f7030618f2083c45116aa331453985210f3e30dc43c81d9031e08f44668ba303aa18f2070c5830a421d3c48d875d0eae23140ca887903c61efc125871902fd02f65ab86130fe208a2037c06f011e132c066890304662d3a05aca6b053501be0378133169d01be4188b51011e132c55a8abf053a0a8405a813516a2023c2658ab5157e2b142c182b3020e0e2404784cb16a22ad45628abf0566130424c83030912160c14e8b290b2216945f88ba1040a01bc5118c410eba1d5c46280bd12f634744938012817b07c45328b65131a02f439b861504962e8c6bb80e118fd07c668b8879078a14740c8824b1a52079a083c1f1130e2f6c0838583133a079a083c10714461d643e5874d04161e9c0ce4107860612242fc82711a4a1f2c1058b4f0f4e123c083878284e3160c5d08d2909e907c65a8808f09962ad45628abf05660a7457b81f10b0626740f341f18496288c5d08b4f01fa09c20f1c1f103c618f2159c58316aa15ac4bf82ad117e228c21e866d0e990ab65aa897f0ad616945f88205184e179a150c2a102662d3a150c83116a2023c2658ab5157e0a74043858305210a764a387cb16e50a6e464887913ba0a56462867a816b023c26580b5019a240c1198b4e816b02d40998b4e816b023c265858316a22b1455f80b50f4e081410585a50f9626745e940b596a2023c5ab8295016a20c4042808f09962d5c043858314d606fa14ac08f16ae021c5a88ac509be29ac5618ab5052a2d440478b5714d62afc26585a51742288c48d84f2852b21ac57b824b15fa1fdc62e40858aca0212149cb5710a6092c3fb8b38816b261c109830314d62ca42c88ab50b4a257405a429194d606fa05acbf10b96174405a87310fe223140ca428995a206a60d48b4e831f14843cf8be9031d0a0e7648cea844308cc5c4820283b330dc0708ac083272d6458b87f7182e05dc335880e82fb0d4c10b843282f72d644da8ae3161618d2047c08f0f7905b658688310b220f643dd8c3102da092c62080bd124d02d60be85ec81672d5c1398d36812b02a405880b4811f13240478b51169e02540bd81931a3e2dac03d87a70b4a02cc0dd82210606137458d827a81672d5c059821300662d620c9c1d90376064a0bdc095169e13240478b5102f6347c5b5807b0f4e169412c803316b201c4418806084f72d644e2876e84432d542b5897f11aa309c2f4419396b229cc0c9421f8f4e2d542b5897f11aa2b9421341bb968211445aa41698bf217ba038c8af08da17e4573406190262a24453405f96ae1e9c4188a6b1512282c2fc85ed0aca004a019c30301a2033c2848b4f029608ac264844d0e2e320401981bb00e2017c24380610442087c0b181590df605a45f1417b969e02540478b5103b220c411584c904b22d045ac819310c632240a685a504161e9c0bd8b6c84b311445aa41d990622d3c11584c916ae2b8c12c8a6b13763394671821316b22c7c64486eb060612745ad820b01a2033c0ec87a7103606343748261119e14740bf427996162f8417a41c18a7604ea0dfc99d08da2e640ca8bdb0fee277c2fc852f0c3616944144095969e023c5a88271169e132413c814b16a20a0c5a8808f04f22d3c2648d1f012a13546078ae91496150204ace891c0233c41798d8900ea341431480bf11be35847478e9b0ea228941be8ccb15ea04c47648ecd04321bb43d983330f8a22ec10a858d1df20784205827b071e20c437b8dd5089a152c04a8b4f099209e468f8583011e26745a884d504f632140a588310b222b8c53582290056123c0df8be30196004c5cc8205174229144bd858712d9025613f8f391dae36fc5e38edb1dae3ce476486291b1202fc5a781cb032e0ce479e86ab19b22ab43d1840303821f940048f6115421a8c7a58549012a0dda141cb5904fa04d201ac0ab10622c2c544803484fb188413e428185e2348213fc99d0e16283c45a852f022a0fbc371427d8aca20943e58ba11ae6082a13dcb51099209e4047859116ae2b8c5358b4f1a3e052c41881bf00262e645478a8112f627ec33c41bf84c21e9c10281bf041909e60658b5109aa0b8c41881c9168d09c65868759099213542c18c410f6a1f243a68c550cba09c450a85410b3e14d40a68c950416189c3d386e1033909c60e4824684272d542b5821284db2d3c67882f31b1201d46df8dc884bf36fc04840538266014a12cc83114f9090e3fd8af30c9e19543bd824a811f023c2288b5083530a1c64a40f98ff62bcc4bf856b14d603e40d48319120e193c21d8cc51226312428b843881f3147407c85ee845f17d41ce4109898a0504111810882fb0a442ce4109828208bc1578303098a13741c7841b092a2d8c10b810881eb13140a08223045e0c0c03d80cf01a2142408c81fe811f16340be82af16aa0c0c26286d702fa13140478b4f16aa0c0c5a884d501162d5c571822f0f7a) (ReplayFast.packedGroup 6 0xccc512837d058e16fc6ad82150a461bdc6ea8095002204cc5f38d05017e18a44ce88df1ac22bd4766821903c2025c418827904fa2a2442b409796b23d2c020854b0fb21a9c7b68097043636fc3f04107829a05240a281070fde105c68e411d89aa04660e4828081b700440058b55161a2d3c04a813317ce160c08c8f6d00120abc061889316b20e4c1c887ef021e2e844cf8d950d8a27c433580da82332d3c09981191c0233c41798b4f1b1201d43a88a2506fa3a24008800b1d9204cc5f38629017e341446f8d6119d63a3c2c187b306660b1c2df8b55161a1bdc6ea80691df202542a5845d01fa080c5d08c550ed636fc3af82010d4a04bc19c8151197e3b3410c81e1009e3b5c76d411996b209f409a4099817e29cc0b2846116f102265ac8f4b0a961f6404b406980222b8c03484d3052d01a65358b4f021201a4115820d0f4e2b8c5f38ca90b4a02144188583135606fa03fc8bd141e351c09440699dae00440058ec91c023a2467882f3169e362403a87510f660ccc512837d058e16fc0848ae3052e134c5f38629017e341446f8d6119d608545868acd00121bdc6ea809500fe3be4535812700222b8c5868acd1dae3a247008b4f19e20bcc6c4807502120a5c2698be70c5202fc68288df1ac23a3c0058ec91baa01a408e83aa80d32d3c084801111d2239c1148d0907be02540be8a6b1c023a2467882f31b1201d43a887b3066628941be82c70b7e2f9c31480bf1a0a237c6b08ceb042a160c00488eb1df2050c13c827d117a351c76682191db6078420581190b4a03f47a4808901323ba40018623122a186430d87cb0a7601a20a1cb4f0b062c3477c8b591e96117407e82031742315448d8a310ed61d7c45e8201025e351c0a88128824f2bd44188ecd024e086476d8f4b03c2102c67d88c31b7e065a006cb591e960e1c226800d106209fa08cc279040a2e84583811882533b344fc8edb03c2102c04441278b06042413c827d037d04765a786f71c0233c419c8dbf0d490466688823c818f0adc01540b594d602d461440b39a662d7c10081f30eb6048c3e585d4812b2d5c008809509a61c1204acb57012a2d3c0848ca90456083400884d50b4a26ec3d3808515c602cc07280e1018d02565ab89bb00222d5c5a7810915c60a5c2698be7133a160c0088b0d16ae2b8c56688e914d620c405e8111012a0a42088c0ab015e1d640da8852821305340998ad081f32d5c571829681672d5c57186550eea07340558a6b016503d61458d411c022edc1c18d750206097a06ecceb1b3101c607a84d516ae2b8c07280e117b63a2467882f3169e362403a87510f660ccc1638e8f0ee60c8c06e80f91d92352410a8a0f017a3db431185ed0212215476b811100e2047c4248a550a763072088cb5715c60a5a084cb5714d61e1a07ac085052503965ab8a6b10d635fc360824b198a193c4284095812a246c30285650c42246c64685ec81c32d5c535884f18b9031e5a78b5715c62be447480bd02662f9c2c18a6b037d023e2b28621134d022e28e8af702521672038cb5714d62b8c7448b5900de282c4fc8859050501be79b8b5716b23d2411b806680c307bc063401180222ccc0474033815202c428040118022023c55a8b5100c200cc0998b4e80672d4404784cb156a2b0c0378011006601c45a78303195219cc06880cf0f4e0674612881080e300440558b51011e132c0378b4f043e19ca030c79f0a42194453985890cf5017e528858e806702bc0558b570caa29ac65080b28023017c0198b51002201bc0478abf158a01845a8806f011e132c2288b550606004402f84d5055e2cc436b808a80c314843cf84d508a226745aa8b4116b2204c53d846d00c220cc5a48a39151213f4271405f811e00445a8803316ae29445684033802201bc0478b5100be132c562807101ca00ca02fc0e100de023c2658cd300bd039618184cb02120abc59886d680e305045aa83b50fea25fc2b582ad0bf22f62019ccd3169e2dac03d82410f4e00cc0388b5910620182070cb57002201bc0478b5104262cc407a8b4e80bf023c5a88b57042600440378ac309962d3c5b5807b048200cc02f8b58802301bc0478ac316a2004453980e101ca0a1c5c381bb16b1041e539879f11ee063a072cb4f011e00445a8806f099611445aa83031586038424482f109aa331453985210f3e2afc5628ca90b4a0344067817f072a17e42f687830aca098c68b824b1ad6207408840e189aa02f2008c08f00de2ad42658b51002203940708133169d0396418899d169e04cc6548673037616943d38b591832271a070c01116a201bc04784cb16622afc5618223169e32a41158673072e09640dd80d1019e085c1858d6b05ae0e5440882630dae207c13b81190936062c5b18bf714aa10bc22382cd024611a41fd876c802301bc04784cb156a2d445ab8a6b01c200440998b4e81c320c44ce8b4f026632a411586730b4a034406787a7183206544e387f716b22224558881b0aca2054258801280232d440478ac500de132c59884d516ae084c5618b4f195219cc06880cf01ca085c5a7822b08ba004407040e596b220e42fa81d681c30c0c08f881b14aa046408e40c78286027e487824a811b21e443b88c50fe235ba037cb5100de1e7c046809f0352163a04fcb5100de023c046828916ae033453985210f3e)))) (q (q (ReplayFast.packedGroup 6 0x147403f8b571366002c0d28b17035606b43838a6b16a21e4c2248c610e1a022c4fa80b880ff022c154866b14a61da462b887680ab2d5c4dd807f0a76012400581ab035a1c1c5a88b55175e0084039824506062d643c9844900022d5c53580df0b061c34630859d0c4a01544c2897b199a267c1b986170f92177c31186210bae287c153824b143a27ea02ac00b16a22d5402481a516ae0c0c0d581ad0e0e2d3c22a8a6b00e609145ac879318c21124386807f00aa09d42c1808b161a33a45938123168a1d343ac892081230a144d4824b18aa03ba03fc049001606ac0d6870716a22d545d781a5004201cc122830316b21e4c2248275169e131c20f842902822d5c22a8a6b01be160c36b80910a2e20fc2cf8877032a33344cf88ed00fe26ec42e409180922d545ab89bb001606ac0d6870716a201cc122830316b21e4c0008b5714d6318426a824680ff2d645a78b0d144e122c3ad81871642325c01c4073969e131c22a85830282034402d8c3d02ce2c34245402196a2002c02481a516ae06b45a7845514d600844e983990a122d640c9805b162e0242010cb550092002c5a88b4f175e06ac0d6870702822d5c22a8a6b12e2211446b8073131203cc119805d004206340b3816301920c2c122825b0492094c03f8d43018626cc505809e80ff01fc5ac4073969e002c5ab845514d606945a885a3097a26542c18073162e26cc5058091050a0702039c00b035606b43838b5714d62d442d48b5900e6194c181824d016605da039cb59001606942c18b510b4612f45a78845035606b4383814116ae1154535897100e6002c0d28583132a2d3c4228b5708aa29ac02d809b0b4625c45ab8b51155e14844d581ef02d1026e04d809080e70c2c122879300e60994224870d03f226a45868c550e9a07cc0918ce907c1030e2d285af007502ce551824481371fdc587819481232d442d184bd0b063642024cb51024e01245ab84cd0b1a0abc5aa80df018606ba024c04916a201de598870480932d3c5a8884300922d644da8b5115c60a5c5848a5114360aa42a0850480932d44571800b055e133406d8801052e29445278b5501be13540158f3702063b2467882f31b7e03ec7448e01066602ec3148d0519b623e41be82c70b7e372422a810914d6362405f8091176e3a3c675809b1baa1bdc0438af9013a0ce447588e7197e0eac766821900ee3d2c50582a90bf2167412380dd0a2e012468e85ee80ef2d445718af90012085477c80670166000c03b40a3975a2a4454d409b855e00ac2668455175a2d6c11d81a103462a440a38187188e105c13a80a303fe1b5c224809b092e330c1f983e681bb2c2c22a858311ce14142ce824d10c2144c1cd853b113a1d6c51340db96a22b4457189bb14a20a5a04ecd89169e18a40e5407f88ba0e7c13a844900fd0046474883114d61fa429080cb013a17d468985051e96193468787c71442361405b879d1882074c36a400b96a2002c599879100222e3c06d800b16a200444e784d506bd036e3c487ba802300440058b33102d033e5998b5515ca15ac5da8acf11aa0a5c2b982e3171e248c48540c7966620ac3dd402d818e2d3c22685210f2216445c7883112661a7c5398be5052e344c0a5802d16b5031e3be87810a421e445c7883114e61ab45f282971a262a0454781cf0dc10046008800b16a213545998a470656069a03fc2e9032901de7648ed700ee3d6c7ae86fd0c7e2cf4129807e8017002c5a840a38602101204ec0cb106226ec3f4899d161a148454488130146167404a81b10fce265a04cc83f0c1d02560ef82468017002c04a85a3001502565988cc081070b8c04140858b4612f44b8883b031d002e0a980110016134c266883100962c3203dcd8901322d3a005c00b024d01a617880cb0a0a1354140880b10621ddc4ce8a730a421e7c5848a89112e271c42a818f033e15bc502400b9c023a2467882f3169e362403a87510f660ccc03d86ed1d361f14005822b00d23ce477c80950022040c66986731206341405f8dbf0f4e169406880cf0c5203d447c80851d1e2bd41be877306461fac04e899d169e04cc1158b090cee2a24698853b17be2d5413d811f10b618dc175815902c60f44278409d96b2025c0638f6c812f2d647a5854b08a2027203dc00b012e01ec58480db0f3e1354078809700160bc403d8b0901b60372078ca730a42067c553856f014214fa06ec4d5198a2c244ce886910262a2406581b281b729cc290879f05e22d3c1158095023e2a4426a8451198a2d545bf80db1952212452a87970b4a14ec1c68539010a183c32c850504de264c0bf871280f7025c290879f169e002c11580691e7202540088b591522114406e8b551eda00245bf814b055e0e1c03d879701e214e41d683b7077236846058b1b14a22b2206ecb5905e22d3c04a80111d1213542288cc516aa3b245bf80db17ce34147008cf105e62d3c6c480750ea21ecc1998d7515c21bbc1be82c70b7e3b5c1158b591522117408f854b1e963be46e88797071a03fc6df81511aa2055406e40db88a22d543cf814d0b1e041a04bcb4f001608ac04a8011026619cc481809701fa2d545868c98812f2d64584816514aa048c18b400b969e3624034801100163b2404b80db0239025e04b812789aa072414040979df23ce47008e8919e20bcc03a87510f66) (q (ReplayFast.packedGroup 6 0x2d5c4dd80f880631ef40198b55001600c40d581ad0b1a00fa018c00b006606940d581ad16aa2d44239847d08f620c4586858d09aa268c2888051001600cc5aa858d08fa2c3423d84730b0600c402481ae80a30bc405e807f0a1a1fbc12684ef0bc2091c2828c37133e03da024cb57169e04cc4d181ab08ba266c28687ef00b630f42f0833f1a06122c1b7819102b6059c1e14031835e29ac5a78133001600cc2c689a3161a20c423d847d08e6160c0d58b5508ba00c44cd850d0fde016c2908c3d09de178419f8d03091621dc1b7819102b6059c22483c68063002c019808716a22b8c26a8b55134600c45a7845d010e29ac09981ab035a11f44d18511106211ec0f487ef044a07cc34b8001150a096c12382490892145c129846d10f500c62778030807f0b5c06f403380662d440934033807e16340058b550342068c16b80df006601540d7403f969e04cc5a88b0d007e08cc02e80491a9e1d645ac845d1342289c091860d0bf501267008b4f19e20bcc6c480750ea221041be8e891d922d4401f80211b7e37246b08ceb026608cc06682071a060dc45aa803302fa017458687b306660b1c2df80491e723db4005805f1a3a13e44c38051060e0ac416b828d1dae286c0318065172604342488a5505d62d647a48a0f0312058c23182c90cb61f344fc83bd00ce0c4c1fe80ed0709017e5a7803f00ba08cc5a8813316aa163406f80cd106a081c3cf8b510a4229cc0b28061030218246d6403f807e38045a78cf105e6362403a875110820df47448ec916a218a405f8d0511be35846758e8f0066163477c87b306660b1c2df86f71baa012479c80211eda02ac057827917863d2c00d8ecd197e0ce46df809c807f00cc5a8858d1df2012479c8ec91c023a2467882f3169e362403a87510f660ccc420837d058e16fc31480bf1a0a237c6b08ceb042a148c7478583161a1bdc6ea813300423db46df809d067233f4766821903c23b5c76d80171e92152c22e804f141e1a5c01f812e80ab2dfc051404980162d443828ae3169e04cc57c88eb11ce23a402a8bbf055601244aa81e90fde019452a818d00bd01265a885910e0a2ca402a8835010e00cc5718af911ce23a43cf804880bf17d44ba404994d6098405a851d0a2e092c12387f70c9e0a540ca403196a200c4024405596a201dc5aa80df035e2d44005807716aa2d3c02a8ae315f223ac58381e9199a04cc019899b0fde0b945c8405596a2021c5718a6b0f3e0984279404994d613ca019cb5116ae26ec01980bd0f3e157c34e403396a22d5c57189bb14d616443828b2900be20d45df8af911d6239c47480330b4a25cc5ab8ae30b3e167432780490b9e172443c88c50e5d01265ab808715c6023428e852680672d445ab8ae30092017c57c88eb010e20d44dd8a6b00aa10c44c3879f047e00cc14940559d9238047448cf105e62d3c6c480750ea21ecc199805f0562002c1558a9b10820df416385bf16a236fc6e48d6119d60854747802116ae2b8c57c88eb010e1bdc6ea870502663db402a809d1a3a0ce40f487ef19fa0194766821900de0b644d0405f96ae00845a8800b0e0a38047448cf105e62d3c6c480750ea21ecc19981030266012457189bb14d63db47648b5501be341405f86291a821bbc1be82c70b7e017c5d680f5022633ac10a80710b4a1e7c56c8ed7141e27e403780a30f4a0c0416840718092380467882f3169e362403a875102062d5406f80bf1a821bbc1be86291a0a017c07a813300162eb40898b5109aa00845ab89bb00e603843cf8b5116ae2b8c4dd8a6b15b201c2039cb5109aa2d5c57189bb0f3e2d5c5358b5115b2039202fcb4f020601240998b5116ae2b8c4dd8a6b15f22c342c188e70222017c2d2859d0c9e21440398b5116ae2b8c57c88eb1a3a29ac05484f280e71e7c33e405f9d9238047448cf105e62d3c6c480750ea21ecc1998b5501be02fc6a086ef06fa0b1c2df8b511ac233ac10a8b5715c600844dd800b14d62c342c1811115f223ac26a87051eda01545838ccd01c23b5c0f4899f00be1c2c14989f901622d14037813b024614ec4d0405f999a267c0d8405596a22d5c57184d513761e7c072404996a201dc5ab402196a20084178804916aa01545ab8489071e002c0d581ad0e0e06945d7858300e62d44178879f0b52168c042822f00be0284276407386062c3403f8a730a42002c0d581ad0e0e2ebc5a882450fde093408784ef0a06267c2af88b7048e076c039407f8b062d443cf852116aa00045bf82630b3a2d6413b8783050a17e403f8987199a0c9c4a4854e80ff29cc5a8879f0a4213ec2af823c80e70754494405594f22d44568879f0a42002c0d581ad0e0e2ebc5298a4514a208742f5898512f613bc2d287ef000208a42af85f1054e2f5c4fd890d0bf10086024800b035606b45d78021071e095c5a740218092002c5d781ab035a1c1c0a08b57169e115453581a50b062d4401089d307320e8c28481e516b21fbc02d8b17141630f4513848b1352058406a808a804301240058baf035606b4383814116ae2d3c53581a500422d5406f858306062d44039824504b6015458b89b314160a142fc809100fe26144bd84ef199a16940f4899f0c2e23b430c80eb16e2298c63d80b680ff002c5a881a50282160c5a781ab035a1c1c12d8b1716ae29ac4d98a0b0122) (ReplayFast.packedGroup 6 0x6543c189db0b96292201cc3df0912069423b847d08f600e401f879a8073164453583df106211b42798d17032a261c5ed897b00b227644ee899d063e277c33389c705a6000c2c58db3169e00e44938caa807f2b8c3f48b0d0aca1d6c01a891b0e5e1e9c3e5864f0956169404a80cd133a188467c401d96ae2d444188a6b003a2bcc670868f04c2176c2b040358aca2e0a00ec00b001a2d44239847d16ae26ec5718a6b10621e7c309869d0cf211241698d190945005e418816f00762d3a009cb571e72152c299400d801a134c2668b5109aa20c4625804b1619003600688d516a22b942b5859114362c1457d804d002320c4095400d801a2d44093400d8042002c00b8b51001a00740088b5100421e7c5ac89c516120c5c13d8741002615943bf86b503ad004600b8b4f023e0034029800b16a200846df8cf105e6362403a8dc91d92380405d88f906fa356c3768e9b1d1203ec19987c50b7e2d5400e8f6d1062033409985f7175a1e7c08181a3036e2c3401f8ef9006a00447a589c510262a2400980ab010e199412a8601140a071c76b89f903c2013c76d8ecd15ea34ac03d8ab3154100465a88021007e3be40058017036e2d3c00680531b7e33c41798d8900ea3b2470080bb11f20df46ad86ed1d363a2407d83330f8a16fc10a801d1eda01040058b51001a005c010801d10621fa457189bb15f223a4008404196ae3ce42a5812f1a1e054476b89f880272a244188012806b2d3c129856504c21d6c2488ae30efe2d5c32c812f0b162e2c124885b04d2015c49883ba803b03345a781330bee2eb43cf81a303422d543fc87af100200745ac8a891062204c5d48869037a2c34028827b13ca05ec02a401d969e04cc0a78717089a311c0b18d9e8037267440989b708f218446d6401796a2008401f8ef900363ce45ab8ec90dda3a6c7008e891baa33c417986f70c060ccc3e285bf161a00340668b4f1b1208cc0998075040e36fc3a888411b920df46b08d5b15ea08547668219075e078400b8b5100422c3400e827b006a012200ecb51001a2d3c119879f0266006c5868b550082006c5ab842516a200345a7879f004220c45aa8053003a0e1c01980491512004a020cb59138a21a418b812300a2015409a40179eda01044e280170042059431b853b0ced005e7a4876f002e3b5c76d405596ae10945a782530aca09843ad8bff0efe124432c815d09e206142044051969e06245bb4049801a00745a7805302a2006c5ab80211d92380467882f31b1201d43a8884106fa356c5a88dbf1b92358457a8ecd043200fc77c81e10dda3a6c7448dd50dee180c19987c50b7e085479c83af1e961a9c0448b951dae3b6a01fc8e30b522cc404185ad027900ce12985650781006e5a88ae3004200343828af911d629ac418859115c62c3406685830f3e021c13084f3002625ec4aa86eb124e039c513400d96a2049c0108ec91c0233c4179800b001a3db4019803f1b7e02ec0f686ef06fa356c3768e9b1d1203ec19987c50b7e2eb479c8b570b1a3be4418899d0c5234145a88b4f1b12040c09980bf01ea2bd476680970cee27145848813151214ec00d8021001a002c7008f6d006600fc6df8f3916a22d5c74d8ec90dda3a2467882f301f60ccc3e285bf0b1a3be468280bb03da1bbc1be8d5b1b1202fc5a78629020603d457a80970cee14ec5aa8133175a047c1eb863702f20f440ab816a80373d24434876f062e201c00d812304a63d6c1ff8180807f3ce42c68ef9004220c45a88591133a18a46828ec90dda3a6c7448cf105e6375437b8b0d0b06180c5a78d890666336c05f87c50ea2210446f85bf06fa35846ad8af5042a3b34291821903c2010454489c701b2219c45986890aca18842cd87b50f92150a019c00d16a213543828b290fd22c342c18b4f021226ec53588310b22148406585f51a26091c52d868512ea12cc4fd86eb031a066a008cb4f021229ac2fa8a5b12ea1bac442400d80660084005800d16a20042019cb51024d00460a081a103462eb40088b57169e321c0d740119062164426a899d0e0a1fa457189bb1652294452185411106091c3278c1b002222bc33082731a3500464ce89c7152612ec5ac400d80423b247008cf105e634143148b4f19b61d44420837d1ab62d446c480bf11be358457a8ecd04321bb474d8e891baa1bdc30183330f8a16fc10a8583133a163477c81e108163b5c0d78edb0066163477c8b510b2200845a7870515c62ca45288af90a820024282812d00220aa40068f3680672d5c79c854b178e36fc0e58197067201f435580090a8e038a010cb5108a20082018cae516622c3465340218062002c0fd800b004200cc01881f514322d745ac4021969e00cc02e803100162ebc26981f503d600845a8804900622d7401f404985e2142c5ac89a102462c3426a86c50c22331404c82e3009500fe018800b175e134c0198b4f00ba07d40f58b5908ba26840918b0d16a213542c186c5144e182430885ff0a421e7c04c85f105c61c9c14b4033801600cc0188baf09a62d545a8870516ae01545ae8b58806736fc2c68e0119e20bcc5a78d8900ea1d443148d05017e237c377837d1d123b245a88d6119d63a3c37b8dd503960ce467e8ecd00621ecc19982c70b7e002c5d784d300423db477c80330e0a3ce45ae8b591e96152c6d7403396a2))) (q (q (ReplayFast.packedGroup 6 0xdc4c185e680372c345a88ae50ad6169c3c88b331766303c3988b8f0d62209a008c56b0a8900265a880090b42031a004c00916a100363ac83288013002426a8118801330d45a78cf105e6362403a87511c02003400d81331b7e20dc00e88f906fa36c411984d3019a081c10b8dc9044e001c0218b311df22d640298f4b16aa3b2463c85bf166e3b5c6b08c09042a00242a584351a4e09ac7b6801f169e2d64003801d1e96006c00684d3026603341138233040e085c5aa8043166231e459b8e0119e20bcc6c480750ea236fc47c837d1d9237246b08c09106e36c42df8215001209ac21a8b0d06a22f9c6178dc711d61b741b68375136200440738636803f3ce4010802300ce1b744fc836d06ea2fec67684451b7100465aa876302b212341e3831f008e216a004cb0d1662134c1a88ed7019a30bc5a781330466014c5ab8f371b8e23ac004899d0dba25741b683750cde019c4fc8011022a0542007c56b0b3a1e7c147400d803600345a880cb185e1e7c26a899d161a160c0078ab303ce072412385f50c9612cc17087410e8e1dfc51a8ad6801f2d4457c800f0a0a192c33d400f95f21d042578504801b2d4461a8e010c5233c4682800f003a362405f88df16a2358437b8dd51b7e027419c8e9105e61d44420837d1d3635a4003817302621ecc1e58db1001a2d3c00d8f4b16b23b2410a8ecd0432007c00d8b510f3e021c32b8ae30cf61a742c1899d16462ca40658a6d15f2141434d820f146a161c33e84e90a4220c4092401f96ae3ce42a580671a4e3db200ec01d186a2d4200ec01b09a62d6400e8b5716622d545bf8c2f16a22d3c22e80070532037c26a83510392032c1238251095e1fbc19f82ff0bc223ac5c482e51b26007a010cb5711d60c1420b8af910b6124465a401d803a2d4200fc1c3179900765aa800706a2006c269801d1662170200ecb5513762d645a7845d133a160c26a8ae3000e0d4414c8b0d00362b3423888eb11ce0d144af82e503622c8c5948281026600741158848803b2d3c51381330eba1d5c4d484e9091620140c6892b128207f45348b65124e0972005c79f001500665a78b57019a001c152814900ae009c31b858b077e01ac00c401b80362d5c5a8800716b22d3c6938153161a2b2447388e90bea29cc33f401b8e0a2d4200bca6d005100465a78ee916f633b448b818b0cd1003e66d8b4e801b3a6c007400b8d42308a003c00b000e07ec006800b034a001c5a8800d0022006c5a78017161220c43238b3306f209ec37f813904560844225401b80362d44003883109aa2b2c3b0401b969e00340038b5900220de45a8884316ae236c15a800b089a047c1158179005e2a6a00bcb33003d004600388d3001a002c0d28011000e2d445998153102d0046006800716a22ccc5ac801116b22d3c2268b51000e210c5ab8387001a1e44599822b023e00840678831084a04dc39c81790e2e374429d803308da2a4c5198a3d1a2e2aec0af83bc802300b441587ba801b001c3d68021000e05b45a8400790622d44005800d034a00443ac8b0d0b22006c0058b51001a004400b847b08fa11cc0d58b4f0266021c5ab8b0d04f620c43ac85210f3e29cc5eb86511762344c169855f0cf62d5455b8ab9156a30145a38765151e000440580a50dc21fbc1e28475000e261c0c8816f046a12aa00dc5210f3e29cc328867b1a2618bc1378adb0e2202da00bc08716ae2c3413d81ab035a2ebc6438b4e8023007401086ed1d3638047448cf105e6002c0068dbf01f60ccc3e28b51034a02ec512837d199622ec41880351e7200446ba82f10a4229cc1bd83571d1e2bd4098801b001600340d2857b16a21d6c00e80110f3e0984586874d02462d3c48d87cb04a629cc010883108ee11ec55b8ab5163e01a400b401b88da1a3c060887b10f22d547648ef90892261c244821506063b34291899d00b208644e3873f03c23d2c5e386a71eca0084418800b001a2ebc0608b55060629cc2908879130e26744e38cf106f60d5c57a8ec91d9a3be45a881a50dee37546df81ab035a380400d87f9190a0cfc2d280d1179e19c200dcf6d14de36243b384d71e7a3b5c76d8196802f2d3c5ac8461022d0046015846d0022005a00acb31002a00c200bc021001600345d781ad035600740158b55060600e47b68e0116a2069476480351e72163477c846d10622d3c13681331ac22bd4766803f019a08cc00d800d169e00ec0058b5508f612244188b5900a629cc00b81711a2e261c022403f804238045a8800b001a069467882f31b7e02ec512837d1d92356c10c81e10dda3a6c74480fb06661f1466588bb042a148c41886f71baa2ebc04e899d026a0ce44e3854b0d563d2c3ec821b01ad00e62368831133a271c01c402b96a200ac3ad856680732d3c6438b588057007401a802b0042002c0068b51034a15ec3ad8b0d12361d342c8857b1062267426a808f0f6a1f244a5854309fe29945408a93115615340cc8c6a8057002c0068b5116aa20c40a08425071e06942bd875b04a606ac0d68baf161a246c3a687f90f962d3c091899d005620045ac8869102604140c4833a806b2d44535803500721fec3478d7b15e615ac05480b10eb6090c39740398042002c0068b510072007201ac01d001a2d441ef848914d620c4290879f0cae00d4137830308da13cc4cb81211a2e) (ReplayFast.packedGroup 5 0x275444c8a98801700040048b59000e2d44586899d0b061354009830306a2002c5ab80cb0f3e312c00788d50021003e416856d05a62f5c00788e7158a17d45638ab90cfe0dfc53a8cb6801f07244978247093e192c257810b1469002e004800116a2004c0078ae31376001c1a8830309aa160c4ce8b0d0392032c3cf8a6d0cae292400585f5048e0b4c562820f0ada05d40f38a351b1d003e0438583133a2c3446a8785195e003c4fe401396a22d5446a801195ca15ac26a8583133a2c34065879f1762310c5468c63181e27f41238599164614bc009880b124e2282007c00f0361002e0658653002d000601380110012001c069802700122d640088001000e12a418183511a2a20d414f8b510046002c5ab82a5071228b43cf80cd0dba0dd44ce8b4f002a0064599869f18a100665f38221050e093c049801900122d645ab8389002212243cf8b0d000e23543c5800d0e1224441e483ef04cd00662b682d302a608c455a837f0cb20d1c36c4015969e08cc0048b5916ae0e240088489019a0c0c013800706c6240c00e801e80171b945a78a6d13761e7c4ce80cd000e08cc5f387350442240c1438b1f049e002c56280150d3a299c0e8401594da1e1400d400196a200a43cf8b59002200540048b310606001c34a8b5706a215b416980cd071209ac4168bab11c62c343bc89910b5221140138b4f0466249400c80010f2a1eea000c0210a1a35e45eb8001102a29cc2fa86a9027e232c52c8945151e14f46e040218f3e0b4c5ab838904060a1c5eb802b00060082015c991093e116451b86a8805300245ac88e300222d4458687790d2a2d5c1818015000e0d441c48bab007a014c5a7402789920022011c1ab035a2dd405640218b16146c605401f96ae09ac1e283d3079a2d5c13583c507d610d45a78053046601141b089a480372c3412380a70c9a3632008c00909920042009c937131625e431c401196a22d5457280090ad6001c00a8011035a11f4239847b03562dd45c68a490f3e1c24062401199e20bcc6df80bb16a2006c51280fb00122d5400e8e0106fa0f2c00a80071dae033477c8b0d0de6375457288d50dee15ac7638f4b16b22d3c6c4873513e607745f3814d00ea1e9c7b686dd026637240e2899f06e235d40088d610faa278c6d884d71e7230242a58c930b7e34fc3e889f90672148c0f08e9119161f643538ecd1a72004c5ac401d96a22c3457288d50ad61e445998d670b4e2ecc3988c0f171e0be4358878908761cec496401b96aa00240d2822d16a22b9446a856b019a2c3400d890304121e9c5158bd518c61cf43ae87430eae24cc49689370876275c28d86cd0242)) (q (ReplayFast.packedGroup 4 0x2400184c516b2001c15183990002003c5698d27001a0c0c1a8844f0022002400184c516b2001c1518399000200341818351089e003c5698d270b4606c4005401180f216940d8800b9376001c5a88ae303721e7c32b887f1b1d000e004800d000e2d64264800b05320c24001838907422d5c3f78d550d2a2d42001c007001a2d64004800b06121324008830306a200045a78583161a000c5ab8b510ada0b4c3cf801500062d440048011001a0c0c003879f06a22d5c2b682d3105a2c3400085830b46238c5cf8025132a253c5eb8012802b2a7c4cc899f0b4a03443f7850d0a722f5c32c837f0efe2ae43ad81e70027092c2fc80e90c35000e003800900162d3c5868583099200345ac845d06120044181835113762d445718695010e2a7c4cc899f01a21fbc286811b0a7219643cf8081149221bc19282d3063e15b4235887f07b6284c125881500da000c508892a802300240068303000e0d4446a8b5115ca13240058583161a32bc0098a9f1332267c2d281e70021004e21b8b310472327a007c00716ae349c5ac400d80122d442648b550ad62b9446a8007169e004c14c8b0d195e00343cf800f002a2d5449c81e30e910056008824b0b4a146c27d8c67061e11f41868b891741003e000801316aa2c3400740118f3e0034080400f8b06) (ReplayFast.packedGroup 0 0x2d440008005169d00065a8899d09aa00042c18b171286032c6014001969e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000080a00000846000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000080a00000846000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000080a00000846000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 173, 174, 178, 183, 205, 207, 215, 235, 243] 0x808000080a00000846000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
