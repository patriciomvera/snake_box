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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b40ab428f8d963004364428d95f62c145b2428b87822ee41e1428992fe261c5aa8303067d0a1e4988c2112550a164518c1711410a063fd8ae113c108a61148b54848b2d6412281c284ff23bc2d4855884fb23b40a14279899a134c138ca730d2a2a4c137c83114b1099e0b384b084cb20b43f7887684bb148453986ca84b7055c12188051151022e045856f16a9087e154821e821b24a4086892e84b32c343a5425582ba192c321425395ca2b2a128c6690ddd093e0ae864b0d36190a126c80f125108361068baf040d092e5928adf14fa2d02124c7690485091e4528c13115109164e589cd0285090e45a88af02ad090628f88b510f508fe498892f182a2c6c5ac838908fd088649c8220847725ac4b18b6484730d6419f8237861a0c3c09e422983f62434110c93d02ad087e150813c840319a44e6864283ff1be45fe86f283fb234c46b814283f72d544848113121907e6245872c83ef0c14180813c83730a8c0dc41f586160c2409e41f39faa3f920cdc19b1c9907c60cd8e4a83df066c724417382e635920f6c1731ac507ae0b98d6083d305cc6af417d82fa355a0f3c17d1aa907960be8d5283c705f46a8417f82fe34e20eec17f1a6d076e0bf8d3483b305fc69941d7801634a20e9c18919ad07460c48cd4839f062466941cd831233420e5c17b196906060c08ca48393060465141838306325a0c5c183192905de643818b02ee31e20e3c18b18e907165a5827c83872d6458481bb902627e20dcc351067d06de2dc8b370f1106d633186f683531bf432886d0834f18bc3188b64833b1fdc505882a833739040008e42833334ec32c8d3c832f1d5c3ac875b0eba055c46588cd16c90656042807e8327273c4e88142832332b465781858ada2d420bfcd2d02ba34ba0becd4b1a9a19ba0bccd3b173234f20bacd671ad21a5a0b9cd5902c2356a0b5cd1b1a322e4c67840dd81ba3412005c00b1a2a34140b8800b030e062468a816b198e335c674800b031205ec68a816b1a2e33f467f8cf119ca33540c88cc482e3336c5c78cdc82d7341465e8b83197d002e0c98173031233640c38ccb030a32ec0c08cab02fe05c40ba817902fa05ac0058fe31fc230ea005c00b189105ae0b58c5682fb05f4630417982f231ba0bac17518fd05c60b88c8e82ff05fc64e41738312061c0bd8181030633b46778cdd19ae331c6648cbf196e329464b819502ee05cc63b8c7918e6319c03c8c64832b321c3008c82832706240c3817b1a02340c678818f19d2335c6648191996a32b45bf8cae831f33c466d8b8919b9062e0c58c6302b231920c5c17318cd0626666815f199d061e0bd8185197105ee0c3818902f605dc0b98c891916320c63b8c7918e6319c03b8c648313060c64c41878302329a0c2c185030605fc64d4185830232a20c1cc910006324a0c0cc9f02b632820bfc17102f632320b8c17502e231f20bac17902ea31b20bcc17d02f2317a0bec17d02fe3f847ef8c3882ff002c623417d82d631520bdc17102ee31ea0b8c17502e231aa0bac17902ea31720bcc17902f63f7c7ee8c3682f7002c622417982d6314a0bbc17102e631a20b8c17502e2316a0bac17502ee3f747ed8c3482ef002c621417582d631420b9c17118b205cc0ba8fd91fae30c20bac00b187d05ce0b58c4c82e305c40b98fdb1fb230ca0b9c00b188105c6627816b9696312a005cb47187900260048bd7001505a60048bd50015059e0048bd3001505960048bd10015058e0048bc90015001e0048bb5001500160028b75000d05860028b73000d057e0028b71000d000e0028b6f000d00060008b6d000505760008b6b0005056e0008b69000505660008b670005055e5a68b4916c1051e5a58b4716bd050e5a48b4d16b904f65a38b4b16b504e659f800a82632a9c005412d954a002a095ca9f001504a64d7800a824f26b400541259352002a091c829000d048641280068233208c00341139042001a088c81f000d043e40e8006821b206c003410b9032001a084c817000d041e3f3800282071f7c00140ff8fba000a07dc68b000d03e6344800681ef1a1c00340ed8d0a001a075c683000d038e340800681bf19fc00340db8cfa001a06cc67b000d035e33c8006818f190400140b38c7e000a058c63b000502be2cc8006815b165c00340ab8b26001a054c591000d029e2c78006814b163400340a38b16001a050c589000d027e2ab8002813b1554001409b8a9e001a04bc54d000d024e2a5800681231524003408f8a8e001a046c545000d021e2a1800681071504003407d8a7e001a03dc53d000d01e6281800280ef14040014075800e13fc0024073800e13f4002406f800e13ec002406d800e13e4002406b800e13dc0024069800e13d40024067800613cc0004065800613c40004063800613bc0004061800613b4000405f800613ac000405d800613a400040598012139c00540558012139400540538012138c005404b89be0022024c4dd0011011e255800880670e040044031852a0012017c28f000900b6129800080570934000402982560012013c0f7000100960568004804700b400040218056000200fc029000100760028025000d006e0028023000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x22dc75644a9867a2e1c1a3449f84d60c7a123c8a9048e20541f04437848610dc0ab448b819a1324107447595be2b6c5b2447196ae2b945748b5504d60ef2237c343177a0cf2236c93b126e2d92235c34b06d60d1a22ac58304b10f7e22a813708310b9628c887685b31a6c350814283af085410241d1835a06ac09e41cb8cda1bba0e2c331127e2d520c7c6af0d62050a0c4c3df16b1061e0ac850c82ff1aac352814282fb0b9416c833c82f720c4535887e82f32d4439a8bf90e6100be5ac83e307b600bc40a81c482e72d44571864f0e59037633287590e99002e0bc846b02e605f40c08d4902fe07440e5800b02f6061c0c48d291a3234ac66d818f01ba337468d85c3195d037665a8cc901ba337468d85f5197d037666b8cc519aa33ac67e80dd1a21072e0e58ce503ae05ac67c41d183ae05ac0e88cfd1a26002c695446b82ea35ca0bccd851b0611ac0bc8d7488d706046a281e703da07760ba8d708303077423581cf1a2606040e88cfe88d7349c0e78d0d1a0a349468d8b951a31073e0c08cfb19f2063c0c1c17719c106060bb81cb19cd05de0e7846b08da06040c1846702ed11b60c88cb288d710f46614467990214ec64140079c66001c71a44659cda001473744639cf620d473e44579e26268c78a44539ef629d47be426584ca3e941da8fa284cb09945ab444f9f8a05a47e341d39f9a00247e741d1839633ac0e9843d030e331a0e5c1d1089e06440e5444f887a3312223ce5f102a3982220c6570e5910f665e8585197d10ee41e89710a2e21da21cc6630de910de3fa887e885f21e443f851f0212055a215c75b0eb2090a20fc001053e107a214c8a1115614bc202815711762d92202c8b90809109e5408a6714b5107e1308256883b2d4432b8b5115c61e8c399441394ba306c52b440b8e662d42204c6570e65101645f8156880726ec5368a5a87fb167c28a850c87f716742cf814287f320c45358a5a87ef09440a143e796a22b9439743d996a2036c06b872e87af2d4404d815701c603dc39743d58de6036404d815687a72d5c4f28c0f13cd02b605280ad0c290f461e5876b05410f364838b5481b31bbc06c86f287971dbc3b9824287931f1433386ee878f295c6038a5e87732c244e28ac8876f26f44df8142876b2bd45a843b18c2e02841d6c62302ad0eae06684cd06810e76421884902850e6e1f683ef028d0e0e05e80c102790e061d283a302790dfe20f842916c5028630b80a10c250df64848b5486f712241c7847e86f327845ab43778e162d921b9c10505150bd6119813304190b761f28b9d07bd0afe38c871516c909f6477827c852b20dc0a1401f803e09e2149c5a312c109967d18fa505ea2b9c5aa403d929e25240ab403b9072273c52b403995120afa01bc9c9138e050a011c83910ed00866d08db4803f00dc01e801f0042008c01d829500720a4c14d800302b229cc1328b5506760b7434a82d686c315dc3a7435b92662fb4496431392222d52171c81315320a1216ec82f0b4621e42f586210485041e081810710ed02ce4998bef1261008605980210f8a160c58686610e9502ce01081590006268c3e2858301650b2e57e82ca81670c4c16e82e2816302cc0584313961a04344978157015e1d3a170c66913f10a1e462835a84633e3c0b28f90804300e4149803d0042000c539828f046219445a8423186e62a4c4d1853906c100861498039007a000c010822d045608c41688579152629cc4d1853905c20d82010ca7316a2056400189a3006e00f414d801f00460c4c4bf8b55060e14e401c8011001a0a3c328864b15260d842bc831502860a1c1b8802086e715945a84363975a0812170c6fd05c21bc21b0c1570486201441888ac857b08ac15e435b8c4e26c2185c81316120c2a1abc1570fea2442132c2f10ace158413287f506ae055c0a186fd0d1e1b3a1abc2f10ace158413287f5028619140ab433b86822f1419e43398d2a296a197cec51da50cae34a8a9310620bea194cf1f02c63c82192ca9314c10c667d7831886370884496428388ca0a0a174c2e91f710c661748fb685fb0bf45aa431793fe2d6216dc31716a109b613682da862f1d643a942db8ffe2d5a16bc6cd01c61b2a168c9a70a720b32010c0390d2a29cc4d1803d0042008c00f800312f62614144831311d60dbc16b87950f7e0b4216bc20705ae1eac16886cd16a21edc3e6870316ca0a3456d8acc85a329cc34a86cd05b60b4218ac59d0ab10c4e4c38971067d0a9e14482a705350c2e15c892885ff201449842fd86462ee419242fb94b630bc52c42f98dfe1c0c5b242f79eb60fc47ae42f59f4612447d2428796a2202c416828712520bcc42a82430fd202bc556873085e722ac5f188a885e321dc60b887485d7252c5b242e99f66059c7da42e3961a1d2a170c0d701b21b2216ec66705710b6e36e86d905990b5e0ac800d13a2064c15c859d0ab10afe5398831057d0b56585866d0e950ae647482b885a31bfc38182d1051a24bc4a58b6505a72ca45a242d18e061bf4146810d02ad0b3e4718259161a04343a780db02ad0b363098bf10c290b2e5838b64859302bc0ab42bf966a271452f42bd834a080a144c97105110aee34a8a60816302c436542b991ce050a153c79f16a10a8645888b316c90a6e2f48bf10bcd0a564c3897106810a4e3cf8b508523)) (q (ReplayFast.packedGroup 6 0x17f604d86cc8a27144c0c345fb8cc21d643a845f981f6037c3a845f78ca2152c3ac45f594d61fec048c877012221fa1abcb55045208842b483568be7147431185ee8bcb08840ab87f50a151786086874f0eb2055a2efc6210af218622eec42507bd176e5aa87fb15e60df22ebc52114f221da2eac57f09b110fe21f84188ba725fc290856b0f3e17a22e5c92f0b961d3a2e8c213044a08322e7c213044608222e5c75904410676330819c8b7719b42c18b170e950ed657b83b516a902a627780a908150e4e5ab83930b7513565aa8af309a9030e05f80c30279172633287508923069424845c78f1e1a443c445c58a2e061a2e1ca850e061bca2e0c8a1114a042c1ea45bf8a32061a2dec38d071604f22ddcb5709ea13dc3fb865502ad046627b811906f116be32a85468b3b1e3c2cdc69f0f1116665aa85690a9202bc28245978aee1d6c3a98bff0e9d124606284908727282c506815687230e441c9459584be141a01fc03f018604d401a459384c6141a2c8c3a1073e04f22c7c69f14e6104a2c6c48908fd127e5aa83b515c62d5c5aa81f706a2127a248c22b042a04cc10742dd85ba2d621dac3b509222d5a0a7c041029e00d22c5c5b109b10da61b4898116a9135e15a82b70279129e4e089c30285115e4e0824b9016150a0b4c96f02d21e8412543159af2364a143cd791b1906560ad801303ea065205ec97b02c60a1a03fc15b017a02140d1807e84cb23a42af815b0afe0c52118c7a102d225f453e8af1168107ce26b84a682ef05dc22b419182ee34240c881f31a4107c60bb823103e2342a0f5c1eb04c9111e22382648b133d5c7b545879eae3da22bacf351e89079678181e48adf3b8c77b456d9d4e3ada2b3cea91d6d156e7548eb88ab3076474b40079c22001a2abce13000d13766f48dfc895f379c6fe44679bd237fa232cdbd1ba1002e0058dae88c7002c6d644579a1208c20bbc45702ee338a22bccdf19ed074e7de81d283db3eec0e941e79f7a3f020eecfbb1f8102ee05d8d96830302ec6ca400b8176002c6cc417582ea35f205dc45703ba07b40f380bb0302351a22bc1751b01114e0ba8d7e83a73efc0e942e99f620ba2132cf9f04c9113e7cd84dc83d73de40f544479eee07aa0f4cf7503d110f67b981e883cb3c440f241e39e1e078a194cf0d0652115c78c432986523c920ecce5d03b1073672d81cc833739640cd40079c46001a0e4ce210391071e70f81c68463347c0c841f39a0e07c666f8cf2831731cc0c541ef98e2062a0e9c1ef03a6113c7e541d383a63f4a0f7c1f303de113c7e441ef83a63f420f5c1eb1f1a114c7c141eb84623e5a0f4c1e91f16114c7c041e984623e520f2c1e508ae3c720f2c3291e51078e0f184571e35078e1948f2683b307640f184471cd5078e2328e7883b3118c74341cd839a07642238e6883b3119473b41cd88c63a120cdc19b039a111c73341cd88ca39d20cdc4631d05001e0cd8007095e38c2003c0071c7d07260f881c9095e38ba0e4c0071c79071e0f781c7095e38b20e3c0071c7505d60ba81eb0176350c0f2417582ea35ba0c8c19103d2078c0ec8d40832305d46b6418b839a10f40c881c90316071c23343fd85b20e740a1853507f90dde49d893706ee088225ec355097915561aa8b5515c212f221cc6fd0871154e0b48b23168109be539826e81fb05741c6810101f911c657184708aa305641fe437396ae0fbc1b94257800209841c5825685a705740a2811b01f9002600482d285b7056c18a427f82b609fa0cec1a505b50016002819c84030574100454f8bd62f9c2f8454d840a2e94104454b96a21cd45f4873285170a2c5ab43db87b62d622a4c73116a1151e3978b508a8b1cd45a8431f863e2d522a1c0010fd105960b28aa88a83278c5ab453f94062d620b3c167164114f64fc8b588a3728045ac44db82d2136a286c15f0b35142e4878b548a13242c5aa45078002095a282c90d16a9140e0018550877b0ef45ab450182ba03f218ec31d16a90c861908b5486470c8c5aa4327864e2d521c2c163070913fe0b0868c89fb056c03f403582b200d21e2c3c516ad0eee1dd8b5687830f045ab43bf877e2d5a1e1c3c316ad0f761ee8b5887cb0f945ac43e387c62d621f0c3e116b104be0b0812e88d305942344071800601c227dc15d0c8513e64f28b5689ef279c5ab44f593d22d5a279c169168113c60048b4489df1cb45a844e193be2d5a26cc15b0ab1076e00484e0839f1a5453986ce83071c0c53b86ce82e32d5c53c83b506f102ee0ed80bb1a4634643148d1a817713640e78d0502e2073c68284d90176060c67b8cdf039a10f40c881c90316119c0e38c7116ee31ca0b8ccf119ea05c40c140bb99b602ec66e44ed845a083a275cee7007a3ba2274cb510ad62b9432c872c855b0ab4159813c86bf0d7c4b4834089cf366c3828d9c85030a045ab4393872604f2260c00909821382272c159106614dc28641b58dfa06d2271ca8b09bf297460c8a5488cf119c64241cf839e3432132c2651f5113761328fa689b3073c6874191832232c221ec43d198113565aa87fb13022422267cb510eb61cc2221c45908862d8a25ecb5506be1fec48844bb9bd61d7c6f644b796a21d643288734896b2d445b284750eba1cc2258cee7127e3ba2257ce270f963892256cdf91bd637b45d844ab9d56) (ReplayFast.packedGroup 6 0x3dc071808a84030b2c062822909520d641aa83690d661a545aa83d9138a2c2456a8b291646080406c86f30dba1c341bb881306b50f9e34686328117022c1f3464796aa056c2b1813d0a0a04fc53981a90f421e6423646038326191a2aac35906d20d545aa8b570c0617d41108554881f198c28d80f90ded0806584835516aa14b429986dd0cc61bdc07c80f701c628141f38201101e1a9a1ecc0c5041208bc1ac835506d21acc34a85cf16aa0d741a78b590d7a1c4c5ac80c5041208bc102835906aa0da435986950b9e2d541ae834f0a5a14cc36e86030cbe1c5c5ac869502a2103c1ec86fd02b61bdc0c9866f0cb60f840a1827b0dc51c5e53982fa8e27036437786dd0cde17d41f1865f16ad1af635e849d0d850f8e5ac818917760f8a359cb550a9a08ac18d821b04062d440a68a730d461acc2fec51f0bfa18ca351cb5104361a8c32880f70da118fe32887130da108a61aa8b5504522b945a8422986b20b2c1aa8369018a12a41148b5504361c5c5a885f684531534104822d0d2a2a4c4ce8539114a170406c88b50af218fc11446b58a7226742e08553927a15e449742cb86aa2d541658ae516a10b2e062835906aa2d541b4872309520b2c54985528cef2adc55a8a568ceb19dc367467384360854339455386b20d545aa86950d1618ca1ebc1cb0cda1ad2165c06d00d2153410d82150cea2d442b1851f14e618cc2a483d70aa61b3446688cb0eae065c1658b2915aa28ec4d080088e472d4436e8b0d0bf51c7e6e08dc88e3b2b0455f8a548e2f1c5c5a847198cc21d4407b86f68e2f2d54359870b916a18ca382c233040d191616c86448df7273c37146f18e9e036c3a546ed951e0022301cb5713761fec53586028dc71fbc2a144a9818a06f431d835516aa1b8c2548b5115ca06943618b0c89532d4458680c50c760d641b4835516aa2b94361863d0952267c1b885830ca624bc3a7808d0eae21e45378a6508da2ca40048a3115a91b8e06281bd0c760d545aa86e3034a2d4457286c316191b8e062863b06aa2d543718ae516a11bae3fe80908dcf086c10a8a7303511b9615882ab02791b8e062863b16a21b1436e41bd837a22d431746db8342068c09e4227844e081a36bc8a51822229a2f0c52f11491116325814286370854099820684df2d443ac86a2837b031413781bd037e06f423b8b0d0d8617845a8426f863609bc5d681a103462d4436d8b51018a11145728b5506aa0cfc26b832a888b2d4406286e31526031423082070d5a036429b86d706aa0cfc26b8a7308891b8e36e833f09ae0caa36dc6c315ca2d541aa833f09ae0caa137ca93161a1b0c1378b50865729cc19546d78d5a2d541ec8a7308891b06727826d1ca11af658484a316b117865868ae516aa18144cf85830bc1118635180db01ee1a5437b445b9c9e1ff472843d996a2054c09e86fd00021bdc32d83d8888b1b6c52c43238af624bc057874e84df2c3457285fb16aa1b044cf8604837b0c6c06286d7133e0c6c58686c30dc62eb40de86bd161a1b0c4cf826f1026160c494426f96a22b945aa8355133e03142c18b5115c62d5c2228b590eb22b945aa83b5161a24a44978755102a035c16e83db07d6118422d826f040e086c10c82130a8a2d8c045832d06451af6372881315121af449446e5961a267c5ac86e508c20f6c40a858312511b965a88ae516aa0d541da8b0d133e031433f826f0af6081c497894f01aa0c8a371c99f16a22c342c185e08daf0d0c58686d70d85197e1f5865e8dc324cc05289288dbb0d541b483568db72aec52d46d98432084c5b146d786aa2d545728b508c8b191427d46c5961a160c22a80db0e9d09be0a5814d04de29cc5588a5a8d872b3c6178acc86370c6c0d28b0d16a2267c2c185e0863706945868b510c0a2d542c1831a8d83178435ec57b0cfd1ade3368a8b03961ad604186f68d331d5c34c46b396aa086c2cc815714e61fd443f812106251abe5ee887c8b931d642e4417b8ff605ea204c21b08122d421ecc3d90d4f158c0a146a396a2086c328840a8d3f13ec0a140ed81da102a34ec23508b6076a323c1430c8e13ea34cc75d16c91a3e76f8ef08d1b026c04386f88103020427e468b80da01a404383d48d1308cc343c14b040500fe02d803e84ef09dc283408d811a01ec30a4685818a0d6419f82a5053e074231ac6770c6904e609c8b648d072014499812111551a06110892e8cff090c0ab8805115519f61aa833e811f1b2c04786d08cf7299c5388b648cf30b6452b41cf839e19de5fa86cc8ceb086c10a851f14e618cc048809b0fde0b6436646738a3e29cc38086cc8ce3204c54488aa838b07140a3465f87d22d8a329c087012e185217ac21505e919260d285fb17de0672321c80b0fe226f42a146418eb6055a31fc0a70c2911162228b588c7b0ac415581d08c770d0c5df833e8c6f1a3c34981428c6b1b24367821b0d2e0832317c617182218ba319c51f0c4d18be2988a93114d189e539862590f2302c43d46178a622a4c4524611824624c2171c53905c50a462c1892f021a0a4430c45e18bc21d6c3a7460d8486055c3fb817a8b971944277431b8b961d3c6088759063511161f4844507c5182e3ad857b0e9d18261108157100a24ca303c7f7118e21ea302c0c506aa0d0a301c37901da13d2300c203174608222ffc51f10f2))) (q (q (ReplayFast.packedGroup 6 0x1b2a3dbcdd50976377c6fa47298a421ca2004c7cd00111ebe5a8879f096d1eb65a8875903211ea65418a9108d91e8e03e86f1052109662c082588f2f238447281428f1b23942c084d886130c2412f8297090112b66fd84ad1baa377a3c3c20b170a080a3c2c1a5159103260648034870704f41c180348a2b14dc3498515030d139634984e485931bc43a782c912591d963b28f408f072d6422683da8f032d5413483208d5f1abc179477f961a2b52190cb55064e2df4190477d95ca2b523bdc80f0a851de641d86468eef29cc53041c39532070a3bac97312d20c7a3b8c8370a851dbe404892c8edb0d54183863a812321fc048812102ad17562d985d48aab1edc2aa441b883610fa1d6c62107591da6337866d031100c601881468e33195c53686ca8b8f1efc2e3468d89a2131c56545bf83ee19f22bac5350b7d05c65ab87f102e115664bd898516c9142613687230a85119654288b30dad114e5aa868d0a11079638c81e486531c6419441998332114a0cdc45b0335073622d81cc83e3116c2ac4181833206020bac19902e902ee0cc80ba831706640c581f082d706640c5816a888f002c23241ef83de111a0f5c1ef03d507a60f781e8887b07bc21e45238a4615d20f1c71903c51d9e2918f308ecb148c7994449930a13ca136c7fd04da2d5211ec4a108920dd411e84bf03b51d8e2d385ab03251d8608e85008ea31e4439e4749828a052409e4747819e03441c8473996aa050c39c87ef06f91d162cf86ab0b891d060a8815302790ec6036852d07611cfe3ad8178870b0bb41c28b628e7b1efc35487888a0b142460585048e73237446f81428e6f0a7c152813c8e6b2c3456447338af624b2398cb0b0cda1d42397cb5506aa0bf2314cd1b0c523462396ccdb0b4a33720dcc4cd03711cae0a5822b04151ca63cf86ca85df08b405b820885db0bb41778b628a4f26444b045118a4e14440c34723905a20cc0a1471794e619e2360c83114b5118e3f98378831b267c4c8833a8017066423186c11b0e063438b800a8d830604005418d831a35d2291cf2b13a63cb20ccc19916a107be7c38a928317062c29181ee88b7116c3608b548e333c244c38f068e2f05d405d45e58bca2d522bec5b30afa1362389c0b704660c6a37ec1410896106237dc5b70a6616fa37cc21b045213ba376c0c50cf90146028801f00691bae0a5814d14ad0bd605b82f48dcf050c0bf82cb8b6e14cc0c3409d8596146a03cc09d00f2050a371c5b30b6e050a36ec121021624aa0e7c7010d2a073a01bc143006e19ac12746b592d21baa359cb3113762b52357c121021624ca309c14305b2192c04740938106024c30a407780f201dc309407d8c3201f43094611821e1842353cb0d0d85188e311851d0be62f942f5468d97ce0c4a32dc65b17ca16ba027c01f009e00d2343c44d08310b6e2be82da8ce31e7c290829a8b5f2d443ac85ae8cb72d443ac86550815191e53982ba8c0729e432b828e8b971e6c3d282a08b1b098c24044a9952614e4450411190f2044443b40958d2a0252251c14302fe196c30140eb89de03ac2a4448d96a21e7c2e5448184ea141a230c52f06ed10360188337028d0dde2c182cc8597043c29e41bd890211fa0d4c2150282081a0b1c6af10fd026624e847e80ff026403f40958dfa19440d48bdd0da5020604a8080811708ac343404b818a022c1a1833f0c760ddc16584a9037a2d441098219133e012c54980c50456080c34b814b14e60bea025c6951526012c0b181b50ce1058e54980c50d2a267c5ac816309461034116868c881b14e42e08579015a24ba0b1c69502c619bc56d899f0d062a4c3234163952614e4377404b95261a541098219133e11843388a930d2a267c5ac86bd00962a4c34a866f0a721bba025c58d1526267c2468163102a012c1ed416396b22a4c4cf848d102a06241ed865f081a058c17d8a7114ce1ad429c8555051916365aa858d0d862bec58286468d1b080c20b832a8d072c1437646738dfa055a338c67110262c2434580a592521a0c49980a502ad191e323804b07b614e440a88a08c8f2a4c4cf8647102a14e4450464796b22a4c0c483db0cbe10340b182fb0cf61bfc29c86f28aab1bfc379448d8a72228222fcb0d0857160c494436982ba050a168c2a5053e1b6a165c0c5011618ec1a184a90a9a082434a82cb045a2a4c16842cb9526267c1b48b0d06460b2a20ecf4f1ec1099e32f848d04cd0f9e5a8875b0ad206421eccb510f321d5c2a54361891e136a0c8cb510a8e2fd42a44177848610ac1b0416b82ee05ac0c8437796ae26ec1bb821b042a08a45a88ae314da1074054811909ee03ec0ab808f0d290dde062808b0952153410286ad0c762a4c104834305a208b40de42d1933e14e42e0857905a10da629c80d88453195c5a841c185421494312418d9b3606346ce41bd818a022c31d8343037a267c5868323018a08a454986950e3207042a642cb8b821a0c298815684f7197c1e24229952619fc100c8b50c5d022e1aa8b5501162b945a841c18dce2d42071c57f0285022e34a808b0ce62d4437386dc81172d4416580c5045212a4104822f040a15541ac835506d21acc34a85cf16aa0d741a7820115162a0c5488b590d7a197c22f83e307ca19bc08e81c104ea09ec37d83e70dba2d54323860302b214cc09e86f909fa) (ReplayFast.packedGroup 6 0x261c4b68340841f088c107424b8fe6092a2edc56b0bb518764d084f08bbf177c0ab452b8ff60df21d8c3ad076214b45f6861c830f14ac0c7818702851f4e58b81ba886f189428e843684232b945a84035908a1f4a00fc01f0069082e10882230415224641d86ab11210f2629c83c8914f23fc5ac472d914e2f8445545c58a6a1712113c211044d113e409899d0b062c5c4204319889e0c62197c8dd065d05ae396816a804336c401044479b62111a005cdb1001636f46e942e991be0ba218cc8df0631243646e8ec0921736c46dd49099b6236e2483c8dd1d850c963548a6b166626ec41883248bb725fc2ed4905933a14bc33f490384861b5a1e8c99d0a6a2282124c8130a7d01361e88249054100d6026803492030cfc1a3cb8d068d0cf61b880cd06790c5e5ac8663141a0c5a320c7590c810406080850091ff2c5c33c48fd8086220247dc65909dd23e64ce84a891ef1e9c1b148f58c9e2072050c53901421702271c9c509c523c629c8a930de523b628f81568fb31f6474d48df9f562c6c7d648dd9d76237475d88d91d7923765aa83071d7912b66f284ac919f0dd432f45ed8bda2f6c2f840ed81f603b2465c0c506b20cfa464c05f0a6e22e23b2c7651ea50c4e11d8312867329cc19c48c38d52138a423cb5704d612241e245158b5a211c28a43bb84d60eea460c22d019a18021a2c34517820d0a45fc12306b522f61b880b9068122ee4968c1f125522e61ce86d6914b0c4419e48a392e2261c1a3418b8e5a062a44fc539133a22b244ecb5512fe15ac1e6477191c21dc241fc35501720d0a314c839107e050a0c5c6290315226e5aa896906251a4e41e86929133088448e892300f9225e5868acc85a716441694317862e305428d489386d60d3c1a045bb8f8a16ea448c5370b5a171223cc47d08f20812412c66d1409133e2678824804b0c7c012832683b32d542b5889081fb047407e419b83b2066a0e4c1d90391155e0ec8556800f0764003489196aa2b941be47d38b461f4a447c5a312e22582446c8570a85222e1b28b5491130e44442c4230831034e4af80d3067d220e11582029103032c02b803490ff265c2e0487d890e136a263c4c70e5521d62a0811901f6055a439cae511aa2b32438c5a10f221e22377c06700c614e4377486f937e1fb238fcdf9095a12ec38f4091815623e447a80908fcf14c43f3472b8e562e14045486b900a24e405948698a721efc06c40f9811e03e4368486791fa23e427048618f8a19b43aa46d38da62f7436846598cb22d422f2c06d00e6179242fc5530c11217629887010de514ce59b85c6805300a41e241cb8a66072a34fc66f0d3d1a2e5328a8314c118be345862e90b71acc5ab485991d62b2231cc6390a3a179a42acaf30df1076670b87a71c2902ee0ec80bb10a6364205dc0bb1b51214e6cd8d9d1756361a428ca8916b11a7e253869e909f1314425c3030cf916d626680c5067515065ab8541181a13da2d8c5b10b6a050a2b0c56109b121064948c1d125520ae4ae8835067d20a652f8c0514a9209e062821506c70d8c103482581d6055a377c17f0ddd208e29c81ca90431f2c115874e8b372ccc3dd85a10b35207e473824c8ff32a4c15d42eb92860baa33ccb590cda2a2c29e455180c215420e5c7c5039517a62f487f886ef26741bb455185b2154226eca6d0cf1119e26e84671bd637b46f18bb11ba920765ab8ae306f1206e5a88ae3015117a62f580a70bd117de2d885b50325116e682872d02d5071e2fb8b508337071c0cd4181830236a20ecc0bb1b5507360e6845b03b23a6240cc1cd1d29201e0e68e928ffb033c3fe47a78f4e2d42401c3b7100d1d9e00a88028a13019c4e785088c8f2a2c4e286468ea316843a846a3842a1a8a207c40f16b116662cc8b50893f2b9424f45d591a2158c2ea458d85560c042c646fb91aa1d9a0ddc1bb16b1002654880088d271a4c37d43b180d60ec210dc215043608a4365465b8cb62d42342c38b0b19190e5d786848b1720e432144918992124222bc8e708ad0aa62b1858a829f0aa40a74195801a06523a2c83f0e8900de033803686130e7c18444e58a321392282c50516a915ce2ae857309b11a0e4cd8682862b066418a48178f961eec106427f8ac2160413f4811909a212c0a1443194e60442216c431085a2d8a0f1ceff03c5094e4e8825283c314e437741df83be078419f48098292016e02d8034900f050c0bf86670fd9200e2c884809003235457286a68fff2354586892e8fc323543f047fd81a204f23fcc11102ad1fb632784fa8e8b14cc3a247e9813a055a3f3c7010de91f965938af109e509ee5ab84db04f51ade40486b702ad1f8e3e586008fc3064c3b347df877e0f1432c8a750d951f6e0d280988ecf2b943bf4397806e050a1cac395072e04f207acb5701ea1c6435083b68a1f03d45ab41878a1e061a2ebc371069100de031805f006d148e3fd85d683cb079429144b18fb612c45aa43299dda1d9c77e83288bdf17b45ec85ee8ce71c0433947dd889a2d6207cc0f902ad1f6e77383371dd11f667558bc31d590a5641e82948faf265c3eac53911491f4e4cb87d192da25823e7c74f17f61d321dac3b516a11f0e5ac83ef022e0f8a0ddca8903751e362d4855f0f191ef609d813f027903d632b8a6d06f103c632f80f101ea0e6a3d5c5210f56)) (q (ReplayFast.packedGroup 6 0x1a0a38dc2d914e625da2a3cbe50a8d196e38d86cc878b09a41e245eb84da0c7a0e2cee90962071228bc3ad02ae15e430d44ed899a1bb2170c2e116b1044612f831e82172d44571865a81e7050c31483fb0a2e04441d685ea81e31b6c27640ef81e203cc077839a82130424085887a92ef192c394497596ae0e1c4b9c65f051524b61c384cd055e24b2481ca931205259e5aa8355010a0c7a127c8e90e8a0ae40c98667049e2d42322c65d0c8908b611686db04050e76544839c90a327144b3481190222962360c9d3071e0e2442886c092db2d5c32b8ae3023125ae32b8ae309ed095e13a82568e7b2ccc39e444188822d424b3cb3115122114414454f8a9e17c42f58185130e0c7a4b1ca6b078d00866c38d7509ce00824afcee91dce1e643d0895c85c3272454582e092bb25144a68b6492ab1fc43bd4951818a1f4a4a7c9710c45252e54c889e84e72d6413981468ff3064c53987f8918f264405948c5902a164a126c9950499207632b881c894f2b8c2538ad488db1eec3a5431388da0c4a426c0a901da055a408cc2b14ad19365ab884d10220edc3264197918e23140cb49478e92016a38fcdc91bca1c7a437cb510f3e21ba4a1c83510760cea492c99f132a0d0a2ebc3550bad1e564e98389124910ce4ca8794852725c4471829286c310cc1b04939961615dc3aa454796a22b8c2a34931845a1b6c300416788ea059a496c4250df91a063788680918f1a64463819684e70e6c13983e48bf325fc29085e689831484366402980520ef224dc36f0936130219fc10d0c810a461ac82370bad092603e829081f703ec12485f88187030c19f44418ac6110248ccae506ad148e4bf85228da309cc0a340f796a2194436880f70a95243e07c84f685e325fc29082f092172d5c1bcca6d13760de21fac3f507e62d8a172c83d05c910765ac8f4b05ee10720b3c16716c9142e1ab82210a150ebe1d783e4855307f4154489d86de0d02367c08d01261b3a288c5110285226e18a891509cd193632683788e9f1484539862910ed0d1e3a782c1058a0d1a3a7c2c1058a0cfa398c80711350f5e2c1874e86372b1c5628a5485ab307444e40a3818a0c6a04ecb59138a2d64585866d05aa1cc41eb80a30139053e4e9814e92130d3c1b68342920f0d3c32f414f8712053a21bc831086d1e562c1892e8e1b07dc3ca461784421c3423644f193262c543e384f089030aac24041e794be0bec3558192813b146c04e85f902ad07664bf81d883a7079c0e9453190762ce452c409b8c2e14c404d48fd925e304449640eb81d62d42171c99d05c5236e57988d38ad2243a1d8c06b0761175e05c85d69193050441347b790323a8a075c56b0f2203aa384c6610eb21c2237ac2430cfe14c436b424997de1d4a04dc09b0de907b65ac8b09049107760ee81ec8e131d4c5f785fa83371edc0cd47078e0e1c245b2473398221cca125c9bd04950a1e0b5828691373a8c3efceb30fbd1fa6181879586a22402359c30d061e1ff448c43778a721f141bb45c5962a18721e7c3cf078116ae4b4889b0a172fa428545a7927a24c22b0c5a70ac1166e58686b289030c3424041878b5601740c342d38356004c16945578f2a166a174c8330b3e17120e6c5570399001e00381cc83e3001c0f841e785d2079a0eec2e903b91f7e4838ece8303060448540bb8176242a246cda7121107ee0fd848c8ecf0f143ef46e790221b9a207c40f16a9092e469824a8bcb017446445db80ea1792069c4d301a514ce2dc85328aa301742a8450980221d9a032c0650a1104de1c38137084a1a1a259c8db0fd10876259821c816b26e405a42db8abe0b6a2c6c5db16a914a61c5858c8a2714a428947d386060d5431d4135854a04d2335cb590cd61f4a09ac13511f924ce3dc8788876301b41d8448b834a08b4245492596ae29ac3fd8378873b204c1ce492186aa07dc31d491f932a13523b7cb170c8208843b747cd8f9a18723d2c22d034a1802149cb311076265414946ef89921bba3b0c6410e991bbe0d288c08b972c5c2c187c50cda1d2a2ccc1fb01d616622e4c13d0db61d82224cb2314de1e94224445b88b6062c3898cf0890b1f1437743c596ae0f145cb83be843b10cc242835d043a136a026cb51009a172c2a445978b2e17240ab49198f7a08120ebc0c503ad14ae74f852a8ddf199c37740f381e603c248bc19302fe137a0e4ce0d039124566d28908921b04ec07e47e98ac615f2295ceb1121900861438020886f25fc21b43f782fe0fda207cae10a55066e704819a8803103c3f443ff87fe10040a34437848610da0a7c3f916ad02d633587ec80af015c05a814e92231fec535891087970f2c02649138ca2152a26ac9691076258225ecaf115da2d92048c35914d62bcc26a84bd0ac618a404842a9828615fc15449118caa27aa365c6cb00f213ba279c7a109e519e65ac8b170d6e19e2487c93d0a090f465728aca873b0e741e8444196a22bcc220448d96a21e7c24685998b32055a2e3cb330b8d18664ce85830c31191e314864691ff23ec0a1477790621dda47dc15907f913ee33384fa85af148453982d690bf267442f43c1878a0f041da88fa8d13033434443cd8ff60f32399c93d0e65237e3e5878691bb2d44579886f8cae13ba1a6c36d069a0d023e9c7d316b11fce352866710dd15862c085608447) (q (ReplayFast.packedGroup 6 0x73602b8d0502d600840cc80bb080236fc6e684bb039a07242998e0081d32a4c3eb402180ae34140b5832b01d200843488a93107903a642780e88303085427340e99c02066405d8d75113623ec6e78007039236fc38f402193a6015c682816b138a26ec5ac8b5701720cac7008199017609e442782a30502008406184ad11f61f7205cc5f70b8d015e19584cd030230bc0c0827d01d20cac4dd8b57139e274405c85b11b7e015a05cc18104fa03a419582a31526292453988cb11d60d641d5899f09ca1f5443285c7017212a42ae88050ce90a060a5868684fb060441d85a30d26148461789d1139e09f43734181888e0a04307868d0e5622040c080b7029608cc38982070f4e126a0c0c0c30d1a1cac0c08e010502183c05b81751aea08540a088f506c6001c0e484af097522060c08e0111f6373c00381c91b7e1c7a395c53305011a36140860f088e2b8c471868c85030cac266872b11960d641d58371088e0a046df8056850323ac53c8ae30cae0a045aa8471112d1f760e480068e570c94223cb571b7e09e42238b3115261de2223c0e906562a4c02b86911079015e15184471c0206046e68467000e072425d871f109e35d40ba889b01861cac0a580570346222417187dc8c1f1a54539860e907b2ccc3bb460f966220ec52b455195260fe213ec27d0abe1364307888e87570a8c1d542a590921542020c04102920a9444044ad9b9e372c25645518a6a154225dcdd5097620f247dc00b1b9e119a47ac00b095e119a31bc1930c6d12be6df8dcc8803375400584af08ce12ec6e08dcc838719a40e143ff87360ffc488425184a219a437b8083080122761ac82a30681029644580a48eeb13244a841018cde0402250c87b10f209b43ba41db8942076a1e6caf3079912fe15784bf113923762c18995125122ae28f86cc911722ac45045078ad21d6c49e850c875f0ebc283485d96a215a446e46378286192c31b4635898a0e6423f409d96b22a2c04e445b8a3e18d2088c88b022111563e2866708a90fbe2c1892a830302ec0c081750332361c22d8d7483132d6408b83ef031103f636d80fd02791f9e42e8bfb0fcd13463d3878f0411074e0ee84d103a523be3338254917b25fc21843d7939e064c4e888fa83532c341eb40e986b20a6445e40b9817213341d580e90351139e0a083628187361c27380c28c5b18b4286402394d61fc4011453b930e18ea173c53b05ce0a12453c8ef0ab91f6647a8b5682c305840e2456792ba3b9a2adc55b0ace1f6475145718dca15c2284c50904ee2d644d988a69297204c4a548239532208a37ac8310de9216e418867e8fa32d5c3fb8a0b003513d646887d08187364448a401d8e6e0d64061401b89ea2d5a00cc01b003a00645ab848910b5241e1c487da91872ccc4e288c286bb0d7448349a582d20a82218c521086117a641d8a730bd1268e4c8880b1251258e3e285830e9520f66f18df8898329cc26048259076258a295ce9b095614aa2f4c9710a420b5c2ff85e883c32a4c0f0478b95162092332c78b0cc90b2e41e82ca9337291c52582b09157021c45549838b06265408644f982ae19042bd8754862f0c5c5ac429582860a544c144f589ea2fe427c495d92ba3ba218bca8b062d22a656d8afb0d851ec653c86570e511a1e21186868e030ed424482968ccb1ec40db40db8cca092206bc0d701b6102a31bc63709f5015e0b5818b1a0a015c678412b914204ac45445f99062148a2e9c5d30f3e15ac5f885f88937148430141ff8a5a1c040ff4451845e114424d48ed91da19d24ccc8d50eda2d5246fc99d10261b8449482430afe1c8c4a5446d88da237c3a548d78182010446b424d8b062c5c12649978a7226743e285830c29136e10c84da932704fc413496b937625aa4c7c805108119d634a86730ce9243e5ab865714da251c16c890e9317265c417888e918f1f2c3dc820687db088440288d1118d09a65ab826907da0f024c1c7970fd1007e15b801e92d72b8c14b43c586e60f124aaca81151e1a62465c2a31195207653c881c86970adc0fb434586da0d2c1a245e1916a17824a3cb570cae29b408c491f951606d2488cb59151207b240ec81d16ad210e5848ac88e6715ec49e8b0d11aa1ccc3ff424b9086092a42dcb5707120f165ab814707360f122ebc3b50912216a2b8c3030bad0ee615c83b88abb15742b884d889cb13943fc48db8f4e1e4410241818302366c05d81751aea2ea46ce44a5961a1292189c31316a902460488b548ff320c43fc429185320a42285c50b16a91916031864491af00444a346b3978e1aca469c8d1123d166e471859a8e372bcc488418780c2061a1cec0670e35017602e839c90e325ac5ab47e9936e255207dc0df01f5053e1cc814e8b8b234c5aa41d983b22d522b0c8db16a90ac63dd8870852f2b446108aca84af0a5c12b403f856200fa224cadf089112063e485c4873f0e7c24042d391ae1582007c00f05a507160e28ee688e3131415187e887770ed4572847116aa2f2c1dd45ab8b562d52155c2ab05621b6c15586e50f7a03f24c0ca730d2a0bea1c9cb57136a2b8c1c9411182222d52215cb17085505860b084ea92fb09dc170497995261dda05ec941131a02f24bbc08f10991d46599875087ab0b342bc83d491932d641f28b9f07c1213e26688c88f83135c42746838f82) (ReplayFast.packedGroup 6 0x74411b884511a2160c4ce856b083e205424683c3016601b45808b15155e24dc3cc87a103221eb44aa842880db1824036884511a2160c4ce848d078602cc0ab8b01162a2abc49b852f11160644095875712aa08ec33d87e481cb0d64072425f850e020a072c737069103562ab8149016e08cc220848f047208dc104873708de039406a84fc8107097c5ab8557046602dc0418787091e083417a842c84bf155c05b8233010608342208041043f2d540fa80d50add07e6226821f1109020e2ab865b01062d5c17a8a6d046611040a4814d016e07e45aa858303ea07443cf811083f30824571821b0bc61be2088ca6d0cae2d5438c81110bc607e2088cb5504be04441908b0d030a12da041c5570cb608cc2208b55029207d45ac899d01060e243a488e308be205420f43ed87da256440a88dc896f023c2a284b7007a190440288ba8cb72d542ab865b0e0e2d5a220c14503561e1a07bc24b0cae2bcc22080f68c131d64489448f8356190c0208236852b17f40e3899d0c1103de16c8a6d01ed02d602b82d914f2086c05a85190529116e3d3826f015219fa216ca6d0cae09f43c687ab0d42123a19acb5714da195c3d3821b011e2b8c28c83350fee1904204433596ae29b432b850f09c226fc1db8b0d0f2e1604086884c805309ac244803d066a000c01442bf929a00f44a282bf08b500a621680288e0f155c53680b709920c0c32186870a9a053410d85e315c61be2373cae313761dfa32dc0b716aa13244258303107a190c0a286868c7f0a745aa81f50e69139631f84e48b13196c43d4585902610aa2b7cb5506ca1b9a198c3e1022a0cc219bcb5501120cdc17e4331828e0cc43c0419596aa0c0c1aa87c1032a02142c2872b05f9038e4ce80e3061507762c481dc89cb13940ab443d9016117a0f7c1e503c6161c3b281dd83de3d940ee843d06311366275870f0e0d119e7708ef287a73b7c2b7400b8016119a0f7cf9903dd07ae7cc81ea86333e6418c4267830a136207dc0fb16ad014e0298266879b0f345aa401b87a6006a3b3c5a30fad048649b81208b1b2f6c2c640bf802602fa010c07500411cf639e8b5489cf1a544bc440f881e2d5225cc30f09cd0eee57183ba86cf12e41b343ed86021d9a028c2b300a100c60188b568387070c5ac406d80da0fb214ec00d0539061e42481869057134c415407f860a01fa2feca730bf9214e549889e8c6720c40ab82430c6501ee03d86d6908f239c423472f96aa022447e83370e5d211e40589288e23069c12d42c7886a0b1a387c4eb0e1e1c42295ce890a5520f65aa8303053e020c00e48378bc219fa142c99d050903de04780a901ee055a2b0c0f910cd0f3649e85690ac20f3446c853a81f7195407d84e089b7202c456448f8f2e162c0a1401b803613da02dc30f046e1b9402d43678842123c1b384da84d309a40a347df8c8224e23c9c79316c91cc67448e9b09561cc2295ce8f0a551ede74d87b70fbd1f7626487dc905b1aa449947df89561f7a40ec8d5161a1a0238dc0fb0e3520661848598901b125423f46cd8f2e1b32403c797130515062a08119109911a621684688fbb0e243ee47e9961221ca366c573028514fe599896a837729dc36640df96b2204c544853f01be06ea06bc0d70152055a1efc2af07bd1f7618184890fb5005600b80150e6e1c32346c97b116221e22f5cb5511aa1a3200dc01b076a17aa3ebc971107607323b7ca6b076e295a3b3c29f0b291c4638884ea8b372b8c2cd473d84d6122401247358b32020e5aa8365010a1b9a03dc08300f61b32395c03d12551c4638885668e0f1944369470596aa09ac24483268dcf2d541358489063d115e41684568b8f238c2e346d591aa2b520e7c51f039d0d5e46883568d2312642498b62858f09ac163468d92322d52343c4c90a0d196e13687668c8b135c09b4617933a117a307c80d11ce10ae4ce842a8b8f25c401d42038f961eec10143dd96b20f745e683e089e729e45938aef12de13ca2d8c0b70e09115e3f88456881f25fc20745a791ce1cd205fc0bf0b7d166614e813c8b1b2d445aa856b15ca14742cc455d8f4e1e3c102455b8f961efc101405182a60142293c5830785141e0668233040502964c880a489cf2d54135848912cd139628f865a8073133401c449b931225944b0444b96b2112c464448d8af2169a090c93b0e0e185a089c113024221ea1e1c99d10810efe3cf849a850f2d442b58af310dd00c61e18bb7077d00a64238029006105ae0b58915091a214c14342d585aa2d52257c519076d0b563fd8af305aa1632256c8190ab50c56403855a817702ec6e641998176373a005c0bb0015062e0c5819882d705ac18a406380be019c0318a8b07ed02461aa8090804301bc010425184a22d62254c7590edd03f63de80fc87df267c1f743bb87762d5a0e1c9cd03850f361e68b54888f23844d144018b66229a1f6c07507d90eae4718998873b20745ab429d853a235a173c0670c89061e02f8186850315ec28340cb953a0b9a00fc0cb003d017602f805c84fb018c1ce41cd932a1e5c4b04057906e23843f4403b905e149a010c6730ca21b52003c1cd00ae34140b581990176008420080070d221e3c01d80c50f8a1334465889d161a160c475899f0b421e8a01dc0b90e7a29cc59988ef007616c2003ce01000e072425d8dbf1b99))))) (q (q (q (ReplayFast.packedGroup 6 0x29cc09c80ab0f4e1e643d08207102e00cc0258b01162a070402d403f89922d64007802b018e20c40d2863d035a06ac3ba8b55018a11745358af30ff60f3401f8311114a05f429d82df0bea21dc0bd860d0a4a221c32a826f0706149c3ca8817073e2c6c07d83b307c900fe2ab84c9001e031c41881ad03561dd45aa80c500be085401f8817046e035202fcaf3034a132409c86570f2a017a063c63d03560314264829d047100ae007863d035a06ac3ba8b55018a13245ac81490e9208e411b839f106214ec1368163110e2c342934029902e03ea007c99d001e01742c180370615003e00788e3001e00a44c5402592ae10ba007c00f0aae00942c184c90266075c014899d0056031c0d681ab018a2d543e080e48057003c5398557004a12442c184c90266075c05187cb00522d64418899d025608c409c886b0d0219045808b150056195c5fa8b57071202aa095c4c910622d54181847b00950396586816480570f642a582a10d8e1892012c0291062009401588e511c20b644ad89530aea09f40e6402b804a00a44c5402580562d5c012800f01ca031e09c879f025500ae012800f1062148a012c5830aae0314264800f14e600a45ac8831133a2d541818355005615343d380250aae0314264854d15c61be453988310dce027c0c885070406031a012cb57071212243ee8b0d032a000c29785e1116a090428f8a9d04da00941cd82470b1219bc34b846c832b2d541818557099226742c18847018a1534418819516aa12243d38a731062052c0a681650cee1a8c11f810d006906563c3820300662084362860b11d20594320825b100a14d41b481948323052c0a6821b0a321dba0b2c831108e2b1c4748716827320c43854029966200a2046c0330f461b3c34d86e2805302345ab802911aa0392095ca73106215ac17888bd11e6133a072cb59001e0e243cf80ab933a21ac539858316b220c430486330ad2154c246875b050224f41f3862b0c5a151458d8b01162a205457884bd05420b74540862507e21ae40b240a984fa0ff2049c831133a154c14a408d8052003c2fc405f95e60f9c0d5858304960314418899d10d603dc32081570f4e064440b856300961c6c11b8159016d00a62ab80c509962d644188b55060600a402f8029106202345aa8557018a132c01483031062024c10a881708f62b140254093958a162c04982db05b1024e32b8a6b0e5102365628b5516ae132c2ab80c506062c345ac83890b062674025872f021a24a44978817102a1e9c23b8ab505ba09bc1cd80030069017e101805f16ae0e24562804a80bf132c2ab80c50a9a1e9c101850704522b8c06384ee806b055c05584ce80572d5406281ad03561f041954029801e155c0998a73018a132c5aa8149174a05340a58355060620c44ce858300521534268802b16ae1b042448b0d16522b1455a845f164630bc17d892f04de012c44a8427057e1ed419382eb04da090412d402b94e6195c571808f158a20c4204826f0152116c3ae87570c8218345478a8105fe250409c402996aa0d5418180c50996212c5ac81ad03a21644015802914e6195c394402996ae1224190831f030a2b141818b0d0b0629cc06284cb10622674025892f0f922ad459187ad057d003e007844f001e017c46880290069017e2c1800f00be26742ab84c9018a023404984c9018a003c0148145029208e439b815b054a1f82049c2bd0406118440e40299662132c2c1800f00be26742ab80c5011a024c2ab84cb001e00a45ac8b570712160c4ce814b029a05140a48237106223543ff8b29164630bc025893b126e109c3da8b6481270af410184611039023623e864280530a1c007c00f0052238c2c24029899200a2041c093011a1b22019c33f104100a65aa83030aae03145ac800f06ca267401485d102562d5c244826b09721cf43828389047606ac04180e50146085421a8033046a09ea041c12b16ae2d64014838916aa0c0c2b781850aae2c341b287050e7a031415e85d10b06003c539821f041a205c11a86f10106238c219423b96ae0e2424480c5057a1744181858308fe080c47186c50932020c11f421f835601b42c1844705b22d5c3d3821f096e0564222412b8b36003a088c0a9121d00a65aa830316b2003c42281450052155c0a48133029a03140078a6d02562d54181858303a21e7c088412b8a9a2b8c10d85e30df100a65ab84b907122c3439b874914e616541f688150dd62b1c46e400f8256155c26480c516aa0c0c321854d04261e9c237884b06ca017c4ce8583001e155c26480c516aa0c0c321854d042a1e9c425814d028a20f45ab8ae30e32178c37c400f857a1e1c1018235001e155c26480c516aa0c0c321854d15c6031c37c400f96ae20f439e87050ade0e24586800f006606143628659005224bc55c84ee82572d6402e8585006e0ae206ac5910095031e2e685d90c31017e02f844f00be017432d8585006e1e5a02fc4c900bd02de0a180c70ea5022620680890639020e196802880db23942be405f8aae0bd405b8233010601b410687a70f0e123c02085d503a2000416c8b0d00bd01b612f8b570aae052417a80b70466110404180d516b20e24036814d09a22c3402fc609096621144688583088e10cc42f893b126e02cc02f864b0c260f642a58a710cf6255459687c90c3902ce371851080db) (ReplayFast.packedGroup 6 0x232c19540079d92155c7008d7502ea05ac0cc84bb03920014003805b018a36fc6e4819b095a0cbc4ce883116b20bdc7a58ed70d4e185c57188151e72005c2ab805b0f0e2d6401383bb08460caa00bc13d0e6e07e42cc804f1eda1edc1e981e503ba1d940f1868f096207140b0839b022a178454e83e08023004400b829f0b7d020e5868ac910b223a447381b90e2d01062c18b0d10421f2c35380330e4a1c84041403194e6001458685570466010409e815d006213342698ac90126104a018c15d14e60d540628787040e009c10c8213012e0ed457183bb00620b041a688cf0681025e353830705720d1c484883f0d4214641ba821b12e5024e35082b8810f05ac6e4407d84da09ac5ab865715c60de203bc8e316622714421406d8dc6234a02fc95f0ace136438a88aa80b7052c195403d84ca0f5a01ac6570e5100ae37186cc804b0304159880880372a2c19c400f8f4e08544bb4005804a113c0028491004a172a002c0050aae0694263800f16aa1dd44288024800b13240628557004a021c0078b550eea20ec5398093006e016c0128087001e2d543ba883b14e6024c02f80250b062c5c06e8557035a06ac539800f16aa1dd441d8037010e26544d980570dd61b8c00d8b55010e003c3ba8025006e00140ac8766800b2d542448087001e1dd44ca883b004a00dc02b830314e626cc3758583162e03740d681ab072a00d4131832100da137405a82d901660ab440b8597007a09dc36e800480371f4403b89b314e61f443ba8995107600dc02b86e3060613cc32b85830f4e02d4472857304ce0d5424d8157003615c40418a07141200aa03bc5b1102e01f42cb405b96ae01dc3c382030466238c02d407796aa1224539800f0eea20ec0128037162e160c04380dd012e056414e8797049a0d544c184330dc60e5c3668303039a099c0ab896f0a3e01da04bc1ad03562d542448a730eea20ec01b8b170b060e540e881f50002098c190806d05b202cc408803d055a09dc45d409382960534408406d8abe01b2043c00f16aa2cc43ba40778b06265425082fd119a025c0438127129a00ac30f405f94da00dc2c189950aae15343c382030466016c47288e10f2e0b6403b821a80b7160c4ca824d0dc62c5c06d874a806b195c012805714e62c5c2ab81d10a9a02d40ad88e50e92017c3c3402589920092015c7b50f922d92014c6990f9d00962ab802900b61e1c11987cb004a00ac2598583132a03140eb854d006a2c342ab8029018a153410c805b0f0e089411a82330456160c015802511a226540078b5908ba11b442084330cde205449f83dd07d60fa41ae80ef0cbe0dac1c2883b14e625a4049403596ae2bcc32b8a6d006a26f4231405b804a00ac014814d02662e940558b0d00b502ae5ab8a6d16ae195c4688557018a1534268885510ba2c3421989830ac1016e0a28149046e155c01480c50a9a084c10c8ba502661344012858300562654420881511a2260c2198553029a003c5ac845d107629cc272805b0bfa071c110405b96b20e241ac829906920dbc1b5865f07ca124c34882ed08d100fe3678640806b0b645ab8a6d0cae1e9c10d8077076e0442012c02b11c6155c0628029006a141c3c382bd005620ec53980250aae00a4062854d042a2d64007803514e61e1c10185070b061e9c0158995007e0e8408d8501161a19640418032807f2d541848557018a153410a8a730f4e206431f815b16ae2b8c01f886d0fe20b6410d4025961a009201ac5830aae00a4062854d042a2d541aa8303005626540078b5908ba052c0a68a73066a016c2448b0d000608fc4c18035107619da01ac7a704de00d2049c7cb0b0621042a980330de2194c217408d84ea0eba014cb0d0056238c014855714e6023417a802b107606942ab8025014502360158b0d14e606942c186930f8a06744b1860b0cce201c476405f84661f2c2c18995011900963e58583132a237401987a30de2182c329802480b72d545ac838909122c3446e8433102a0cdc1cd8330805306ac5ac800f035a16640148b57061a095a014c02b16b206ac0d6800f1032166414e805b034a2d5457988d10002160c4ca80c5046e0e7c148825704da00a410a881708a615ac1be85af12ae2264124402995e612cc4688583132a0b64536865707ce143c32684e1137e184407c80b30f4e00a40ab405b835a1d240008b59029206942c181ab0056003c31e8237073e09b402d8133029a195c536872880b72d5c12b868516aa20ec53988d1096625a435a85ab05ca21dc0b1850b1276050c3ac81c70ca20b9c32e87990f421aec05b874d09fe1f24557812d062500fe28784af01e900ae00785570eea2d5406284c916b211744ce802b0a9a084c01f82bd0f0e08d42c1805f062218ec5868527131e11b440a805b0cde0f741ae8b5680bf003c2ab877516aa1324062802b0a9a2d643d3899d10d6017c2ab84c9018a00fc2c1802b0f0e08d42a682130432003c3ba8b5516b2117414e829906b2224c11c83410742046c28082df0cb20f841ed865f07ea2c6c5ab88fd14da219c42a405f80b62d5c1c480aa80b708543d380f6807f00ac2ab84c9018a153410a800f028a052411b863b06b21dd45aa87a7029a2c341d580928057003c06284c907562d6401f8b570712155c264800f0056031c4188583035626743ba8b55018a)) (q (ReplayFast.packedGroup 6 0x1c9c53284b50ab202f605e86390c8103064dd8a6b08262d4457189bb0efe239c47482d8816f148433880230abe0b6205aced707a502ce5aa88d5081d02ae157846b06fe0f7a054c3a3074a10443fe828881470e8c1d287fd0109017e210805e813f008c0a14097861a0c3c3a4868681272674473843c8113267404480930aee167c29a86210c35024e5ac8b0b138a20c4544899d102607b406f85830cd6090c45685350a5e0ae40ab8123126902265ac89c50c1e19ac07140878a42189a042c2af099a0cea041c8e3161a10ca03ec5f302ad017e1a9887c801702ec005405d82421bca02dc0cd06e20cea027c2f903762d92024c6950f3a1bfc2604047931a24ba020c2c3058a0ef201fc6a914ca2a0c298403b95261a543f3403982ae145c2bc85a50fc60b32009c845132209fc0098192806b2a4c4dd8845166229b415d403180e601a458682b90af60c8c60882c8805f2d640e183b88023238c28a897116621fe42d4803a800f062c0614005800a001c2ab8011109e00f404140118aae0014115800709a6028a002c005002200bc0628b0b138a00c45648039075500c6008802f018a134c1d58584805f00bc0028031000a001c0088b59005e2c344968831007a00ca018c96b16ad00be2ab800709a61c4c1bb4011800a2004008802f10622a2400289c516aa00c403b8005161621645aa84ed105100c62698b310dda23ac2c2402f805e0014018896b16ad00c6002802f000e00444188b5900622c3401e803394e6295c564869b010d00c62668136805f00140178557000e134c05187cb0e262cc406280110cfa0cec475899f161a160c2308032805f20045aa402784ca1d140c94011807a009c002841514e6004441a8a570d421a6c016cb0d05722b22013c0070aae1c4c1bb40118aae001c269871301461f2c3628b0d0c16160c4108b23133a20d4007895508c202f4320400f933a20da003c005000e003c00889d30fd10046418801116aa003c00389d3000a2a24414841100ee2c2442c84ec8023003c59880c516aa134c01b8010804b0dbc26181da801f00140038b59001e20c44e9896b161a2d5c564838711d2239c38b400f800e2d640078b57070e0caa007ca6d0cae2cc42698025001e08cc01688eb11aa2af45aa860511d2160c473899d05b2009c091810f07dd00b60028ae30d4d003e0128ae30cae155c59880c509a62d6400389d3007e23ac46a8b550cfa00b40178b5506aa03141c683a7075200c4007402f928e143c08180350d2e00ba01aca6d006900fe0028ae30d4d00c65aa81490e9207dc4b3402594da2d6400389d310e20e1c195400f840e0c7c0c286f8800f001c5ab800515c6003c4dd8296801f003c0028800801f134c59880c516aa0d5401888eb0686267c0038b5715c6195c4858103157a155c269805b018a29b44dd811909ee23a416c8025001e160c0134031800a001c5ab8ae30d4d00be5368207001e1be404f82d8801f003c10340278f9600fc4104025801e16c200ec79f0981005e5868030802716b427a4009960a0022003c03d09ce00140038013001a20045aa8355018a0c14042882b02b6005c002849f0d4e239c0544017849e00142ab8b0d1662016c2698b2316522b340258adb0f96081c3d3832b14a2013a003c005000e2c2400b8ac911d2239c16c8a890eed005e002800700ee134c06287e916aa00dc008c8130c1e10ac071876d00b9001e0028801000a001c59888e315922c32003c4e70aae031402d800509a6001c5398b551d9220c4008815d003a0cac5868a43002e1f2c119860b133a1b140bb804111d21db448288b8802f3a242ab8e011aea05d45ac8dbf0176002c0f8805b018a0014269801d0976072418a832f14a2290c1b3815d10622c8c5948ef914e61e1c10380270f4e084c01283070eda0ae42768519080e086c1458f39002e017c682807c804b155c062800509a6081c3d38a5116462ca43538adb009d00462ab80c500b6134c5aa802511060cac26b84ed031a0c1c0084025800e20c4062805b000a134c5398b55161a0cac26b84ed14a2063418386c3076a2b8c0128233008100962ab80c509ae16fc2768301060e06342da836706aa2d640028787040e06bc3d38213036606c414181f3005e009444984bf0a4a197c22f88870b1100be0028b0d005e19bc4b1402f96b211340178049094a011c1f0881508bd021e47488e70c521c5a041ca73000a104c350869b05722b24586407d810e066a03dc10d11d9017e5ac82f71e963b5c39883d303ca161c2958ecd1db6119c0f187651eca07ac0e9831903d2107479e832900be1364466807a809f20c4539852109821a3417c401d8342220a008cb59023e06fc3c1881508bd001e00280071662238c5648b0c800f001c58680051592239c47482d9018a2d5418381b914e6104a003c557018a016c0038b5500fa0d54269888306c6004416881df0db60d04183804f133e001458681bf0d4e117c2c183b5102a23f40c4801d05b9001e0028b0d000e00c659888e3159100765aa808907fd005e48488cf107d001e5aa80c5000a20c404184d30022016c5ac8b55006226742c1883114e6001458680c509a62ca459180070f96208430586c50eba010418388e911ce1db400e88cb05b2057421381430a6a1c4430a400789a6016c5ac8b550062341477c8007060e) (q (ReplayFast.packedGroup 6 0x745a8801b139e09940c7405d8f121eea00dc01b003a2ccc2c74049966616743dd404792ea0db41a2834b008d006e00d801d16a20994599899b0b4e0302023c4cd019a0cea00ecb51003a011c2d1801c808f2cc42e3403d90ae0bca01cc5a3129e25c441d80c6803b00f400e8278805f2c342c187c5005a0a5c352866709f61c943aa401d803a00bc00e8831008e230407c8038808f00744188a93161a1f1438480ef001d00be418826511f2202c06a401d805e14843cf801b0892012413e869514e6025400e870304ca1d1431482b9008e25ec1468109159223b41d68b290aca15e417585590ee61432017c05f065609943a2807d00be0cac4968b590036034c03388c102822a2c02e8745010a156c4cf88310a7200bc4a58a51115e0f5203ec92d16b22c240a08a8b01a2033c1c88101028605fc334825480cf0abc04587470bb901763a2826516aa15ac4bf8ae511aa0a5c39c85db159a14145948067123a248c25185eb00fa0eb402e852d0b4a156c30a40d38f8a006c22482650e8a11540d48629028600b45948197152614e44ce84da8167099404980d48163024c06a40ab96622092051c9bb08ae0442039c0730155017e00d8b5715c61a9c47488e70e8a200a011cae30d4e239c401401b80362ccc051401b96a2028c55a8ac30206006c0118abf01621f745ac87451516198c02f853c8163006c5a880a3158a2d540ec87ef0e8a099425140af94a20b5a02fc265101e128a011c06f00d62d5c32a8a6b10ea03da00dc05f00462d4400d810301462afc56280b100462d4405185d316aa0c0c562801b055e29cc290879f157e294452780470212261c1d680d3015e17b2058c5210f3e09942e9899d16aa1f745ac88130dc2090c06d88330e4628e454480b1048902be2b2867480bf028c00d8b5100462d5c52887b08047006c08180a316a2008c2658ac5015e1f745ac805f05c5008e01181030146132c460801b149e00e202fc3030996017c1578b3108d502be0a08b5503b21fd44bf856b01f60eb42f7402396ae006c0818b510166008a023ca730f3e17fc063401b96a2028c5618047015e09f408182650ba618a45aa87dd16b2006a057c265021d011e05181030996230408c811316a2040c05184cb04ca2ca455f8ac5156a011c5d1813f02761acc3a2805d0fba02bc06787fd072a1b94000826312fa050a057cb5101462b1408184cb04ca011c099874502262ad4594805d0fba2d6454586ad158618043e58115028619a437b811b008e04cc08180a30996044c5a88ab5158a2ca402e87dd0e8a09945618abf09122d64300813b17461acc08a81430f962a2c334851b0d5a1bdc09882510af215942248943133e08fc17580af0f36152208dc6bf05f504664188038822b2d6454586ad10721dec17d88571295017609986ad08922d54072807d0ad625fc28e852d0b4a141414d86010f361f2c3d4805c808f044c5a881030146099455f8ac3158a2ad43a280470b4a0344067839500fa1f741818b59151604040a1815d05c21ff437288c4808f040c05184cb11822d445618abf02261d141328b2908922b1455a88db1106156c08a87dd16b22a2c34a804716b22a2c41c877b05f6215c4a54047828619a4128851b0dee04c4023411581ca03ec1d8410196b2000440787fd020214f203ec5c500f9044e5a880a316ae2b0c56281130aa1011e2b285790a921dac3b980af008e2d92089c26516ae162c0bf411182fe1542084c11302120d6a087cb57073a1fc4061410381461d145a88ac505b61154049814280fb2d540ec856b12fe1fd403e40fb96aa25fc2b585a517e2236c2c685e681eb03bc0ab40c78a421e7c21880c681bf0d4c10b83608147155c05180df05c62d6206fc0df16a203ec0518b5101f203d207dc3bf16ae1f742e98b5481f30994418874511f2202c25140f796ae151c2a040f58146037c3778831099200e64ce853912060804039803881df15ec3ad87ce81cb2d544bf85ea81c7120c249863481bf028c5a880df0f8a20c45498539090a1d1401887091205037e13884c90d120dda06dc81315121cb206ac27d11fd02ce5aa856b0165028e05185d316a102f609d86b2815719b43e287de81530b642f440a381aa02f41578b55060613145a887510146035405e802316a9028e5ab87dd16b20994149846b00be09f4323405f898a0504105805e80472d443a883bf098a050410588c114d626ec2288745055e0c0c132829308d602ac02f80e316b20c5c54587d101b60e941d180a901461ff44cf855b11b6037c07280230725039658485650af2207c0b983fa81b7050422882af0606131406d837f087e2d8c1a9821710f9038e1cc86fd01b60dfa02fc14108a20abc18184c506f60e3c20d849516c6085c02f40ab898a050410584510606022c06780d10702036c05540238a3a14b401183f681bf188c2ef40db8906203206acb51017a1f142e5845503522d641328b0d0e8a009c15c84a70efe2d5c3928721125a1a5412e40b7816e1ec2061c2d90f6103060c782b0817b2d540608b57017a1f745ac869509c502f65a887c5018602f2063c1570aca0a6a05ec44904ca009c3a28455035218a426f82b90eba1d5c3458a910efe156434c87210e4e02f2061c7c516a21a9435582b9180e2c342248265004e06a43e686290efe1d743ab83c70e42) (ReplayFast.packedGroup 6 0x1a9a035c7a70f1e081a034c53f0cae23dc40d405b952620c44ce831b00b5019641887dd08062d5a01ac32b00ca105c5ac8a93018a267403386f5109600d4598877916ae2b043ee80ee80cb105c033841702a2054c06285bf11c60192033c83104022a4c0628b550bd62b9446a835f0b8a267c42d4065800a21145498695000e03a429c855511522692027cb0d0b06013a030c0c50a661f4a024c0490a7617aa02fc8e3014901765ac83e30896045c368405b900a1aba02cc641035100a634a87c5151619b458b8037005207fc0e58797130613e202bca73039e01260248b5480ab1f0c13940538f4e1b2a023c8c7008d013e03a806f00d61f14011404d961a260a024c96906ad00a634a8a8b0051011e3248204805720bc47c87c50d2614e41e4880b005621fa021c0ef0f8a160c4ca81a913060b3c3ab875d032e19cc296851f0a0618c40d3804f17ea060a020c475099d00f65868743067d00ee5ab86570c0629e428f8540806702f423c402f962e247c35b878a80032d444ce82650002160c58b881f054a0e5a014c43917be06d2012c7cb0f7e1802000c00106ed008e32081570cc21d5200fc05900aa014a00ac06900e5004622c822f0049003600680be80172cb400a400983422432003c9a100110006005800700020044238832a802b2a44278400b800e13245a88b5515ca001c2b58001001600540d6847d08e611ec0d58737120221bc3cf84e90081005600f8b55000e00540668b5100162b9446a800106e20a6419e8223012e2d545a8856b007607ea00fcb5116aa1ccc033401596a22c3457288d50ad61e4459980eb05a61df42a487e10ec6061c358878904421cec47e400796a2001c2d08048800f2d4400382650161001e1bb802f0046134c0008b31000e005446081a105a2007c2e98b54803f2a4c1a8870d0a72010c41886d7116e0b1a00ac02f161a03bc033400796ae0b54003802f0046134c1bb8001019a2d5c00a88c116620b440d0870d067604fc02180e7019100565718a93161a20043f986a701de2d5447588e711d20ae41a8899d105605fc29b85c111422fec402892701361d82003c377019a008c59884d316b200041198133026a081c300879f044e085c0038435005224c4168801504c20e2c1a68b55042223542b586bd05aa0f0400f865e805300bc0304007805e008c2698377166230bc5948b2316ae001c16a401f86ea1a72003cae3019a1e7c000813515260054498810b161a1fcc00386a70572007c35588490a6e17944ce88a114b610144938a63005100be017880116a100be01184d300022d54598829900b60dda011cb51005d007e47588e3037100065a880010ea1006e41888b315021b5a009cb331059002e598801300ad00060118b5100ce006c0008b51034a2c3407740078aca1cfa000c00109a613345a8826510620f5c0198b0c8003000446a8b5115ca15ac22486c3160a2bec0268831010d00060008b5101650006011800700460b8c000400785c62d62000ccf10316006c03e8dbf0176068c0d08ec91c02008c02e8b5700021cc40e4871f000e191419540019e9601745ab82f71e723b2401184ab1d3638047448cf1031636fc00581f10ada0cbc5a880b5007a2d5402e8b5701be008c41882011526006c03e81a303420ddc0668b510282135c212838706c6089c0c6841906e61e9c00f885b008e238c000404796ae109411e8b55019a05bc023403d9eda00f477c81ef00be019a01eca93106226444488b310b8e16a40f38193122e202c01e877080bf008c418820100de13ac76b868e80032d5c4488b310b8e16a40c984a30e0200044058065077a1b6c065816d0191007e5ab83870342068c26b856500be007c36d81f704c60f3c2c9405d96a202145a8802300b9021613280a280fb008c5a88b0d01de019e549883101f2003a030cb0d01de2a4c41884490f3e018438487590f661f1c37487cf08ca1b5c45884750d4e03b448d816680c32a4c418800e80bf057c2b2826880bb20c42248265133a25ac22b8ae313762ca45288a4305d217840a1864f0fda017445783cb0a8e035a02ec6d70a71008e5a885d30045015e5728b31161a1b52010c5210f3e29cc34a80208073202c4468852805f1d14013802e80470cac5a8805704fa008c5aa805d16ae12241c7801b035606b415681a5175e160c02f8b5104fa1e7c3c685a3007202a405780610ecd017e1818b0d00ce29cc290801b035606b41568baf16a204f43fe8159010a0a24153899f0abe1d3c0a1810700bd019e2c18b510f3e14845aa80010a52098c1fd8b5904ee153c06e83ad00ce261c451832712920fba033ca7316a21e7c290829b0abe03ca02fc0ff1251017653c8b510f621e7c290801b035606b41568baf14a6291452880b7090226144bd82890b4a1ff400080c30abe17c40bc87af0d32181c1d640578046006c0d581ad055a06945d7805700ba2d642e540578046006c0d581ad055a2ebc5aa805700b60dda02bcb5716a2006c01181ad0f1a017c1cc838116b2056402b880280bf008c00d81ab035a0ab45ab8b510f1a2d5453589710fe6017c0ac8521013d017e0fa813d00021424401826d0875017621283870df9008e5a880b300462d5c2668293055e2d5402d892d0111008e5a882650e8a008a00ec9bb0155006e5a8801d16661e4400d876300ba)))) (q (q (ReplayFast.packedGroup 5 0x20c400287a5004a1a540c08a9306361c7429c899d0b8215e405688fc801b00342d08791002500360058215018a003435688c706c6003e35286ab106200c410082b90e12055c48188050dbe09640bf81930fd6150a006c00d10022d52006c37710620014549800b042a03143e2853903c223c44118093050a005c00786d716b220540c0882713260bbc03f800d02be22dc17d813b03ee06fc5ab88630b7a00443b4883f0736039c0708045033e01c200bc5390f8a2c34077800e802b1efc0504011966210041658916801f20c454980d9120500360628325001a1ab4413400d93762a4c192818107f1002e010800f000a1a540058a8b006e29cc0e7800d16aa2c5c0e5858303fa12a4430400d800a03140068005005100363b689c5162e19b434a87c5002a1adc01788bf09f1002e1958a73039e003c15780c50022031400783ab161a003434a87d3001600ac0b4804280232d542f5822106be267c2c187fe801b29cc0e7800f055e03144008b0d07562d541aa800d001e03141d58b0d0036005a006c341133e1f142c1810d00b200340d18bad018a0eac157889316b2004427683010e8201ac01683870836007c58d84970db20d8c05c8b330f09007e5ac8387055e106c1b380c5003e084c3a88362805b29cc5ab865715c626ec03488750815003606282af11262d6400884ed001a0c043a08035070e0d9c20d802d16c6125c00f4035818a15745ab8ae3137600ea00fcb590022197c1c3801f07c6017408e805103ed00b6109820e803f2d8c0ea8333003d00ae5398b59073212740d2800f055e004434a80c500560d5418187dd00c2038c1a4809916ae173c349836b090e195c4dd8b6310e225b40b883f311da0f8c200869e80572d545728056803729cc4ca8693032610042bf807a801f0b8c0078a9310622602007c00f16aa006c1518a73086e1ccc5aa401b80ce003e002869515261f9c007803516b203144ce801b00562c3402d80f480372a4c00d86f5161a03ba00dc1a50aba006a015ca930d2a019200dc3990d2a0c0c3ee87db16ae0ed44dd8a6d0cae251c438808f1099003e195880116aa001434a8a930fce2c34015802d14e60adc15a8411106a2c34002869515261f9c01a8b59018a1b6c2ae800f00fe03c411684d70b922ccc341801302ba196427386d3051e273c38186ff0a3201e402986370572151423a858111fa049401e400f800a1a5454987e7132e14e40038555133a23e43ea800f014e04a400d8805008100b6077899d10b500ae0028a93090a00ac4248a4f149200b2015c0050d2a14e43e285c315261554003880116aa03140c687d5005622c433e847511d6) (ReplayFast.packedGroup 4 0xeac598899509aa138c2db85b316b2064c24e89070712137c54e805501020aac04680fc8013031434a818107561f4c598883b003a138c0048b56800f013c4188006801f1fcc04840078016001c062800d07561a9c57185bb16ae2d644968a931301001e0038b55001a03141d5801116660f44129800e80230314005818115262602007cb5515ca003c110856b0a09003e4e786a90bee144c1544007801a002c10a80c506aa00440078b57018a00341d5800b166201dc5ac892d001200fc4548006802318ec18083050f7a1d441b140078d522cc400387bf0cca16e40db849b0f2500265ac800906aa03144c981f7124a223a007c00d0016031429f800f104e264c09d8920801f002c062853f03020072006c005001e1aa45498869000a003c354800d10621ee4549862f01c900364188005001e0034549800b042a2674008801509161bd458680ee802b1aa454985a1002900464ce800d001e2a4c005814100221bd458680ee80231aa4549801113760fe2008cb570fba230c5ac400f818a005c008800b042a1ab4463800e802f0014549800d018a002c10a80131062005c38e80110f8a17ec04e831b0c5e182c0ab880500be053c0254017801a03140058141002208544638a93008e2c344ce860b0de9004e23e803280230314006800b034a)) (q (ReplayFast.packedGroup 3 0x6944c981810412173c3e5822f00122d545728049000614b400b80110c760054584806311bd005e00680c516ae29ac4dd87fb003a1f64048863a801f2c340778017001e2d5c00c801b13a60e2434a87c50cf1006e062800700160854009800d07561f14418804a80332cc437d89cf13a201b2007c0c5001a0eac2cd800f0c75005e2dd80c5001a001c5aa87d30b362d5c5ac8389001600641d58b0d0bae0d54077821500261f144b18583009a020c0d4866f00460cdc3af80030736051c1e283e3020a04bc23b815503ad00561a7821d034a03145ac849d07120d740de844300aa0f94040827501f9004606281a50d2a) (q (ReplayFast.packedGroup 1 0x301c13280270c52245c01c83c6800b000c26984cd004e2a4c26f40038ea2013c0628007001608540098005001e031400683ab000e002c10a8013000a) (ReplayFast.packedGroup 0 0x16a2000400184d3099a001435586a50572))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000080a0000084a000a000000000000000084000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000080a0000084a000a000000000000000084000000810000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000080a0000084a000a000000000000000084000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 86, 91, 157, 159, 173, 175, 178, 183, 205, 207, 215, 235, 243] 0x808000080a0000084a000a000000000000000084000000810000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
