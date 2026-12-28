import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x146685508)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa15422815) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x102131) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x15687c)) (leaf 0x1722d454839)) (.fork (leaf 0xd219c32829) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1606b9296)) (leaf 0x1121b1)) (.fork (leaf 0x10915f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6985b)) (.fork (leaf 0x11718d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a632c61883)) (.fork (leaf 0x1021c437831) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be27c4781f) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x15269d28e)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b616c2581b) (leaf 0x5b036))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b235c69897)) (.fork (leaf 0x20220438861) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x17a2d45683d)) (.fork (leaf 0x1da1c43684d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14f8ee)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xea19431845) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a2644a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x124818))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 42 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 50 3 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 46 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c69128a)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x63e)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d61ec35863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e26c4581b) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1656c3584)) (leaf 0x16e2cc51833)) (.fork (leaf 0xe619431843) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122814))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f891) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x159eac556)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13623445883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1de1bc35867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be2844f88f) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1528f4)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 44 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(finish h)⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 48 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14968b288)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1b21842c855) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x18ff1862e)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1d21a432829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1626bd578)) (leaf 0x1762d459833)) (.fork (leaf 0xd619c32863) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1181c5)) (.fork (leaf 0x1e61dc39863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1566a5290)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18628c41803) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21bc35867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x173ee02a0)) (leaf 0x16e2cc53837)) (.fork (leaf 0x390360680ca18822024) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ea1d432835) (leaf 0x12589a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 43 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 47 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14ee9628c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17a2744d81d) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1696cb29a)) (leaf 0x1722d459835)) (.fork (leaf 0xe61ac31823) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x12e25449883) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a232462889)) (.fork (leaf 0xf21d439855) (leaf 0x123816))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14e29451883) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x15d6b3564)) (leaf 0x1e22c457831)) (.fork (leaf 0xc217c2d81f) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23646a899)) (.fork (leaf 0x13a2444688b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023045c8b1)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e26c4781f) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1548f8)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x112a23)) (.fork (leaf 0x1762bc568ab) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 45 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 49 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x148689288)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x15787e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xf21a432849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1616bb574)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1021842f851) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1546a128e)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x72064))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ae34c63897)) (.fork (leaf 0x14622c41803) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1da1b43284d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x150870)) (leaf 0x1722dc59897)) (.fork (leaf 0xea19422825) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1d432835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 43 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(inc h 46 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14d69328a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43a83d) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1686c929a)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xd619c31823) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x16228448889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x19231c62889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14a864)) (leaf 0x1822c457891)) (.fork (leaf 0xba1542681d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23646b859)) (.fork (leaf 0x19623c45883) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1538f6)) (leaf 0x1722dc5a899)) (.fork (leaf 0xee19c31847) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x101177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 44 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 52 5 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1458da)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1b21642a819) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e635c69853)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2b9)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1d61bc35863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x17627c4d893) (leaf 0x118629450))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1646c1580)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe61ac32863) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61ec39833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x149862)) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15226444809) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21bc2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4d897) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1a433847) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x109151) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(start h 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(prev h 51 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15069928c)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1b616c2984b) (leaf 0x85))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1b43582d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16bed029c)) (leaf 0x1ea2d459835)) (.fork (leaf 0xd219431845) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16626c49883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1d439835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15e6b5568)) (leaf 0x1822c456891)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2744888d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19631461883)) (.fork (leaf 0x10a16f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023c4768e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1558fa)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22644a889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43a839) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 45 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1448d8)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1887092ac)) (leaf 0x1722d44c839)) (.fork (leaf 0xe21a432849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x160eba572)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x10c15f) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be36c6585b)) (.fork (leaf 0x15e2444788b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x120810))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x15369f28e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x6704e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3646b897)) (.fork (leaf 0x20220430841) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1b43282d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17a2744681d) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xea1a432825) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21d432835) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 50 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(inc h 46 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14ce9228a)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1b61742d853) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3646a855)) (.fork (leaf 0x104a07) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x165ec4586)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe61ac33863) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15aeae292)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623c45883) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f81f) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17aeee2a4)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xde19c31827) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 44 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x149e8c288)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xf21642a819) (leaf 0x3f43f87e0fb1e43685d07a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2b5)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1d61b435863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x14c8e8)) (leaf 0x16a2cc51833)) (.fork (leaf 0xce19431843) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x121892))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4e891) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1576a7290)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15224444809) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1131ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1518f2)) (leaf 0x16e29c4b837)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1d639c71863)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21dc39837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(start h 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 47 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14f69752c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x20238460881))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xda1ac3282d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x14e86c)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x107163) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625c49883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1d439865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15629c51883) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x15deb4566)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10716f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x114a27)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x181efc2a8)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c234467891)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x148e8a288)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x18bf102ae)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d21e434865) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1111e9)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x161ebc576)) (leaf 0x1762d459893)) (.fork (leaf 0x1021842c851) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1131c5)) (.fork (leaf 0x1e61d439853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1488e0)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee35c63897)) (.fork (leaf 0x14624c41803) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1da1f43684d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x172ede2a0)) (leaf 0x17e2dc59897)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x20238440861))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1942a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1141f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 43 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14685c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf617c2d853) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b23544a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1822f45d89d)) (.fork (leaf 0xe21b43584d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x168eca29a)) (leaf 0x1722d4598a5)) (.fork (leaf 0xe619c31823) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b232463889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15ceb2294)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742681d) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23646b859)) (.fork (leaf 0x1962ac45883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x118a2f)) (.fork (leaf 0xde19c2782f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x17e6f52a6)) (leaf 0x1722dc5a839)) (.fork (leaf 0xce18c23827) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x108177) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 49 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14be9028a)) (leaf 0x1da2c45688d)) (.fork (leaf 0x102159) (leaf 0x2023f47d8dd))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2bd)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63b4758cb)) (.fork (leaf 0x17627c4d88b) (leaf 0x118e2a452))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x164ec2582)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xd619431823) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61cc31833) (leaf 0xced96242))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1596ab292)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2a81d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde1ac3384f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f897) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1776e75cc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ce1bc34867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1cc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 44 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(start h 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(prev h 51 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 48 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14785e)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b616c2981b) (leaf 0x87))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043e841) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21b43284d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16ced229c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xea1b432863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a62cc49883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1cc32835) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15eeb656a)) (leaf 0x1622b448831)) (.fork (leaf 0xfe17c2781f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19631c61883)) (.fork (leaf 0x1021c437869) (leaf 0xc758723e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023c4768b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1857032aa)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21a433865) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e434839) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x144858)) (leaf 0x1762bc558a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1568fc)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1d21a433865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d893) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x160eba296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x10aa13) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be36c6589b)) (.fork (leaf 0x13e2444788b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c632c61883)) (.fork (leaf 0x1021c436851) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x152e9e28e)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x6604c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c63897)) (.fork (leaf 0x20220438841) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfa1b43284d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x16f6d729e)) (leaf 0x1ea2d452835)) (.fork (leaf 0xca18c22825) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21d432855) (leaf 0x124898))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 50 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 46 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14c691520)) (leaf 0x1da2f4568a5)) (.fork (leaf 0xba16c2981b) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x165ec4298)) (leaf 0x1e62dc59893)) (.fork (leaf 0xe619431823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23746a89d)) (.fork (leaf 0x14224446889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122894))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15a6ad292)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b235c6a899)) (.fork (leaf 0x19623445883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4781f) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17a6ed2a4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ce1a433847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 44 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 48 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 57 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14968b514)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1b21642a849) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc3585b) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2b3)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14c868)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xe619c32863) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x121812))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e899) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x156ea6290)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d855) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x151872)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21dc39867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 43 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(start h 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 47 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14f69728c)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x17a2ec5689d)) (.fork (leaf 0xda1ac3284d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1696cb594)) (leaf 0x17a2d459835)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b232462889)) (.fork (leaf 0xf21d439835) (leaf 0x123896))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16629451883) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x15deb4294)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x15a2444688b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x202304588a1)) (.fork (leaf 0x10416f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1816fb2a8)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ce1dc37867) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43b859) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x148689510)) (leaf 0x1762bc5582b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1578fe)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xf21a432829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e2744d81b) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x161ebc296)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1021842e851) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xea1cc31853) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x148860)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x79072))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c63897)) (.fork (leaf 0x18622c41803) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1b42682d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1508f0)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023846f8d9)) (.fork (leaf 0x16a2744c895) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1111f5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 43 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(pinD h 47 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14d693524)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1b61742d81b) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021f43683d) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe21b435865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1686c9590)) (leaf 0x1141b3)) (.fork (leaf 0xe619c31843) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1121dd)) (.fork (leaf 0x1a228448889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1a232463889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14a8e4)) (leaf 0x1822c457831)) (.fork (leaf 0x1ba1742a84d) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e27c4d897) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17def42a6)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 44 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 52 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14b68f28a)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2bb)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b627c4d893) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x164ec2298)) (leaf 0x1762dc59893)) (.fork (leaf 0xd619431843) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61cc31853) (leaf 0xce595242))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1498e2)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742d855) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19226444809) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfe1bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1776e72a2)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xde1a433827) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 44 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(start h 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x150e9a28c)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b61ec2d853) (leaf 0x7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1822f45689d)) (.fork (leaf 0xda1ac2682d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x16c6d129c)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xd219431825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc32855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15eeb6294)) (leaf 0x1e22c456891)) (.fork (leaf 0x1be17c2d81f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15a2744680d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a631461883)) (.fork (leaf 0x1021c43786d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x184f022aa)) (leaf 0x1f22e45b839)) (.fork (leaf 0xe21a433865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722844c889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e434859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 45 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x147e88288)) (leaf 0x1762bc5588b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x188f0a2ac)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1d21c434865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4e89b) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1616bb296)) (leaf 0x16e2d459893)) (.fork (leaf 0x1021842f859) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e2444788b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1aa324628c3)) (.fork (leaf 0xee1d439863) (leaf 0x120890))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x153ea028e)) (leaf 0x15e29c4782f)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x6a054))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fa2f45689d)) (.fork (leaf 0xda1942682d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2744681d) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1706d929e)) (leaf 0x1722dc598a7)) (.fork (leaf 0xd219422825) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1d432855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 43 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 46 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14ce92522)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1b61742d84b) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021f43d875) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x14d86a)) (leaf 0x1e62ec59893)) (.fork (leaf 0xd619c31843) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224446889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ce35c63847)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15b6af292)) (leaf 0x1622bc54831)) (.fork (leaf 0xfa1742a84d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15623c45883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x153876)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 44 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149e8c516)) (leaf 0x1622b45288d)) (.fork (leaf 0x1b21e42c855) (leaf 0x1161fb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2b7)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d61b43582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62744d81b) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1646c1298)) (leaf 0x1e62d459893)) (.fork (leaf 0xce19431823) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xcd593242))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f89d) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x157ea8290)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742d81d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19224444809) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x176ee62a2)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xee1bc34867) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e639c718c3)) (.fork (leaf 0x115195) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21dc33837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 43 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(start h 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 51 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 47 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x14fe9828c)) (leaf 0x1622bc558a7)) (.fork (leaf 0xb614c2581b) (leaf 0x5))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1b43584d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422744681d) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14e8ec)) (leaf 0x16a2cc52835)) (.fork (leaf 0xda1a432863) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b234464889)) (.fork (leaf 0xfa1d439855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16629c51883) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15e6b5294)) (leaf 0x1622b454831)) (.fork (leaf 0x1be17c2d84f) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1b23544c859)) (.fork (leaf 0x13a2344580d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x18e31461883)) (.fork (leaf 0x108a0f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15587a)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ce1dc33847) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722644a889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c234467851)) (.fork (leaf 0x1021e43a859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15e2b45582b) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(inc h 45 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x148e8a512)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xc21642a819) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x18c7112ae)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d21a432849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b62744d893) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1626bd296)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f636c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1151c5)) (.fork (leaf 0xee1cc31853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x155ea4290)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18624c41803) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1da1b42682d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1736df2a0)) (leaf 0x17e2dc59837)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ea1d432855) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1161f5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 43 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 47 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1468dc)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xbe16c2981b) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21b43582d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x168eca592)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xe61ac31843) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d232463889)) (.fork (leaf 0xf21d439865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15d6b3294)) (leaf 0x1622bc48831)) (.fork (leaf 0xc217c2d84f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b235c4c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023045e8b1)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x154878)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ce19c31847) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1422644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x10c153) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14be9051e)) (leaf 0x1622b44682d)) (.fork (leaf 0xf617c2e85b) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2bf)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1656c3298)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1c61ac32863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16224447889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c22844f899) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x159eac292)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11e23445883) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xde1ac3382f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4b81f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x152874)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xee1a433847) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 44 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(start h 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 48 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1478de)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5602c))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043c841) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21b42682d) (leaf 0x11b806))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17a2744a88d) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14f86e)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xda19431825) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ea1d439865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14b866)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63746d85b)) (.fork (leaf 0x11518d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c631c61883)) (.fork (leaf 0x1021c437851) (leaf 0xc758730c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x185703604)) (leaf 0x1822e45a899)) (.fork (leaf 0xd219c32849) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1451c82df94c606ca16ec7d115b21ee216dc85519f2213a088c10f022206c216ccbc7177a16a216ac9ff140606ba169c273193209ba168c47b14be2962164c9e718890b166238a3502f228e2158c3df07b606b2156c35f04590aa61f283e303590a9e1da83bb03610a96888912083f307e47a342a383f23d1214fc1f91e850a660fc8f40852b07e479f41cd839a3962148c1cd1cad0a3e0e68e54851b0734729428b839a39420edc1db1c950a260ed8e48850f076c723428583b63912141c1db1c85077e0ef8e2c8503077c715427583be38a2132c1df1c4d098e0ef8e2484bf002c70e425d83d6372a12dc1eb1b9109660f58dc684ab07ac6e2425383b236a20f0c1e11b31091e0f08d9683cb07946c541ed83ca36220e8cd7b03da07446b6424183da35a20b0cc3b02c1025e61b8096808b30dc022423d866e312211dcbbd0da2231211ccbdf045f2694576422d88b2111a115c85519ca214a114c723181e249a113c7cb10a5087642c87c11061084e3d087a318ad07f603781ac83f73d6c4d38f5c83f33cec0008f3c83ef2b6c56e81ae83eb302c59f403598860e1401a838c83e330fc4188cdf105d079e6d08da3012b1b4c04a8c4683bf38840dc8e2283b738fc3eb8e4083a7396c72e81cf8fee30fa0e6ce4d037a393a0e4ce0f1c1a322c6f240f981f237e2005c00b1c1237e40e5800b03d207ac70481c91b76372c6ee800b03d6076470481c91c1637c46f98de51bb237240f88db88397373c6438dd0839337e46d88c7b1b65002e0fa81cd03d637340f48dbf03ce36bc0f08d9f03be072c0e781d303b60724005911f223a34ba005c00b1a7907260e48d4a83b7076c6aa41d383a6358a0e7c1cf1ae5072e0e58d8283bf077c6c841cd83d607a40ec81e103ca37846f18dd11b9636ec6de8db31b5636646c581f703a207346b58d6d1ace356c0838d5883ef35ec3b48d7683eb07ac0f481d91bea37dc6f281ef1bba372c6de81f19b52368463a8da283df37946e78c811ba107b60f68d57036a35620f6c1cd1ab507ae6e081bb1b8507a60ec81e71b5907660f481eb03b207440e68d7d1afe35dc6b58d6d1ace356c0828d5883d707946c641e983c2366a0f3c1e703ca077c6c741e783c236720f2cd850006361a0f0cd93036e36520efc1cb03b236020e5c1cf039635c20e7c1d3039e35820e9c1db03a6354a0edc1db03be447488d8d2c83bf002c69d41db839235220ecc1cb03a235ba0e5c1cf0396357a0e7c1d3039e35420e9c1d303b2446c88c8d2a83b3002c69c41d38392351a0e8c1cb039a35720e5c1cf0396353a0e7c1cf03a2446488b8d2883a3002c69b41cf839235120e6c1cb1a9a07340e79115222634920e7c00b1a6507360e48d408397072c0e69117222a349a0e6c00b1a69072e6a181c9987634fa005cc371a6100260048cdd001507160048cdb0015070e0048cd9001507060048cd7001506fe0048ccd0015001e0048cb5001500160028c67000d06f60028c65000d06ee0028c63000d000e0028c61000d00060008c5f000506e60008c5d000506de0008c5b000506d60008c59000506ce61e8c3918a506c661d8c3718a106be61c8c3d189d06b661b8c3b189906ae0058c35001106a60058c330011069e0058c31001106960058c2f0011068e0058c2d00110646614800a831f307c005418d983a002a0c5cbf3001506265bf800a830f2de4005418596ee002a0c1c9bb000d06064dc800682ff26dc003417b936a001a0bcc9b3000d05de4d8800682eb26bc0034173935a001a0b8c9ab000d05be4d4800682db260c001416b92fa000a0b4c9790005059e4bb800282cb1fac003415f8fd2001a0a9c7e7000d053e3f2800682971f8c00341498fc2001a0a3c7df000d050e3ed8006827f1f64003413d8f6e000a09cc7b5000504de3d8800282671bcc00341318dde001a096c6bd000504ae35b800282531ab400341278d56001a092c6a9000d048e353800682431a94003411f8d46001a08ec6a1000d046e34f800682331a7400341178d36001a08ac66d0005042e33480028213198c00141078cc2000a082c65f0005040e003865d00090406003865b000903fe0038659000903f60038657000903ee0038655000903d60038653000903be0018651000103b6001864f000103ae001864d000103a6001864b0001039e00186490001030e0018647000102f60048643001502ee31c8008817318dc00440b78c62002205ac62b001102ce3148008816317fc00440af8bf20022056c5f3001102ae2bf8008815315f400440a78912002204fc351000902761a7800481370d340024093868a0012040c31d000101fe187800880f70c3400440798616002203bc17b000901d60ba800480e705cc002407182da0012037c12b000101b6093800080d7048c000406982420002033c0bd0009019605d800480c702e40024061816e001202fc0b50009015e059800480a302c40024043815e001201fc0ad000900f603b8000807301d4000403580ce0012018c063000900ae0308004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x111463f844e87130e2462145698ad22dc4622464598860e34321cc690711190619984048c7f0b8c2d6463d8666311a31cc0dd0c2e0b0231bcbbb176e315a31ac44b198211122cccc4506ae11d42cc463396d613fc59f463196d63112229cc4906661734266441394c2297462b43ad98920ccc2dd84cc84bf114c237844e84b71fec40081ae84a7089411181ac83df1f5442541eb96c60c6a0f4c41314ca311a0efc3ad1889076e4088813035d076662484990a6613320e6c1b50cdd03e64068805035d002e3188633039a076c0f08e3d03be096c129800b03b207a40f58e1d1c1a387c6e781ef01f23744707872d1b4503e66d48dbd01f2374470787591b6503e66e58db91b92377c6f880f91c09094e1298dd904be07246f6425b84be072412d8df11c0e002c70f463383a6399a318ce791cd10a060e98e6483c30a0431882591c0e078412d8df28c63386c12c8e011bf238647078c8d1c1909660f08def1bda07bc0f2c1d11ba907860e882531bb5074612c86310c6607840f2862f03a118ce0f38da68c63180c6db462f9aee1a5c6ba462b9e5a001c79746299ed200147b5462798863ddc1b18f788c3b40f4562903e8c17312485a8539216d1676870859d21bd182688081c52205097688480092215096e1298ddf04ba180c0f48dba84a7096c30481e704a518263018db88c0f312424883368c0736c43758db28c03383470787af0f5206ca2ffcfab1f7e3f047d88fb31f4a33147cd45fd8cea1d322fdc1b30bf306ec0d845f78cf220ca2fac7cb10a117be000835d0bdd179e4f785e68be72fe45a78b408be32d6c5a68b448bdf0ca419045ed968e34545a045e9960e2bda27ac46308b213d43a84507a126141c84a45e793ea06ca2f2c58f0b7d173e38286750cdd172e3eb86eb11aa09a22e4c7030e0a06ba1e9c3d3188517166228b6b063617144d085c28b8b13fc4f045c3863606ba2dfc9c31392111a2dcc84f0b6204a40d945b79466311a2d8c84b0286213a2cfc3d5079606c22cec5bf1891166662282a70362014c1a44595905a30fa2c7c461188516263c485590b071e540d9458181ba11d4224456b988609dc13c827d03620f1c2b58c548aff081410381ac8afb310c1c6803518921354266809d00ea06c22bdc0dd0c361122049c093036114de296853718a915de4d28a58822304440d8803b01ed15d610b819f0c360bbc15a456b988614b41e4838c8ac3081c03e44ff9382271c0d744b189fe14040d840cb8196033c0d644af896212bc0d645598f1204c43c24557856e0b0465989268a9f28d4623454b8b7612642d6454994b20d44527454784f209c2038c26904de01c42a2c27b036114fe5a88c4906660e1229dc24b18e6093a29cc549188514d62cf859304d114c643d887918ad0d2e50e834a805f00bc621452f90a6338442845258f320da2291ca6f14d606ca290c95b08ed142e2e684048a132bec5808c568a0b2b4c56881ae89eb1b3462343ab87563112279ce951d5513be770827f1dc513b63f7831a89d31e5c3cc845689cf2f7c50a84e39346138652c8cef14a5137e51e8c4689bb12641a74435892610d226cca5919e2295a263c50d18a913165788d1115e904de09c813689831f4457644bd8eb61da43a744b9a192070486544b58f9606ca18bc93312920c5c259ccab056d0d46099835089530bb41be44a7a12642545838b0903650dde4d28bdf06ed0dd64998374893f2ae4188448d89263122245c449198e1112244c7f51689121e7ea8fea8903412c0df904c88cb43ac232447b999216a220bc4990b450ece20b83b315e511de4998707181a1ffc1d7892687870f0c87a4465878643ca22dc7ef0fa20c8a22bcbd917a2315a220c493080110ee4ad896b06f910d62dd85aa885b10b43c54433857232a415a442f92661c1c3a7442d99c21e32214cc3f12661ffc213442188422bb45818bd918ad109e61f882d029220aa20bc417187d10865778d2115e5107e3ff8c0d168d0ece1d98c3e878b2f7c1e2441d958e1a541ca441b8e061afa20bc15f029e20a21bbc377149d10462e085a6880317741a743ff8fe2252c1fbc85b10a50fc65a28d2316850fbe42d885f18ad0fb6849850321290f964f58ce513d10f164d28a4e878743bc0e190f087831f5457643bf999611321d9c13f028620a21d7c8a7114a06ba1bbca1706ed0e666008c2a872b1e1467987868723256c3838784871f228c44f81ae870724cc383874c87032b3c11c437d84360ad21bcc7f5169504de09b882a86ef28540d743759292083c15b4373909633f442643718e9a33cc3a5431792920c5a1b7cc3f105633f4414436997a62f6c62b434f84120d3a1a9ca571a3a29421a8c18303650b861708c46869f16f42d4434d943a228c38786be8697286c0d74349988a0d1c65e83aa868f0ebc6224345838618020a2c14518910d0e1ad835503590cde62484cd09aa01d427f81b0866b157c2b0884a864f293c0b98a54864706e444987bf0f710c7e0a88272863b0b2c10782ba86371f44425431983721efc3fd87b8862f080c15f43159346293a188ca571a262952187cbdf1402293a186ca6117ae2942185cbbd17821012183cad715b206ba182cc4513922d844f043038bba168217dcaad156e315a16fca5f05bd0bde54d8a9718ad0bae230844705c70f9c1f481ac85c3) (ReplayFast.packedGroup 6 0x3fd214ac2950dea3f8214ac2850de63f3a142c2470c963ee2123c1fb0c523e8a0fdc1fb048e0a1414a8f5083f707ec7c642478ae6091c3788f128ae7120c3778efc890711fc3768ee888ff0a2c36c8ed285170a2c3178ebc85170a2c3058eac85170a0c1458e968507074c1418e8283a7098c0e98e70805b003c00681b500b20d0c01643d5958a11fa1e5c3d513e627ec1e585fa8837285c36281b7112e1b9420d430996ea2d52025c30900950f6624183d8813317ac04c42918c4a15ca100c623040107460e8829083db07446fe81ed0c123852131c1d104c6180c6ff44b989721672394c7290b391cb625c872c8f531ca439647a3a12242923d0d08f21491e7e84890a28f3b423c8514783a0ce41f23bfd06720f51de681482a28eeb400480b47719ffe405a3b2d00120291d667ff90148e8f3f547f647459f5a3f0a3a1cfaf1f851d067d78fc48e7f0a3c7cb41f99e0e07e239ecf0903f11cee76f8ef28e733b7477947379dbe3bd239aceb31d8d1cce75a8ec88017002c75142919bfa098a0e8c29103a2375a148cdd31bd5097687c825c851343dc12e4281a1f243f2120d0f721f903260648e8a801703240058e8c83c3090473940c98e660a0414882890192078471d4733848239da398c2411ce9097687d825c878743b41e1459da1ba1672396d0db0b39196e86c865a8e57435c32d44b9a16612e2394d0b109710e36857838c8e4342b41c64321a1560c8238bd0a906411c06836861d8dfe4172151d03b05450a7e81c829e890340dc240861d2089120624090528dff1bf437f90310c3a410237fc481209d1bf680d86fba00e1be67f886f79fba1bd67e586f39f6a192e7cf862983f63e22147cf57051d0a367aa828c850f3d4c14346279e9e0a120fdc2950c4e18a47a681fb1ebd18a63148f6c8c4f189c7bd41f99e3607e2132cf1704c9095678a82548c573c4412342958de20a543158f0f0c963c8a315c62b1e611bc677c86ef9dca1bb676786d99d7218be754860b9d260a2e73f828383a639b2131ce1303d9074e30481d305160a0c7198e1104c5074e0e98e5e8c1337ec301cdd31bcd079e6b381e6854b35940f3425d854a0974304910684bb097488742a5854a180c30491048c07097488644b98972431c30590bc897312e4868438d871a431430590ba871b12e486743218642430c30590b8864312e486642a38546187482442a38902415a14fc29f0c3a411a14fc48120a90a6614c861d20850a662409050851f0a3c14c81fb1ecd0a663148f74851f189c7c1428d851a0a3c0fd8f64851f18a47b9428d8c4e3e02143c287051a07ec7b1428d8c523dc2143c6271efd0a16142828703f63d82143c6291edd0a163138f7c83f307e4142864b1e550a163158f3884cb0a8c132864b1e5109963158f3684ab0a7c12a864b1e4d09563158f34848f0a64123864b1e49091e3158f328483090414780c91c6e0a1a120c1d31cc507b60f6828d050a099471a41ed83a639820f3c2550c06079c12381ed048218ba049c00118860e3401a80930641173e12d84ff035e1a442e745618bbe15da217c1b7014a15820cac033006e10ba097c1b9032a055c09745e9933617a22fac8590be901f60db808500f91b5e23084f48bef30fc42e85f6818306dc06080a500f9151e0da85ce82a305442a3439980020ca424a832082b306e40c98159025d002600483988dab06dc20d434d836e0d32369cb4d16b22d1210ec21d187d0b760dc82dc8d871d3c67487548d7f0adc64f82ba8d7b1b3c0dd890314ea1c022d2c5a91996169209bc137187d116e56c845a87cb0f9462240bf837602fa35dc00712e91ae64198c3e880b101462346b78002261235ac1c117011ace00289bc8c5b278462241c5838a18b2358c1bb0e011abe51d8c468d5b28dc62341618fae0582355c00106411aa651c8c468d4f000c35746a5837e2b32351c9eb18891a864f18c448d3f279462244cd899a312234ec1b9025d100e2018c46880f101c623440b8816311a247c1bf091d10262048c468d3706f43f64699836e01f21c2c38518851a160da802c89ab135462444cb89963122268c4d11891133e2678c4889a7134c624417d837a05f22c2c1c10b091a060dc87b88627001c18943a98752311233fc38d18850e2e1c58c42870f0e1c621467d905e30fa33bc829187d19be4188c3e8cb320ac61f463b838a309a1d8c3b1188909d61d38c4484b3002461541e5836e1afa0e5c0090c7501060208c42819309d40648e171c1a1e6c70740c98cb209646fc81cb04b237e432c80c903ca37ac6e982550c06079c12381ed0c5e09046b28c6b1acd072e6f28de903960792064cdcf01923742336c20305de0b02335d0030a46401206dc0db01ae06b2334c9310da21d42217c42f187d199e43e82de8ccb26941874097812a025a331ce8f10c23a4220fc5330a722d8c20f4661893a06b2307c0090c1e18ea113c859044d197e16d85b110ba06ca32eca7114ea315a317c62f1af1096612c8e008b3b1674872465b8b3a438a32cc2591c05079e0f38da48c07180c6da465796b22d1a2b5c27b04f2310c0d8832f0ad60e32318c35f06c60d5c3188b3e8cab093464a82508ca742fc5b290c08ca33ec41de8fb28c9f3b844768ee28c9b400c53290048c973c841798f1e8c933bbc7788ee11dc63b546588ecc8c8f))) (q (ReplayFast.packedGroup 6 0x231c146473f918e1cfa0f0c2a503c1032615280c8852b079c46382a5052a3fca123c2a5118e079c123428b854a079c145447f854a079c23f428583ce0a9446382851f99074e0f382a503a515ce15281e70ae5120e0f382a509063bea141c2a503ce0a0a131c2a503ce098a0e4c2a503ce072239ac00b0e691cce00587328f53194c3d444b98ca612e2396c6530e590e36329838c8e43194c390478393621e0a3bfc9b10efd0a7e4d7829e854726bc81582a2945b26c4831460d936241922f0c70d0e2206ba17fc5e10ab611e417f860d039528ae0ad869c944f24c44f84a258326065c0d64a23989206c4258832f099d28860ae8270857f0af464482be943b067c0d081ac943713bc777490581fa1a242c44901920a24040d94a13938631124f8c95b1012249a4f7cfb107963eca4bfca9d12fd27ae62180330f6d27a6622869516de18b24f3c621181a1afa4f2c35d06c206b24f1c6e114a5278616586be8f7330343dc49df9c1e1e6c70649dd9b9e1c2c6e849db83320bb415e49d794c604c452a49d385de031415d49c983ce0a94141866309e526f61db83b918a926ee55a8a948d070a9c19e83b08ce71a0c33981cc93733e746228fbf1f8219447d289b79f0a3e3a4dacfbb1f7a19447c2864a935b0f0c3958465135906262de820f0a7506160c2818915e926ce06982cb0c2e1afa4d5cac5156a122a005c2a51cd226ac00549b1a0b22b5482d42a59c5e051471841e7987e079c33d82a4935f40bc235902c935b43fc12e49ab83c203224d4c55d0a5126563318e6a9327034c434499182e205fc52b498f8332066c5a0498d835e03e438fc71f0d1e07324a8c95115e9262e22e845093131c6c38f81ae906b301c41a4985835e14143e98318930730fc0d7825b0f7e2152083c107020a1e12413c175104d26063cb879918ad25fe368854e92fb33a426f497b82fe05dc356497983661a2c2c44977988a2dac34a80f90fb51b763c986dd0f15013e017804f0d0925d62af85288dc71b8c36a4973934a2be24b8c2f5086525be29c8c4892d714e461f825b07e124e63cb89390ea90cae195896a92db31145b586950c5922ce0d780f90f8622ca4b5c33f0d5511ae4b5846b188525ae5538c4692cf027c20c81b08e97049c091874a92b31ba41ca484d90b21f2c426495182ea2bb24a1c5af0b5908ae42c87c90455245637488e2921b17742d6489185da224217ccbdb05f121fe42c81b28267293c43f8a59026606ca481c85b109d23ee5f188f98dd2293a47ad08d0f4620dc479d09f21420fb483f90868b8f261c35b41ed8cc63a620e8c5430b8e07120e4c1d1039207b2477cfbb11db3e3c7d248779d1e21dc74848eb8f8208ee49e823a91cb211c2ca48e1824a165241dc83b1889237e16f84e10622267436f81b291bb1b940d748b383ee22ca46dc7cb15ea057c42948d994c61b7c52a4845a0e6421a33ec8450cf9235e1208288916f07bc3ea88b690df3a3c4378e9091ab3adc75f48cf8b7a16b2466c25b0f750be65b3800885d30ba417c883091970db41b381ac842f085c10c81ac841b082c10681ac8d3f311434f8d0f059123267ed8fe290cf3a3c4338e90918f3d2411e8f4a906313f441848c594b204cc52748c385ae0b1c62a47bb8f761a02460c7d516c607bc45bc11b10a5161634081ae83e707cc2c248b3835e1ef434048a19fce22567fd90108b7303f407a811d0b7122460cc82b486830d04355488186c20d74129487f988a266452c817f0d4521e643c82df14a921ee177837c90f333c4370882490d3117422348558cb204843374847969a2d3c62b482b90563112422ccf50b2920fe5b181ee907b422c84f483b934a2d84351483983d206c241bc7a90e420f0c395824108ca0a2241acb6904b120c627d8c54905f23a40d9482d8896330c22347ef8fde1fcc0d7482b9052343c622868d16d60b22414cc450d1a2dac34f48278306295a411cac11045209616f81b313322962411c6e90d2a1e12410c78f19de1e2240fc7930dbe1e2a40dc20f101717042d148018dca07923fbc5530a511fb6368893d0e991fae3fa8c3e8fc70b1c17282ba8d9f311c0d982df0d9e1aba365c9330fc517462e88c4889eb1e4c365875081a311843c984f4819b033406881ac8fd309b464b826e8fcf06bc3ef81cc8fcb24bc3f1c7f1124d1f8636e87930f211f7e4038803035d1f7617682c08fb718b434f81710b711f6624b849503591ee64048b6b167d1ede1c38cb907151ed636687930ea11ece3918a9d0d9a1e4c49987508f6324bc3d7c7ff124d198616580d304060b022bfc1ad0afe04ba0cec35f01a20672110c49b0cc1087e110821f035912b60ab869c895712b425581ac8e03024420246ff89461bf62dd85ac833b00cc0ce86848df71c640f2416d98862a7c2358c4682d705ac0b68aec847b08f462146f9877a310a37bd09706411bd683790888de741bc8414299a0be40cc14c46f1a0124072377cfdf1ff11bb67ef8ff28db33edc7e6464b9f163e82315cf8b1f4d189e31586268c5f3b9c77d46299dce3c02145c28b1da1189675d8ed08c473aec76b461d9cde3a1a0e9c1d31d01182e7378e808c13180c84c87012101180e2fd8701210917ee30185fb0dfe4182301c61d20e117ee2f582990dfa40d22f5c59d0df6407a2cec59d0df2402a2cec2950dee) (q (ReplayFast.packedGroup 6 0xb4c13785df04e61f5c4c9870b01c201845b383fb07fa251408a80bc838f058c3eb806100ce08bc5db8c4482c72b5456785a2822b1b4410d810b022a271c0848c450eaa0dc43ca8a1f11be0c4452c875d02c22e640d683410dfe31220b0cb630b6102f605a8505045e31145d880b594061b94188406596ea00dc1fd83f907fa1064207841500c2019c02883f313fa273c4e18c45043601942ee82d305e20b945c280bd016a0a7437286c90e36169c5ca8a54817b310c5ad860503a23122032c05100ce018420a840f08322dd401b8d17139a272c62189fd07f60fe41fe83110dca06bc167806505e20b9405a80bd0c0a07142a68537100902f662a8b290a5a1504402406580a2019c0308415081e0ff41fc83fb006e2dd420c89fd06221b94167821b04de176c5e0841913fa0194028806700c210542078b75006e273c4e689cb1386311410d82730fae0ff41fc83fb06221b9416781af037214141f98c3f04b60c64191888b017a0b1c4a08a9d0da21c241b887510cf61d6c3ae8b670c2e07ac2d18c490dfe03845df40bd987e02f418982bf038e218400f801902c207fc1008162978302d44e689cb035e310c5e0860503a231225e0cc431a2e3154594852d0a8220125adcc4318aa2ca429e8c48816b27344e581af1886270c62289cf187e250412d87bf16b6250416b80b5153a1b445d48370977f065c5d3c05b0d092e8616682c318a90b3e10d8c43138631144e589cf170a0934125826f059a0b3c1618145187e176c12d8b5b98aa26f4594838b0a822d6a5c2c20305e22eda5bac3fd08320fcc5c2820f0dd22dd25c2c3f300a2018420c83fd07f200dc107836316ce185c22380e1170a28042d186ff18912dd64fe87f316e92e1637483108fe728045f18a54806f0fcc028806108320ff41fc83fb006e080c5b38b85174e2e845d8868f0e0a1fcc61f4bb7849a092c16682cf0586051461f8c55188626f41c5867f0cf615041b74bb197622edc5f689ff134629625dbc4e717052ec60d78bb1037231245d58a0117be296430b89a7105a16443558bac976331245d7c6170dfa03844164bad81c206b25d5c617105a168c07086fe975319ec1c2461188e618442274ba797420d5c6214ba1988a26944b64b9985da055c1394b9392a206ca5c5c9bd0cfd25de622897712d92e1650186e506212e0e30b85a697032b3c5b0823896ff1b1c36a4977933e25da01bc709006d2df642e885096f70bbc169463b978a18ea5bcc99d118206ca5b8c21b121912f65de84bc96cb0b2c12644bd91122a621bec985035d00de54e8b6313fa2a5460586211822086c2d185a715aa177c2b08a5914aa31144d186e516ca2d9c61f825b16e206d41b680e1035e312420b8b450a72310c1c280370066009c1ba837d095212f417981ea8dff128425181ac8dfb1bf437f84a103592dd65ba86168ce319c40e64b7788ea11425bac5a70bbe1ba452a4b71835a128c6244b6781be1a625b2c4a11891261607580e7110a26125adc67b0cb11de63bc877e87a73e1c7c743cf879e0f4c62a4b1996321934623403f807e010c1264b59a01a2d5e516902109012d5601080190a8a028c3f44b518cf60e22031c06100ce093202bc05700c60932038c02100320bbc0384b3b8ea2337c3a94b3790ba21fa598c7ff12662c9c4934b2b92ae249a594cc43139e270c33f89bd1889199e7478e9110ee199a593c89b113206ba58fc15f03652c66801841920090f4e7d883d31f650f3e7d98fb1079e310a589cfb1198a3eca378c6f105312c3e4088ad3167d2c3655d8b0b953a2a52182cc45134a0c12580c459188d20164028b6315a62d1a117cb61045d2b2e38786c5110e2b2a575cb6301f22cfa1b1c3631885017e124805f049d2b9e84f87208bff17fc4dc497f977a25fa004c9690011151613c85448b5b0f742e085ac93c3034c4f04ae190b21f244294ad78bba08242d24acd941a28440d74acb94221b9c0f240cb834200341b280330195181e0198384866331242e683310c0d2b2615e8c7d0569032e0d680cb0d092b1e34987f38fe62abe33a81cc955b1fcc2a344c7a126425428384c692033b844808ee294830c1c520434594ca0d12320c16d153a310c3208c4694eb143c0d88b0714e9101e5de84069557404484f902521160a7c554c60d20ed2a9e09d8c4895431b340d94a9f956a293a54ccbe31765190e6218c490a660d6415386430af9101e62384690122101a543caf719f22bc2541c9310da21d322b4c3ab068e15a44d38aec9503223c5de8bb294f304ec1244a75800606ca539cc4318920ccc2be4a7193461ada533c27118f209b2525c13b099929165b782388aef2ad42bb4a4386962eca520cbdf176528fe7cd8fbd1f0e192a481c45d07c220b238dc71b10011fde4a989028a5714ac3fb45838f26160a185c30b0666312251ecc43066614cc1c24073849201cc1264a3b98860cb433f4a398d2a1e223f2c95b0fc9105e2dd8416946f31242998452946b0b8c519c5bd121928c60de81b2945f311c4be86ac91eb312432988f4906f194c41b47298ca61ca2301c9af1362079c46382a50c051de64d78778853326c44d782988def194c37b47178ca61c5a2fdc2a5136226bc0f388c70bf64222240c9af09011cc615287308c4f231c31341fb854a231c0f381fb1f4d0a1e4638286851b) (ReplayFast.packedGroup 6 0x4f44a8417182e206045434c758b760ccc24c84d498e705cc0c18a8698df2674543818309c131b60c9819705c52d4e23a80c7089120d655e8834915711d4063844c8d6f06bc56686b68403080434f430996a60c244554c6b87d61112580ca19141e2804580844c98d304ec097428393ba37e44ef828298cf1514139426393ba098a632c16f02f62a1a631c695158227b2630c7b71f51317e2dd8499082e32b42d5412d825a04ac5294c5d92423bda62dccd30b4d3166445888d035d092e0a0824a84c7277c1314353958a1ba41a94c53968e345c5a24c51889e32242264c4f8c2e25f2626c8110d0125fe5798d1315e912962528ad6806308f4199897e805700c40158388930b11544c2459f9f62167c7d94c4b84aa3bac77f440f9f62103c7d94c41841e185c39d4c3d96ae41ca61dc7d515f10e8634b83a10c5925fe4bf8c4680c31014030840a84ab1e0c12a428f8f060a3a313c7830c4d09963c182648e7b1e0c39e41f98f0607e2123c783048d0a163c182849873311c5de854e961b1c245864c37877a19fa61ac80912b6213a619c2210a6614a2071ca9301c6111a47ac5eb11ea41ac8394c3198860f7422c85be985f0bb415a47c38bbe08ba0a4c7c30d02052442b482381ba1c2c4114a99941e2a622ffcfab0bfd30b63838931124d2d6e07780eb0d2a2d6a615cc490282140426948d59dde192432788d49853173412445398a722b542664b7d8d1a2df243ece8f10fa3a422d8c69512b616c2613cfb113f63eca58fc855163e19ba411c9611045309634689fb0d41308e4b087d511c5308684e906b0de52d76849909516122d7260fc2f305de153440f8824983b23644124935925624d462b4c1b8d1a21744274aa19542311a60ccc0f111e1f9207bc08b01ed305e16f89cf0dc20c4260acc4903b214cc6014c0584f2093a601c07509a92fee372878495432a841704bf78d1e25aa038c0a300e12fd613e827718a92fce00b801105c52fc60cd84a897df217c0f84be7802e00441714bdd97a22eca5ecc27902aa299a5eacc45076231bc0ef4bd19126225c0d74bcf8b7220aa5e6c7d30d012f2e6218c4903b205043214bc98a7231225e3c95919be1ed23d2c7a50f56129a3c1cf0d0ad23c2a064c78301922f0474240c981923a725e0ce8f1d22329473e4b5da1260ff484a486987ba21a219dc33b0d551c766228b5d13f21a8238cc7190e3a06ba5dbcc4500ba11d413a4bb18d8e079205fca4f1a322942031ca8f06c6111a02bc1b10a8a023c01fc05700c600fc05f4bad969233fc59f4bab9886116419980349733094c37f869c970b3fec845901105362aa2574cae920fd12ce1798695109d0ae625982b896eb1aa45b9c463188525ee1ab897a96d32f9c12c4b5b81f2212a575c69512d51f7610187dc8f5f30344ab87070f5d2ab6383892694eb285418a4a3196c62cdc3fa8856945b2d8c1b94a2795722b142244a1f8faa2d8c57649cf85be06cc4ce8a588a8f03a42a3499389fe2b1a4c2c45f18a925f616580d3056d25ee22c844e89970504265496b92c207ba4acc6cd0f261d4a4a4cac112b109461278c7704a1151e12d8546928b19d43aa4409988e102463b840a9283272c4e6838e8e770adc64182bc8e6f1cec39b8ee11dc63b647668cb0920b0b2c10782c08eff1c6438e81f682b304ec0ac460d9bf227740e442a385461832143c2a30efd095612a82868f07032474f460d8c1a1e0a2f5c60d20f11206240900920450a3e14c88c703ce0a942f5428d851a231c1478f9890670a347ca47b7851a3e4a240c48114590a7e813829e8ebb037c5d6471b8cf620ca2b4c949187d13161a48568874f13146228af515e22dcc4d383a68e0303a406189cd15d51bee0778adb09fe08f435b46c98e0e289a1edc53312d50d9e30d82cb01a606643ee432b86ce0f6c19544bd940212f230ecc470b9a1c02004cb690011101e2e884068a9b03ec48245418e0e25343cb87888a6f14cc29c8c3f0ffe17b2255c88d0d921bea233c0ef130910663478aac882b284438d440f93e6167c4fd8a3087fb144453a42f9957e0be21fdc177188e05fc4be897a83a3119c0e843f991161efc3fc868087e71edc62141ed83da0d36398861c859f1b1c373834c806f0b3c01b8ac507f20fcc5608ab9188a3224226835718850c8e62182bf16510b3e01b83f907e60b3a189c9cd139606ba167cab915823114562844f06ae310a15fc5430a7a315214ec11f036509862a98563174107ae25785a2822b038422340bd8c2a168a032c955113a1b2a028c679036500de101806107f2019401b836307fa01441f98b6703d60ff41f9805100ce10641fc806516ea00dc0308b67017a0bb45b182ef05e602d41b18617088e058c070870b022a185c13086fd189104561368bed022a1f2c46d816b01f1045648288df1402168c37f8c48817b10641f9805100ce0fe40328b75006e0d8c03080bd07fa018c5b383fb04e609bc3eb8bed0c2e111c0b180e1045e311414e8a010b2229641a081ad00da045415f429d9756312214dd025053d080627f8c4483ff1a5442541eb8c2e111c48681c781c212aa08acc0d150102f601b806506c62dd403383f307f60fe41fe840f082a014410d8617088e0a6c169827304de177c2ed81c708320fcc028806707f201945ba803706c6086c30b84470536)))) (q (q (ReplayFast.packedGroup 6 0x26945b18b3d166a2c943ff857f076627844ee8ac113220b22553cc4909ba16f42668c15028a1c6c32c8ac116462c6c41d87c302860f2a4c8c5830dca2642094c567188a144c28c851d0a3e146c4ba89a5187e2d8c36386cd0afe312426e85bd0bbe168c26684d507d20f9c0a2813b035a06d428287c315ee17a40a381b3163e19e459186b90252046c34f457f8a32146c3ff8bf104b6037c0708001035a2a9c2bf4cd98a26146428e851f0a3615942aa8c3f06ce1d345d48c4308aa31242ce85bd1742168c21187dc8c0f118430348e1987e19e4470875696672ea435c4317987e146428f851b0436312459983170b7a10f42d1487b81ba21ea599cc3f0436146c28c89fd1666312454e85130a3a16f42d184cd028a3364590836f084a2ea266ccab91529335e61f885d0cf21652599c9c3188a147c28d85190a3a144c4d48c4316462cf4624821b187e0d3c2de85a3099a135460a81450bbe07c442e8b33087a0c5a668c5df0ba216a2599cc43187e144c28e8b3316461964337867b10b20e2416f83bd054e06ec0d98c65133a2c1c35948ef823e1d42238c47108aa1122414cf9d188a310c7c3865111dd16e62dc8828999f11ac54e8446999b2a743a64cc9934a3262373c6e7176133162358a9d0891330617282c0997f1b9405f45598ab2311236ac6e514061b5265ec20313b5231e25c865b118d26d67ce8c451f223e944da4cbb95860962647c9fd191d1b8e36386e282eb05d4164413d988a308409e8b5a9937256c610490b8e16034c48589dc85273b841498ee298ef160c2a686890f1f33bc3c74c5b86261a1e55c8a948ce31a1c0ed8671035d30866228ac10d2a1e14095855989fe1562405cc43130a31da3a9cbeb045d04860928753022e0484427412582320494427417d87ba202a0aac15502f92c366058b0593862c324eec6c318fa27222accc450d2a2b042ac89769393326c3a8494398fe113a026c5d5128500be017804c93632bfc5828c56859331141648ce30d4526be44386e291eb135c26a48d793e606ca41bc9a5106d1cae1c6872d0e56231e1e1846511ad20de56087838dd22fac05f4733a0fe421c61045af8e5611922cec5af0baa16a21f0c5af0b6a3152152c5d109990a6639988f4851f0f844ee8c5b051d079e1f089dd18b61e0c14c88c703ce0a942ce901c8ca7316c4ee89c88c131ccc41b460398b627741f087830c050c861f08c5b13ba1e0c32982a5136226bc46381e70c120c822fdc3e118b627743c185fa8db30f8436c41fb98b627743c181fa8e8f0f843a3448787c2121a14ac3e113ba316c3c182948517277462d828a88ff277462d847e83a727740e9457393ba316c2b9448393ba316c24141c993ba0722279cc5b09e51cd662d87348017316c0058eb31d910f0e39983c288cb1ccc2324cb787c23f4265acc5b1d6132ce62d8eae99630f847e94caf8cfe00d404e85448ad709dc6218985006a15aa656cc430ab612c44c28034991f270c6474c9d926219a464e86c29957311456086910c591d2e3a582df036605dc3574ca9934a2bda026c04d0d0916ae2d58cad0b4532965f680be990b111c642844e994711d406e844499431f2c0b2897e905f239c4174c9f8da224c438385830eaa19a464ecc7d193711ac1c24c9997d6287a64bc1190591324e2de84cc99232b044b6414d829a1a72647ca9d18221c544dd4c8d98221c5449349798e0e2b0440f8978850b0b8c2d1424798b60f844ee82470db231ec14249ad8e661cb44d64c8b800a2cda643c69516d6213a314c62904a930a609d8c28813f027c03b81b09907255c44187b098f73e6c5898f9c8e67439c5f690e887c33f1c1f08fc7140a3f221f0cc4707c23f22324cc5b1d621cca14bcedb0c910a4e14b8293036131d662389fd153a1aa262dcea504223a9a50dcecd1db2286a420c5bb07ba168a20bc0d308c2111a1f2c61307ba105a096c617133a312462d81b518ca210462183e518f604b40b88c7304222d8c63a835718de0fac64184a309421bfc3ae8635088e2b142318a510b6e1bac04a8b66990716f42d14c7581ce3114349820098b731941f28c7b18e6316c0d7813d16c6254262dcc4713fe28ba61ecc5b0b41134626a8c9509a12e9684d8ff7210e403461e48ab88c222aa420c3e5188e280463743e587ca31d45b18951027a267463d812d02e231cc6218b9d07ba2e9422c884114b20d5c5628c5087cb2674624812d02e2084462183dd0b76116430b85a307ca128c250875c87cb18d4223882d158a0d8c1f24c75933a2a1c63a8c4298ff0e5c33f4841988a18cc27f8841059131ee6398c82937f2aa484548a9937e27140d7412d825a310c6248533093231ec63988a898f7311c4ce8a87160e31ea63acb07189214cc63a4c7798fa0e1217bc2f709bd22a64ce89fd09c104b6639812d190631da184c4690c0d04b65b18951027a31946398309083204b2184cc6518e631fc5b18951027a322c64387d504220c246328c7316c6254409e880d02590c2659f8c1117fa04b44ce80c3150e22a457d830899172d8c5a2880d025b267409686b6990f2d8c5e48b450fea30fa0eccc4906660762641c99d02593206317862698ff31fc4ce8a8698ff283c639817509c131ee624833318f531f633d8c3e98f716ec26a4c79866619fa563c713138a2b1a63bcb630626) (q (ReplayFast.packedGroup 6 0x337c49d894703da0af439d82f30fea02dc4d48acf17be31bc1cf897d12b102de3fa82f314023114242813d190e1a545608add0292217c3c48525183d012e5b185130a3202dc0158acf062e2f7c2bf8c3f0fea0484500851d09a2012c2e882a5028a17dc1ec89a50bd215e21eccc3f0fea144c28c802b024215fc05b804b054a05142fb8b63189205042e88acf062e2f7c5008c4518de15ac0d981bb0c85012e5b1851b0a3e144c0158519159e0c5c5ef8c3f0fea28042c683dd099a012c0a286cd0bee06cc16f8c6509bd0c5e04e84d0816f15fc61f87f5024200ac50085190a26147428f851b16c615742a8855b188a02dc09f8c4909a2135c27e831707ea0f64152813b188619221ecc121005630fc3fa85190a260f642fb8145099a16321eccb63187e00ac3fa857f0aba3114090813f0a26146426884d7062e0fd42ae8c45005604fc62484db027632545b1851b0a3e144c28c842305be134426b8a01016e30fc3fa851d17e60f7431f80db00962a8426f81b50d8e2664168898703ee11240d7860d07b119265f98b8d1712036c2ab84711741183644f85ff8f9e1a0226dc5130a3200ac266858c88470514266858c87eb2804560840108450c5e09085510aba00ac2bf813f1892144c28c84d109b613f426b851d16c62f8c18b8a6704ee09ec6564317987e2f4c5ed8a01188a1fd434a8ac108460c5c6248c3f0fea331c1fa8ba9099a051409d86b906de0ac4621830910be2d3c2ff4317862e2e1a2ffc9810d85108e34a885d16fa1e5425985cb0f1904fe61f87f50a26147428f851b16c615746228c3f10b216c434a84b308662144211813f166515fe61f802b14021464289851d0a3e146c5b189750ace31145ef83810f960a4a2bccc4305be06cc52981bb02621b5c2be456b98de2f1c0d944d189a23122200cac118390f66624855b0aa21464289851d192a135462184fd09b6117c2b58a66862f3114550899907f61a82090cc3f02421fd40158a010a3a147c28d8b63062e15a449982bd0e760bcc1ec851b0a3e15a461f89330e760af417983750a32157424281b901c228d462443d9959e2f7c637839f103e0f645e34317987e00ac50085190a26147428d8b63062e31142008c490b7a23d4467440187022f7c3e5829287b32b1455c8646873f089c0d986890cbd0c5e015851f0a36146428e851313522f7c5678c3f02421fd45008b6318de0c5c1cf8c3f0fea2d8c4ad82270b0631242de84cd028a17dc0d98c430dae250a1cfc97d0f6a31242de84cd09aa051404e85f703650c5e0158bdf14022b3c6378c3f0fea14642898c0b15722a5446c8b23166e19bc62481451925048661f851b03da00ac28985190a3a147c28d897517be2b3c2b38c45045e2d8c4d28af7028e280461f83170d9a048218bcc3f0056280428985190a3a147c28d897517be159c62283170ace31144d2857f158232fa18bcacf045e2d8c4d28af7028e0f6416f84e08527311456088d9024107b62b4893313b5048662289a51582273c33c87950d161b0c35089fb0c8902de60589c3137500ae61f802b12663bdc73481e1019232d449e8eb71d860c5c28f8569188218340f68cb31bf2083c6278de513be194c76082971e0609940908f870f6e14742358513006a19fc62186490e6e07e414686230a360af4179851902fa3f641ba80e1203243547f789db016e193473e82e30cc611fc0dc8eed090a3bfc4d48651076a0e7c12a907f0e860a4c7ce88291f1e121c3178cb70bfe1d643138fe31962192c7fb8fe70db240347fd86ed16ae4044378907505361ccc84382a30bd6422c3d190a10e55048628f8c3f005624f4499820f189e15a428d82bd0a3205f45b189db0af20fac3fa82f30242025420085bd1891100620085a88243089c59d81210b060b7c170899d19a213822bcc51b0a32083c2d185bd189112162ac8c210d8e1b52200c25704990f564cd89f30d410496061899281cb0b7c18840b788d600d433f8385187e2ea42d08943016e0092053c99d09c1012e61f87f50d520b8452e8a610cf2335c3a68757169a2d3c3d5812518ae0bcc4ae8ac8804b11ac6678c85089e039401280a707aa0114025848487b330fc33c88e10eae2c8c0938c9687af30fc42c87c10d710ece093882a8057083c01542e785ce0b0c15e42c994c6278a094c89b0dcd02a662485bd11ea16a2015c51b0a3200ac1f585ab0b7a3122015c02b0a3614642008c48805730fc3fa851b0a32144c5b1802b187e1fd428d85190a2614742358ba9070a312426e85bd0bbe133426a857d028a1c6c0dd85f706de21640d98b1b05be0eca015c02b0d8e1b3462484dd0b7a177c2d184cd09aa051409d85f705c606d4282809d05be0ecc0d9402b987e04a43fa851b0a3205f4289851d0a3e2d8c62484dd0b7a02dc2ef85a3099a13540a2813b028217dc1718c4300562c6c04e82df0d5e31940d981bb0afa1b5c09880a90592294a1d9c99d160e31940b886b2873b2f5c62b42c9934a3112054cc43189216f4266814117960a9c5a8874c813b1f2c584897e8057310c0548c3f0cb207c45d4867b10b2115421183890d0a02741ce802b188a15c41e5857907b20f5a094cc3f0a32144c28e851f0a3625d42b38c45025233642358ba9070a19fc6218aa70a3a144c61f812919b211ac5d48567188a146428f851b12ea) (ReplayFast.packedGroup 6 0x25a450cfe51fde3fda389c70f0e2606ba44fc8db0171221e36f86b08f1f1b945bf45898b061e3c2c44885a12a129c56f82c890f331242dd82a902c512163ce848490ab25a465d484b8dfe16aa279c4f30c4518be1ab8580815703fc055428b851613bc317483d87ba25ea415c68f109520a684d88258e421c5c4634789988a13fc3c4480b953a1c2462d47bd8e4211923dac2a707151ebe62289c30f111eae5f589a315a2287a3d1c6e508591e2662289a519211e1e65888a105351dce7de8cb68eaf1164226465b988a2aec4b6464392c2190a232c4b90e2e0f0c32d828108ca0972373c6e70c4d17e68499095094e144428785f882eb266c0ba8af68e93086c30b8c3c8e7731f43a6472b8dfe2102373c5950c5d1b5637f85ee8d673e1c6218c451f3a194409846819f623ecc61388d68cf72bf44c0466d91de1d32330c35718890ff658483fc853b1d3414e87508cbf32dc5898a3e8c933e942f146438f9e2d6a0bac18102e9182678182648bd33a6465945e39f7632da12aceeb04a90f1e1e38bf48b9f182c27942559f4a3bfc12a8f8e8b8f2d146818b4884d7329c13545c387fe42522b8cfbf0eb232c43bc8fe70f3a3fec2b845b989e63b022d9c5391685165627986248b1b1c5c2bfc65b08c903e607c85c28af73eec65b8fe28af326d465b445788ae2eca2b9c8b709d915c655586088a3b2aa486a851c8abb3bfc12a455989e63b0476a451f9bca37e44ef828a8a3b422c84f87211359146e5e48c528a3320a465b45138ae6189a276c8db172512ae3ce8aa9090b20f430443ff8a1e14440d843f981ba25c21ecc719035e1a440e643978f7a1f1c6264335818a0b2c33643178fa20fe2174cc490b7a292a15bcbc51786315a149c6bb18ad0a460d7822b8dca12aa0f1c7690ede03920e1c6511f09052662285590d2a2b045fd413f959e30345ef8a80826f17542d985a88263192c36c40b997d62de450f40b7910a221c0d740ab81ea0b7c36f849e8153310c2308384813311242458b74812f13fc655407987ba317a025c7d10631012615a8079056d00ae0a28854804b0094383802a808f257412c402b8a3600ac1078519008e0fac2d185bd1891011e012802b041e147c28d870b086630fc28c80470ba216a42ef804b0949011e28d85190056083c28980a90a361464015820f004a05f438287030a3e1c2c2198c3f06ea144c28e87f50a0a0bcc5b181e3062e01246628047158a311434a85c4809331242de85a9099a177c0a28c6f0091012e382870305e62d8c28282ed0fea31bc1cf8a6311b213843b789a309da1722024c5f71541011e2358c7f198901163b58773061d00ae0128707041e147c28d80250e1610cc179802b0abe157428c85130a3a2d8c15b82cd008a011c5008c3f0fea0bcc622822b17c6312426882e90092270c55a85b910f10116012870b0a3e146c15b82c30ad210cc1798c3f0056157c3fa855d188a2d8c17784b310ba21643818cf3008901262388c42808f00ac2ae8c450d2a2522022c55f187e1fd42ae8c450d2a0cd43eb855b0aa2144c28e8a01158210043c385e30dd61b7c136897704fa2c8c27f880b026d00ae101802b0a3600943858707112100ae28d851f004a2d8c61f8acf0fea1c2c38187070e0a080c15a82f314022f7c637839f11b2298c3b784e709da06ba012c02b159e01141078025009615a461f80450abe1fd45b1855d188a1a543fb8131154a00ac28f851b0e7602dc15e40258a3a144c61f804b08d62ea428f8a9d0262146c4be86c30abe157462286950ab600d433f838516c60094560813f0b0627cc4cc86a0808b04c428d81490ad232f40258131187e052449e87490ad2144c28e846b0cfe02ac54e8c43006a0e145d4802b0a3e146c5b187f504060af415b82f30172037c0708045008e012414880990ae2250c1da8c3f14322f7c637839f037606c41ee858d012e01ca0a4c02b1402052428e8513187e00ac5b182928293012c54e85130a3a11ac33f8c3f175200ac28c851b16c6250c1cb8a19198a034c3618bdf062e31bc2c1413180562b3c61f893300563034098855d188a070c5058a09029227c20e1c1310056303461f855f00ca156c2ae89330096144c28e846b0cfe02ac54e8c43006a0e145d48aa51546146c012813f07b2080c2af855d188a156c61f87ff0a3a147c28d8b6301ba15ec238866d158a0b345d08bf50386175c5bd8a670dd61f5c5be83ff05be14945ed8a5487b327c44528c9a826330fc015804b0a261474235867f153a00d41c28ba90a3604c42b2856707b2286401243d9987e00ac49981310ace14742898b63052731145ef8381134a0a4c0a38af6826330fc499802b181a04c461f89330ffe00ac606804b153a144c28e846b0cfe2ea45528ce90a362d8c4a18397143233144f8895b1216089c2c183d91646165442f84e918dd04c609889f112b622942424131988a012c54e85130a3a11ac33f8c3f175200ac28c851f0a362d8c2bd82ef14022b14330831717be26943328c25104a04c4361456b814606c2292cc3f07de239226dc4650dee196a26bc13b0d3911de17780dd0569108e67085f487eb19e43ca86c287b3256c567841908ee0a964cb85c6829322940a441ed913a1eba0a4c3af024306d42e7404b840600ac5008c3f0a32144c28e851f0a362d8c02585691266))) (q (q (ReplayFast.packedGroup 6 0x1e36080878c902b401458c88388f9f31144cc86a113e619fa3c6c58303661b7c3c6432d98fa0e1a04dcc47065a28ec04d84088c3b311c199861c8bff1f3c2ff881510a5331e30d836b19452336623845d010e10123e2c7c51199025e6228b61012d32fe62385c107ba101265ec20917ea093a5a1cacf19792d065a08b4293ab269c4ea827498f3310c2998c7887330cfc1cc417f981a27c20b9c17302fe1a8265ecc0b16c2270c5d64cb78d861d543a7809508d61012142c2030b7a1bfc30b8285095b080c0c9813b0959173e73e8c3f1cd2198c2e74c6382be053c0f84a6d8c32302c2d144c195a62d8c2604a6994d229b462b4bd5927a0f5a14acb6f18c5079e14a86f103ce1bde3268fda85bb229416e4337989206c41978336891f1bcc37b43d18afe1ef437a848f0e2d0eae8078b5686732f541d5805300b206c419c81ac87932ae418a42a384f209ec15183c907a206c265acc4517b206c4153833d17a91cee2028385012a1cea659c0610af932c64a5895d08250bde20982f68f7b41fc83a90870e6642843de4b419a3e2d02656c1ad06862e9a655cad516c62eb25d3ca25174d235675f8a1b1db62352654c7d70faa09a2653c6d1153a1d42222c70b0889296e5628ab908950556199840c807b06c42a28154807300e401e844487b313fc1ec44839d9a120a4c8c99121251b6e56086df14b5079636d81e48d33003415480890d312c9655c8b24994b198c61f4a3d9886116451e42178eba085c6174c9b934a329264bcc45134a2b043164c958c2a206a4e9c2cb0406274a2ccc019003600742cc4c93958a11d440f4c91943a0cd2632c36b18c932160a08501099d31fe42384ff16c22d2a63bcb89007d31a64ad86ca8d0f27f43434c0398061332632cc490932159c30981990a5214cc621460f88e6176c3074c5b8e46320a627c957113a2ab2626c4870eb131061dc864484df08242ea827d04dd309e23082e3018d3096066844698432cdc42b42c997d60b225dbc9a7134a2eda053c2df014e06ca60fc8c3058100fe2a2803f036130761028c68955b24cc556487d8332186c294487790ee21f44e74c1980aa0eaa60ac41314a9123e1f6909a85230b5414841138226123a03ec21500f92fee37482df133a2fac52d4be988e6112201fc08b007d19ce33981ae97971b9452747878f6e1e1a5e1c9a7134a077a5ccc5dd02ba09a2510c5dd14412e4e1a686630bd12e2613c8b888f771f1c3dd497192e2424a5c4c1410a750996775826496ff2b5459f4a4b8f6e292a5bbc7b715521e1e7d4878696b71d7431a49239246249459f45b384c616ca300cb09160e18025a8c46b18a127767df87468c9f320432789dc8b670d342f445398b662cfa035c06b0a712cd623a80dd0c692cce2de820f0b452c963748a548c9331147ce86510c9121b616f886d08252c7e4aa88091625258e55b8be912c60962414c8f310510a06140825c94a729546878a52962724c46464b0d8ba22ef42d545ad841216b24f4cc45134a2b044f4490b81f6242a14fd00d053d2bf64968750818f031c5bb482b92b620aa56fc8331f511e1e7df878695af403c14f47dfa0221edc5258ffa8b0b1f7c2c245df97be177c20841ef8fbe07bc0d7469f988a1a344fd869e83df1a4c4aa81ee95931f544a84aab97be32a2120c241051121963e58aee90c7218c4328c56954f3e14098417d82fa33542084aa199aa168a540c35716ed299e0e4860a94973ea451fcfbf136128d67f786ec943f0f7422c8c8486070b8c181441187ba1042126c5c101220932504c8831859252634a89611291281e83a908721421c8425c828104ba15fc38b909b213a0fb483486f293c73ff48084465a13611924f0c4930b7a2b5a4eeceb708fe320427743cd94c6295a151cbf5079a0a8a094c70d0251276e605894115311ac60d982df0d611cf6209849e8ce31c440618670877f2a741df4017802e004c5cc41ed926607b21cbcad311160e5a105c20f189d056624b820b02b1032e008800f01950a3639e828c83f307e4146473f8e7a1cfa4ddc1f90e7d0a061e1828084830f0c120474799621d1a4daccb11fd126c66588fe68193032465a42659e0a09924cdce9b19651d2e3a58c4682eb05d4622498d86262632459cbd11165204e409899a935f281c586412581ce0492184c309188526b66488c44906b309462247c38bba1f0a071c62101c51c6e3918c188a8f030c2a344b385da12ca37dc0ed0df50cc6010801d06610d9e10183668c4f1b144d7449592d220d2195c1450e35027e24a832a80cf019c04f428b8516189a4cdc69312aa20fa4cbc6ff11c1030604280c0913f2fac44f499387ba117441649919362425236cc64b0db23f923e9c5bd0b451aae19c86aa885f022421747538fa61d4a4bec97f15ee2fb42e54299a1aa0a62241c4830c4d25d613782730fae1f0a455c35708c222ac6658b528b87170c849497195fe42524acc41306211d5e60889c3167d08de104823704e1118e4aa8883124d010e134804304e1011e5f28046877f118c1df8cc48c533bac31443c787ba1d5a14ccffd05310a8e1e385448533404414d82a305322d5c80689439fde3fda0a4c95b0291242e07e8c7691eb0f7411648ef9546315a472c21b05de18e2470c5bb055216aa46bc0e105c5231e2de88b78dfe168a04bcc45134a) (ReplayFast.packedGroup 6 0x42c62382b30556093c42042a1942e2002127c10b188e310c199824f188a303439280dd08b22b3c29b838518fa135c15088a507b200043ae84ad02910a8639282a089af1c9445382a1981a14844f8424f82161b2412782ab0e4a0a8407080d31886311c22c852109ae025461482b1147514864998c3e89af173458683f3076a0eec2a28cdb00ad0e2629985670a51097e33f846b04bd0abe58689c884bf0e2463e86450e9d093e1278c3f181a0a84155810b188e2f243938c430666223c2e6845309a2050412f865508b232ba12fcc43012a0244047857d054e11ac1c48c7d0705093e3ca85210216311c44785cd18860ccc61f89330ffe303415982af05560a840708459049e1734621813b026a017c26b8bd4849f1d74158800117be0d040308409075e19d421486590a460514270824f141e09e413e827704be184415f80928a4330fc4998c0d0e4a27c226bc2a718f10e4e2828bcc804b14cc012852886f31e4c5318886850b17442db424997da2f8c2d4417f820203f40818beb014d04b65008a050fa5042e15782b30556038436b872501a630fc621828502162f2449983f516c624cc392817f172a2e345d1812d0d920374070895b0ffe0abc15582a106f216f426b813b05d212b43eb83ad049208f42768095140d0de63ae82e3000217bc1948521134e13443478a8716121622085c2af05661c940698c43187e24cc1fa80e101be0a140bf8ba3172a22944538b8d140230344048b63174e107c3c48379186631944d4810b004a029c11e833307251b5e3e28a2b05c50e4e3668a06850b034c61f89330e4a0acc1558c4311ae037c070895b10120fd42de87d3050a20541f58b870802029c1c98c44889f222c569804a872724cc392879301a21b5c06f80e1055632243958c470dfe0d5c15780d303761ecc15381350eba0b8c2f78393089d235e36882ab054202542de824902760acc46b87d297631b945d84229929a08a20a6c95b07de214a09ac13502991b5e36b8b0d07e528ae09d8a2a85af0b5c1604c2797da2f7c61e42db8d12217416d460f85e2158c30749039402240c62348659612219240acbed0b52086a067c0cf006620521e4c6e917d60f225a4cb4904b6309c4e68b4096932b444e58b48984f096c2828c52983b14cc5b184889657311404b85050cf926ce10789b2913b22745954be986ae2fa25eac7f5174f2b3c5b18b469727112456287828cfb2d8427f8b44838b0b5c0e244899792122461f451b96d6306a059cc3f0fea2cdc33e40af8cd6000c28d407f80fe02bc0598c54923b0d7c43e491386be105a2d3c2530b4d1e16489891d0f0909b637586e904d91a0e34181b0970f2d8c1134b4b944a12a2550cbc9168214cc62449c596c22aaa0e6cbdf149d05b65078ab5138a2a840b68c0b152905b66058acf1542310c4e2880d16ea0d7c0b689a5156a2d845a5896f0d2207325bacacf065b2d8459f430586ae0c12135c26b04d10736621862d13da07341de832c954303a40738988946b2d5c51a900e820f1ba408345a79542169a5b6cb6118892cf63d2899089bb2fb426e4b1f8d2a2dbc18d4a3d98860d7c51e4b0d8eaa31f257fc04f03592bf613185ce8ca7194c61f47bd989230ac65c87bc94672dd4504c23d0709281e62380f501fe0b7c50086ac93ab1c2455c842c8fcf06bc34787e692eb03240f08e6885ef0bdc623433986723112486c357184d0b4e1698974901727f440547c5841228ca1ecc1db07b1026e04d8c4281d703ac3e2481580222e9a338c0e90ce11b2644786c8812f030c04b469997aa30fa10ac2150d311ef66428c488e4f1c1c63446c191062c7a1eac3d51889011e5b680468d3b281c3de45a192ae282209fca01027d005e007801688f711ec2d0449d86c627521ccc35507310b7640182dc840f127460e40c1840e0302094ca03025108ae501822a8a3720548014457972630fa221c61306be287a215c79715f90d465e48b4083fb18dc22b40818e923122014c081005207f20f2c6c103c900d6299803482d70fbc35a403182d610f42218c490a362b3c6248a8b14fa2a3c665816b16c6270c6228c43150a10f422183630e4e00c45ef8bb3042216f4069890d16761e5421584ad0eba0ca41a08cd915da293c57b814706a110ae3c987f5025a10ac2c1451b8b7a16aa215c423073d00c65c385d118922a2c53e8ccb02d62d8c4e18c4518862a1421e844308560d8c39380d301be086c59d87990a362c8c59e85330d3a17446218031161a32ca34eccdd17722ed466f83290eba287409d89a90d3a002426987d715fe260266fcbb517721744266814503e200241f7451b8e4e034c59d87970f321744621843d0856146c5da87f50012337a28dcc4714760ccc04787f50a3615f257fcaff15e9337e4238c5299bb311c6218a3b011e0ccc2998c7901362eac39d82a70a8a15a466dc141049d33464ad839e91f32fac47c416b81be038437f8c4882171fc43e585f502d6042c1d74c71854e0ec6622834718e20ec2665c095087a10ac66d820f01be038421e844319ba1b1c66589c3188a33446244cdd918e312266dcc491476310a66cc34119ab2f7c52c4cd1887a0d8c1898c4303721d74194839906822f7c2604ccb81be038437f8c489477311c199850a93e715a449982ba8d93303436442f992ba0be241cc583196d)) (q (ReplayFast.packedGroup 6 0x31a40fc407d80fa30fa062c99f12d901f603e80c903c239a203ec00b08ae3adc03e873913761cfc77b85cf1d8a0314606817288af3b0c39b89bb0e7e3bdc46a8456897b271c2a34457818a07b42e7426783921cc2062c639039237e40628c1903c239a20b9c88f0e4d01f675b817313763bdc2d087ff00fa3adc3ff892f181a2274624826680fb01f44cc42678efe303425e861c80fb316c06982cb0c2e1f74360819705c60bac4f2807d04ce1d2462440c5818a080c165861711ca1b040cb82e30182231c62441739d6e1684641845711061c9c0b9863888af115c30b89d288af37e40e484571cd1151e348854682e705cc0e4463988ae39a20b9cc1101a6118430c892516d625546fc86950c5e2b043c887e102e61e540d987c9140d16866228e69192218e42d045cf9d9a13bc50845a186ae27240f080c90b4222ac30b8df905d6072422b8c831d8a1cfc14b8ec10596173c360c1930fb918e66488e6903c203243608c451cd2078406485a1059631c46228e6903c2032400585a10c72324462d8c3e8c733adc76187370e7e032475b8ec311aa0b2c622820f05de18e2638cecd0e720bbc10184ef0e7e3bbc76c8ec50c711b066fc81c908ae320c762873f11aa286c3608eb68c73185c31c890d032631c2611c6e917d6308a62dcc1118b523a64748378995f0cbc3224c919cd207840648ef71376320c61f8c1913651ce6766800b09de1ce2641c00b1d8a1cda5e5c89911362f2a2d0c5a103c239a22d0c00d06b632c44dd80cf1dee1cfc6418caf08c230fc6488c190fe2072476288d5143637e475b85a10c4218ba658ccaf00160d6c00687371d8a32c461f80cf183132c60f08e68995f03240f08e6899071c241ad800d187e39a40f080c919060324005835b001a1cdc76280cf1831320e4dd873f1dee30440678c191d8a235450d8c831d6d324639880c90016003473484571d8a1cdc39f8297019e173c760461d988e0f7430e4c2d934a33525c4c35718852c7e56787009007176c5fa4483893a2bb223fc80312b62c7a217c47f090508561ef842e8027004c10a44ed8fa22912258c9c114e10ffe25883ff13890f1e6588cd486370d5c1e3411b86361f44429811b09d9193e1048b888c7b259c20141a39296068a099c11d0265165e5b78c1b044e06ca23ecc491886311c19983dd19650c066248c431432280431e8cb283970c0423e81ca85d3128c17444838c9e120a226c44d0b2e1122049c3290125195e07f80f5182d17ee1cb81ae891f2d3432b407780ee14ea1e8cc4920d641cc479872109720f4414042198bf6180c84e40a1891e15fa041c08301420f7c10c8b66926b008400c82cb0a8a022c10186548d7724ec35d44e393fe138a32cc0410cb1228e3748ab9149d1dce10785a4823b0474316465f8c92197c2f1422d80260034158822c8dc71854648464b8bc61dcc63d864a818f1184063461d988e11a430e41a9900630b20d3c8a30dc5068e0d581a9034e068c42d89350d75142e62380890a1532361af86130a5132161ac8199071131e638a8a82955b22944ad8aac96fb306c67b8b7c96a715a449782ba81ab0354217461f8482187c140458186d61602278cc9301a21122134c4f104d1284e16f8a2e83873e7462287410e8a070c3db412195b607dc56e81208f231a544b0879089b31a5426c410f88c20d5c5a940f7821e03da406c80d139a1c7a32dca130cb531c661f8c199cfa198c60c4c6991aa182261dca25185d30a611e80a88db7298c36d455b88d620b22a8c5510ab6315257ec0190042015a49bcafd0c4924b6496893718ad27664ec8b748d6f268c35b46c98d92400a54fc9a5153d2bae2d18ad509320cb23a1c5bd092616a23a0c7410e8631ec7d44295934a0a524cccb6f15d5182e131860a8f231ba426ccac10f2105ce622899902e618b426c83eb0bc910d61ee84348ae31edc3a28fa9090e15c21b6c36306d92c2e4fe8b0a86db0db44f44c2198220aaa60cce850bd130161ee8b8297973044189850505550fde4a983f69747124c5b84b9586ae310a598cbdf14022eca01ac03518852bc662389fd09bd2ace5788d1f15dd0f661ac83d8820f03a44b0898d1572041a51dc85d0d4d284676c8eee90e3254c4b48c5690d73a3c748886b10e2315a503c7f1184107fe5b581fe8a273adc277851292532d8c61d4229925208a24dcc663187d1c5e04a82ae8daf3e744198fa90e8226e424389b11ff61dd43bc879d20220a6c554908b213e1c8425c82410afe1c5c84d908720e62d5c80686d71fed27260858c48922b24cc48a411d823a1a8a4d4c6e915720c9a48ac7ff1919235e0d9882f0dc2238a443ca1117951f4e4ab891488f7177423d4325864a1aaa341cc45054e15b460c8682867b0a9c19e81de8adf255c59843798d9a0de20e5c56f03951ed60de87b48f171e64559878a8daf3e3c36b474f97ca257c392cb5f19751b5e3248fe28217042c25084a30eb90c7e13c831e8d9329a48024611876a0eec02b44bf99a612fc29e8cbc8977424c5ae84bb00bd17be27f8b748b6f0504602452196c21d5a21bcc4506ae31c2159c7ff15590aae4048b63167d042e621810b06ae0aac621810b06c631141af8c0d10122dd2155c10b05660aac21b87d289af07dc59f43d98a6626a21a8cc43066619fc63c8350849f2f242998b468217) (ReplayFast.packedGroup 6 0x33a206ac0f301aa08ac62340f38c2e03ca082cecd192103ce624839d01aa03cc0828837188d04166218c45188e04144d18707188631141ab86d1126227245c9878308d611843b08750820b1c1c5f5810507120fa40da82e30dfe12b21c4c37d187d03ce38380f285af0c442b085ca828f26945b08af7028e08ba08bc34d1cd103ce34a80d5188e04fc10d8c451f3a151c079854707d631141ce8c4311563794398893101aa311c368811708ea3fbc32883571f3a04fc86a864d1fb240647c3907f20d639a463290a704c61e043bd876306221d445318cc5094e11f2079cfef07ce0fa406a8c471fb20e74424906b189237e413386531886194486a864d20323e1c83f8931139228941c490a7187e39a40e48739110e1cdc39f8745090e1d643bc84f101e60fd42538de5090a15c45bb403b98860d5c1dd803a81e70bb41608c4306ae118416b80cf01e60b1c5f486ff07e616744de45719bf207244ef857089e30d5c278457184ce221c734834d0fcd11f665c847c8a8f310c62280d5188e086c1ce8c49184e041223ec88703f218242b8410586ae1b4449884171392045c4168635199e0344562875115061d6c08280bf133a268c2fd81b281ab185c06a435d9236248459f40d58a8e11f44d28b6107ba310c22c8ac1139216fc3518c4918860e7442489c911ea0d841ae83dd043626945b085bb184e058c1178af7028e060406a897888fb310c1ce847c8a8f310c1ce8c4508fb0d5c30b89c911e90e76421868f182224c44248715124e222c2a3888d073a334c62383dd0c2e11f22a3cced0a8e31222c3c8730f2e23f435d4547988a1c546218849126230444088b13111a316430b83130a0a33bc62183130a0a1adc11e8acd0002185c10d8357032e064c512898f05c62f2461e8c271572151c405821f0b0e0c5446686410eb61c5a677c389055533b64248931111e1c546078843124d33a617689c90581339e5688c58915316e43f3481191162044589439d956a22a4585419183220e72672c3dd0b762dc2671c5e30fb9212e2dd884a96db0d7c5b6431b88ea0c6a06ac0d50dfe12b40d64881866616ec030447d988e310c22c8c11189216ec29081631102310c56a8ad308fa13fc5504cdf9782021e6238469010e32ea66ecf8f198526c65b089b087f70b7c0d9856105b20fea66dc96d05d5334e6248499188614cc6694cd993fe12c2669c35f043d32462dc8c90823316e427941178232045a665c3970365330e3db87e0822f045c3aa440b988e0ccc2dd840a9977311c19985bb08090c2e04a830a96db0d8c1ab8b6d167d32e64e48ef68a2b2b5428a8bc90bd932c67c38ca5048d28e62e681548bfb256c51c40e981ce03a42fe4caf94022eca540c3dd08b22a02373cecd09de1b9a03cc61300f11e963d284a70f5a2642648ced50bb313bc62545d38bb2174c62a47758cbe310a2bccf911f3a15e47d28fe30fba3ff43ba82870c9a40424d0cc4513420472641c2db014d2f3621e901896bf16ec2d5438989320e220edc1af03b62f3212ccb5f17ca096216bc60505ad31ee30b82f4942b23cc412421f9886312462385bb08b211f2097c9a1142a319a007c00f043e04ba633cac111f12be63e68b0915f103be7c8862a81db03b40778788925724ac62243c197c20f025b4cc0716be2da219dc1ad05620cea2b5c56b18cd1a063408c430ca231122cfc59f188531c64ee8c5b0e8d31a662181b1054e00ea3ecc263183239aa01dc46100750c261998361061109e662481ad0fb204ec229424b84f2092a39ace7d0e691f8651f87e118b731ec7d243a983be330c1d441cd98ce1bac0e64bc1819e06b257ec6290dad2b6662183b5195d2ab63838bc6945719e41b84a1192b61fc41cf42b585e6256c15a4a0b8c2a12642944393939a0e4c18941d9828a31242dd81d8936b312424884d0936313fc5d645e998fa0dc2131c2630bd2266c5e0860a85eb037417a82b48db31b647fb4975987a31224b6c35706c627a2495cab50265233662383330b762332492cbed0bba2bda481c8d9073d22762ea85db137900ee01d83f2913313cc62584ee90c737e44ef81d28acf2d8c2b38b46879b1b7c1e6482b94c2218c4364807900e20aa2fec5e1126617f232ec65d166d221e39c8a1a90672b0405f48158c1616523fcc3e7143a21ea267c4d31972133a3f3cecd09de3b5413241c9839217a44cd8bc114cd1cd61338e85133630647358a668b6730fc73486630b6505ce39a817283f3194c39c8737143607e2149c7cb15ea2c0c0af816513020a4a3f0cfc113611f767e089b48e8f3f043a347c59f7e26d23a0c8330e811ede4198faa8f231edc3a0455d9dda15723bfc9751d851d3e4ba8ec4801725d400540c981923b0a39cc0c91d89194e064800a8c47194c31146258ca618921a6c6531d81098e131834c8e63098c39841c983920d320d4c88b03511c663fc8aac87130d641c441ef913622640f746c18e321f9a338c7f1129624ac49344ed95b213b2258cad10961031e1ab80c68c73007c57e4205840a28aa244cbdf10290d6e5078902819f0d6c06743658a661222075c0ef01d5085624987c481b3039c33840d781ae0852017c0d906ca068401741a79416069a2e7cab9110d1686604874e812f039c04b454795722b3454a4457847a00920b9c73702e507e630481f882e7))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae635c8616842b0f7410a46b9988a334c6218c3f1686142e62388f506c627a21efcc49188e0e72198cc4707be142a02bc35f187e312462383330a6611645d484910fea31145b58453028a0cc42e687bd040626ac5d5857d00ae06ec2b486950bee1ae43e7887e8e1f1f545b7869512c20dca0a7cc3f0f962164577814f0d711a763d0869c8b871cc43ec44eb8e9e286a134c4eb04d112de84985c3096e2eaa184c3091885148e3878b0a80132f6c00443538a4606cc4ce83528e5b0ccc62446f3988e17b42dd80ae8db3106c09046b7853626fc3b28b590ef241cc3d0908721421ada2dac9bf214e1bca0e2c5b5038911964df909f0e421d945ac877920e617ac843846489572ff42554403a0d617ec44a85f90536329400c80350b2a178c2014219957227f45fd400b8432002a339c5e3213e3f8c5d282888cb3259455e8b688c77429c390432d93860cb231bcc2718910f2650683c88aaf16ec45b451d8b7612845364289871a0a2428e43e389522d2c0cb83e3109631222aac9890ce5048e09180b289572a6c49f863a88d3131c36b44078aaa21f2201cc810db22d621e9cad7090200d2114c3d30eb505561e98c70819f0a7c25540af92de32ca007c00f136500d6835872c801f00d400780af0456222c608880a815f003c61f8c110e461f92046c5bb02a9021e62485bb14e501ae7f1808721264254288806a806b00d461f406b899e1de47fb8547053626fc3d08087064242541408b0904ba02bc32c4035801e3124035803509322d0c25084a31886033c6224035811a00d4035800f0332311c6248b890e46223c607892f0ffe042c30b83dd0436262c2ab852b009a183c23788c2806b01ac0078035188902360358bdf111e003c6078a0f159e2ecc2d087ff0452123c31b81bf177631246238c430666086c5a18c4502162ae45c483dd020e185c10f804d1316101c29e847314d2249c1a08cd4806b283c6238c490b76310c1998469156a2d0c24c853309aa300c1af803514e6023420189671859033e0678c470552337a3b8c9a518cd157e8358c491fee151c14d855f137e41cc3d08b59064240141208a6f0e6f09745ae8ae68d6f0c8435b451d84ba0902043c4cf1fee1de42a38086887f072473440878f3a0a6c28e406b9892311c03c800f188e0f7422e8c490b761ffc6088c4304360ccc0d4808700d610fc62287370c2e1caa39bc0cf188510fe6218b6113862a845bf8a7280d70d8c21f8b6d13ca2d0403581628e5b41cc2af45fb8eb222543bc85fa8de70c8484f86b78d6e09021bbcac111ba0dda35bc72104b9157e8358c490abe23cc390825d048212e4342c7a10afe0fb483f465996b21c8483988f28ca741cc2af46039f0e1e42240d00d0901136e30184da8c471bcc84e45eb8bd61e7a2d7c5eb211915fe554879e8abf2aa484645479ffa404a267cffb0ee10f0e3298736864343543d44289a1aa1cb212ed0d50b5d002e190877f03c23a14305899b1d7e0a5c3048c61147e3fec808829b1552422c76a8c4b1f1e3e942f18fe31fee40345ab9073210e42841c6857f00161cdc39f8791090e1d643bc87a1097209741e190fe84bb09743108288892f1adc0d741db8a0a076a242ca5d105506a64408c46820f0fa446640e792b606a2061c0c301ce041a1ecc49107b10f5638887fc85d30ba462443a1899e31221a6c33b0c45081624b8204819f003406740d9938e0362031c62100c50cee131834c833b279419d40cd8922157c424400f8c2e003a054cac11935003e61f800f188602a41f383e918922f0425184ad189102a60078c4306ae105a007c91d045631246228ac1134a310c230800f094612844b680cd0a8e1214006803313d628141e683a1144a1a12007c91d188a31244ae8a05158226941e68979188611841ea822b10e614cc0548c43189214cc1f38461188a2d8404b87ff125e2ce45908c970d2e067417181b9001e0a440a28cd90cb22822054c0a903720b8c4f583a1033921ce48e8c45189208ac04b87ff10e606e459582911792336411e82e890e724746228c4912ba281456089a5079a25e41f383e91886118411580cd05c600cc4f583a1144a1a12054c22b012e14146228b6115821ffc49785a1052213fc66c89a1054a20ec11e81b3015219143e08147008227dc5eb86b910e631fa4bcc96d18852576624891d027e086c621822b012e141462289a516c22b041ea8c3d184e326c0a386df02ea0d8c20b4175823a05d40d943d5923a04fc4f08c48874331145b0869707421a841ea84ff13f6332a493c21b05da289460f402b80060cdc5118bc90055096655f8c0912ba096248ecc490c3a310a48dcb6310122d1a47ec0411851232e22c83dd11ea296c18247a7953a31e20e5c5db03951e9659e87a70f4922ae1ee8b5e8ffb1ff455748498a662472421c9c31886321462248118f96281a3eec4a319591d865b18ac88eb71f1462d87dc8e2f178c00c85f88d7731242de827f066d0e7630b839c8cbf232c57f459f9f223e9432f427f989216f46154229911e08a2011cee304fe3b82010c0230042167a325c0f501f61a0200dc10102061a0200cc0190036167a320cf8719b9103e537840e8bf70a6c255d0d50955151e23082e30909045e08b8ed489e33044405448592da309223ec2e304290e762498ce48713192c7f140f38436) (q (ReplayFast.packedGroup 6 0x35e50f83dd01ae0d84425413d816a1712093d06b0eb21de47cd8f871f1e3e9462489e120fe13bc7668eb707e208a414c84031fca192c43783d481b330fc7348663102900be01784a70f4a26443668aa30ea100be4b887a51322104c551802e803f2b3c00f402f93ea2ac4352401f9892311400f802f01b21a34606880916d6015c500813d114e22941d784ff0402267c6218bcf0d3e049c37d8631049e241c488825e827b00bc00f8809188a2dac13f801f027a242411c413d803e2424622802f003e202460685ed12960be402b8917187e19e45a68b4f0d861eb41b4813d18ad09fe60d8c3e847300bc00f880900ae245c61f8cd70cf22c8c1d986c2827b2ed465740a58bda13b455585ef1662061c3638bb5177223bc336402f805e007c6068809189e30fa017c02f188a007c5b5895b0e0e04f46068727187d00be5678239003e2024622802f0f7227044e383af181a17b45b580a5187d08e64ad801e8423185c11040a58d96178416e87d11032214a017cc43159e311402b801f191e03741af861b08e22804624853305de080c2de802f189206840cf821108f900be16082c3059a08e417f8491004220c429480250f7a134c2a883290462175c5bd8071014a00bc19b4239988a2dac11c8aab134a2f7c3e58ac10a9100be01781ac84232dac11c8aab134a2f7c3e58ac10a910816500869516de26945ef85f50db606ca0e9c6c7082902865b7884c807b186c0d080e1086500860cf8204803f185c0e99019188a02845b590a720d631246f287311d6e03242e18ef702e6235430486030a163f6424380571d7e39f461f8e690cc61fd430588990c8208444ef801f1fc6088475b85c31d7e198c73e860b11321cc4064817311aa18243018487188a1c3c0108c450d2a31243208f871886198c8358f9b1d6e1c3c2fa86e707e2080c7f18221026227bc5ec85dc80433b346fc84ef0a71007e7cd8f871f1e3e9462187f5188a2dac1f885e312c23ec47d980210032321c57083cb10c2007c0a08501007908861f686ef0a8e0a6c7f7864d099e1bb45ac86f120e61de42294211987e311425e84ed13d227041bb41d3988a26bc02b40a180ae02844d78c44818b41fc8358c491fde193426782208143028406e89df1bca3bdc2858fd900ae310c7c381711cd230fc06e8df9018a208c62240c59d9a13bc0e940a1818a05c42858fd91cfa379430d8211040639a43058ef71d6e30fc33186e709de170c75f8ecd1daa312c7c88f9b1f4a1dd47f18731019223543048641018a2b3c83f901920d631240b98603090e015c62282ef0aea11dc15d81a10a4e0b0c1668a0118863e1c2388fef0c9a26945ef8147099e3fdc44a82350ef20a7c5ac86ed137e41cc37887a111e6028211acf9b188a04c436d8680814341fc30d906b18921ccc1c684b90c3e028417184c708f218d2108c0c5159e332462240c59bca3bdc2858fd900ae03146fc89df046a3b342778c3f1cd2310c7c381d3a0321fd4622869516d619347f78c491d6e39f40e983df1902170c75f8ed518963e447cd8fa50eea198c1088fe50dde2d6439880c911aa18243208547053641ac83985af11e60fb40b98603090e1d943bc857f0a66124462286ed055a1bd484d838d0972187c26d827f0bea27ba11ac0c512923112062cc490922186c11a80c5187d08d610182ff05de15d423b82bb0342149c28b82c3059a310c2388831136a0ca40d680a516f608d411884d2818b31145b58057097a190c0d38ac109fe03140d745399cfa32c2285c61700ae31144d7850b0a7203740b8cacf188a13b45ef814702e21c0c3c445399886311434a88ca8a17312410a440d93f2104a158c6950bea100201bc45906be186c62485cd0a661244199802514e606840cf8037011e0ac420644d985e627ca25ac70712b612d226ac617143d12d636f879309b1103e4ef824687e33e6c75b859f13721b9a1efc595132a18921eac6e702610ab67cd8c450de2079c80190051632103a108cf87048d015e02b85eb0422312462282ad0c2e270c3cf42ad988e185c3ec8557188507de34983d482571fc445288a71a1a247c319812503ed015e622805716d631246238c43066617ac2e68c3f0fea0ab44e18c0b158e0fc40fa853916fe2f245c88b9f03ee050409d84d5036e04ac22c89e5175615f4047863d14a50ab630b8c43187e31143fa8b6b07be142c38580dd0d2a17d40b842218dda1de45ac86f10f4241cc3998a1482e3311434a8acf16d613b45ef89a515821e2435087a302e2160a02bc61b188608846248c430a66311c1998057055a2f7c62289a5141e2ad45b789c3159e051c09942ad988a2dbc156845906be28644d589a517be231452c8acf0cfe31cc5768835096917ae35c8c89188e1ae42f5820f18921f6606f80e10e5517ae2f58c890d7117ae62186b90e16311c62485cd01be038422c83dd0dfe32ec04a8c4505422dc4276878888a717ac37a85af10510886623845901c2037c62483330b9a14cc1af822108a604ec1588cb28d73185c6238c430d7231146188c49041e1e7c2ab47cf988e30c42e6855718221ea23cfcc3f0fea31145b5879f18911ea61ee8aea8f3f083c62385cd188a30141ee884102fa2fb45758ad5151a051c4d2892a8aaf311c19988f508b20f741b083310aad1dfe1af88f48e9f312424c83dd1929) (ReplayFast.packedGroup 6 0x41cc34e88f3210e1bc44129003200a2c6484d8a6f16b9021e1b18c43188e0ccc10485bd07ba11645d58a7d1522026c0d4873b0a8a06c42b4814104a100ae00f90a71d6e37942e18ebf0e62032446a87e707860a3461f800704b200ac11a8ef7188631241f68f871f1e1edc28c875b1f3a19343a080570ca2302c3fa866309de3b348358e7d047208543738fef1fb239a43598579112a3f8c37786ed053e12042bf90730b5e0f445678b63049e02746fc89df051d00ae61f8007141e1fd45678bdf16c607d45b18a9d04121fd45488031150a2f1c637839f05e633844f985f507ea237a004c4a7097615a41fa4007a032082462485bd187e1fd43318eb71bca170c75f8731019223543f383c3051a1d042778ecd214e41ac00f8e7d18863e1c32883571f1e1edc02b8007003e3adc6f285c31d7e1cc406488d50fce0f0c14687411f0e3e3c3db80571886194480c8209189216f461f87f50cc613bc76690a720d639f450080990926177410a87bd1fb233740048eb71bca170c75f8731019223543f38f871892026410a8fd919ba007c1e1828d0e823e3c3db80571886406461f86631d9a429c8358e7d0056007c61f812b181a28043fa8acf0e0e2e9c4d289d9091e1b2c5a783c6805714647f18221159e1acc20f809d1bf2277c2898e6880133bdc11c86e71cd218ac2f18fe304422f7c5b186b3055a0bbc06e807113e600ac1584007988e3f6c50f8215107a23d41ee833308b233746fc81ef20fe2b14239846f197206a47f78331099e277c5678b6300121b9c5d787791cd218ac2c885d5055a178c04380af11421bb47f1853d0a86093c15f854715ae2e845fc8007137e32f43d08229028a2fbc364409d8bba3124249820900e2166435d40999d6e37942e18ebf0e62032446a87e71f0e3e3c3db801f1886194461f86631cfa027400f8c3f014a026204ecef704721b9c31585e3013a310c1ab8f8709de3b3475b8fe31fca3f6450f82ad1cd102763ad906b2032007c75b8de50b863afc39880c911aa1f9c1e1828d0e823e1c7c787b700ae19343b2877920fe310c1ab8651187e198c2778ecd214e312473e89e3053626fc3d0809d20fe41ac80c801f1d6e37942e18ebf0e62032446a87e707860a343a08f871f1e1edc02b864d0eca1de44f1829b137e1e845b18bdf159e28046218209189230fc33184ef1d9a429c73e8aab014a3bdc7f78ff716b241cc4799087104a426c849850f160e143428881e70a0e269410485bd107a11cc23786db174218e45ae41e79fb203140f38b6307021f5c3fa82ef0ad6000c10241e7855a39a204ecf9d01323bdc11c86e71fde1acc7fb8b59018a41cc7ec88f3210e287c4128df90c46277c0f38e6881332d8c567907f1402193400f8c4306ae3e1c80c8c3f0fea37943988eb70192170c46a83c31d7e1f9c14690a720d630344998707139223d47f78fd90dae424c84a809d160e256c39383f5073e2e3416f86cd192602620f2cde50c1639a2052cbdf159e051c2768b6314021fd460689330e0e0be409589d90c6619c40f280a5139d0ab66f28df9081d09fe12784d084b3302c3fa8b6b13862ad4563852309ad08e66f2860b1cd108d660687190e4e229c2784229a0d631245ac907311e6421c41286230de2329412386ec83df37944314155953a1c244b08bc7073d04f68358c49188e3f643208fe3099e3fdc3bc8547053600d44df8b590f42400c8028b19064229dc39b824080af27746388651136d007e30b8c43188a007c41b8056824f22142fd401f988a015c00f813d189230fc3318e690b7a41ac1078ef71bca27847f78b6f134a049c3a784991fb204b4244865b203208a2093cde5027a3bdc62280570c9a007c73489a5024e196c80c4127a14e3fbc7cd87311d6e03242e188d50c123afc7668ed509de312c56f81730c06055473e860b024d04f6404813d1885052616483eb0b5504f66228057027a05240948c49093216f41008b6b189214cc3ea8beb134a204c28289290a0626d41d0823d028a33640f78584829304f400f8c490b7a311402b8c8f094a41fc83590190c9a3fbc6f287311d6e03242e188d507863afc3f3828d0c0601e47ec84870eb21de47668ed509de30fc3318e7d1cd2182c2ca86290c82225414d89bf0f42269424c82090b4a2fb426086130b560fa41f385db025a16741af8f9b1f0e3e3c7d289c9143a009411e84b10bc20524472847105860b341e784c70ce508a67c3907f0c9a1cc475b80c90b8623541e18ebf0fce0a3430184870eb21de47668ed509de39f430585950c52190444a829b137e1e8462289a507e21b9c7f18ff716b241cc47990870512426c31190930de2219411a86ec827b310c62289990279080666488130a0904f630b8c45003e015c6478de5214e08a45ff813d18ba2464100413da0323e6c75b85c31d7e1cc406488d50fce3b3476a84ef18962b7c1e1828d0c0631140aa8fef04b22dac3268e7d024e182c735869512b630d404b8ac10fee16c4436813c84533fbc624801f188a015c64789e120fe37943988eb70192170c46a83c31d7e1f9c14686031d9a3b5410484ef2032429c32685bd20d63e6c73e8c3f1cd2198c3058f870b2a318431481551f1e1d647d289c912b6146c1148c310f5108a67ec8641053217ec38b8fe28403311434a8097158211fc2e282d50f1d))) (q (ReplayFast.packedGroup 6 0x164c06e84750b02083c5ef853308be11540128c8d00ae0cbc1bf856300e200b45fa82ef01b209c409a87d70362291402940d78fde2cb44d183c080a70d6402983bb0989030e4b087d517c22d8c3fa8bf7060e15ca00cd07f20d6312484d86230bf21bc400c83bb154e1bb201ace691d6e39f47c382ac80571fd44b08b6302fe25ac1cf8bc70ede2362003cc49000e110401580350dd225846218007041e312400f87d517d6035c61f802f0fea030c3848ab913aa2e1c36e858316f213045598acd104d035e83f801f188619446f287311d6e03242e180d71dee05cc46a86091f0e1e44015803512923e7463089dd0dd2258473e81ef000e429c8358ebf188e3f643268a3f0eca04f43848ab913aa242c36e84a70292219c44c85191fc6278c143879d0642090412e8721213e26fc14f8fef1fed04f683f801f188619446f287311d6e03242e180d71dee05cc46a86091f0e1e44015803512923e7463089dd1cfa07bc00390a71d7e406461f8663113204f20a4c2190b0504f67f78519027900d6621801f00ca00d2095d07f20062c6432688c90abd049e3be8596806b00d43fa8c3e806b00ac5b18c47006a30fc09389610055049e57088c10432055201acde50e623adc06485c301ae3bdc0b988d50c123e1c3c88fd9090e311c326801f1886001c107802b189216f4853906b1d7e39f480c835708ea03747f78c6b0eb21de461f8e690cc61fd4305889919ba225414d803516b23fdc7f1851916d62df40938493049204aa093cfef0c9a41fc6648beb024d046e16689bc81af00ac003801f1886035c383895518920f7408d8149192620f20a4cb6312aa20242de82090882058c44f411b92aa083c6088c4906662d8c61f891511362f2c5a481b50e022f24174887881af00ac6238129000e312422081851892001c0158441188e046c00f8c49000e16f401589551886311c220812904022024460883f0d2e11d40a48fef1fb237943988eb70192170c46a83c31f0e1cfc3288f9d0e8a121c83f864d214e41ac80c80d7031506165b1895510121f544298beb0f561ba45fb87070b421e2c5938505184615cc0c288f111ee24b462b8bff13e1046e4fe8beb16c604a44aa880917ee13c405585050235062e52585fa82930d5c25385f907760d1c4d38c9915aa052206bc4ef1d6e37942e18ebf0e62032446a8e7d04ca079427989b8819f236c08d82d5014d00ae624800716c6007c0158c3f0fea02961048c43005e0ccc2de841111560f741ab84590fb2176c2ea8ad508a2314c2378bc90cfe0ee45d085b70c2100be1ab87d911e900ae75b8de50b863afc39880c911aa1f9c1e1828d09de3b3476a802f005618a43a08f871f1e1edc638801f188619444ef8df91892001c22090a720d639f46238fd90c9a1f843b28fef112a0a1c067906b0c9a1d947f78895050e3e1c7c78c4320fe256c383890b01ae40646478ab90c92207c7f184a70149035e3b2907f0bf60a642538fe3096a1462067cef7190230fc734862b0cc6091c2f18fe50dde1bb41e940a59fee033a017c01f188600bc0328c46805f007c62180651bca1cc475b80c90b8623541e18ebf0fce0a347c387911fb2121c06b89fd0c9a31240038441187e1fd400f8c430ca22d8c83f8ecd1daa082427790a720d63fbc3ac82ef01ba27cc05286291f1e337444a828703163bdc640862b0bc63f8c7fb829f006a26fc24087a10dda0c84359824104ba1c8484f8b050d2a1c245fe8c070fee00ba0c5d06b1bca1cc475b80c90b8623541e18ebf0fce0a347c38791090e19347f7875919ba225414389fd0fea3124003844116c641fc8538c8f0a323f8c7fb829f137e1e84190824104ba1c8484f9093212a2c1c4ad80ab073d035e3268c49000e110461f87f51bca1cc475b80c90b8623541e18ebf0fce0a347c38791003e310c3288b6320fe3b3476a84ef214e41ac80c80d71fb23fbc24387590c5e11ac05286291f1e33742fd8299212642547f18b070bc618ac6408ef7155a3342032c0dd1501015e606870700c9001e624818b000e08546234007800e015c60582cf03ce2b7440541e7800e30fc02b87f518162d8c5ea848f175a25044ed8bb503cd062e02b800718162b3c58f87ab071e2a645f18b630faa2bd40c58c49187e1fd45ea8bad091e2f2404381e7969e1fd46058b6312c61f545078be3059e0e4c40c8853129e234c17d841314a902e6013827880af001c277801f1d6e37942e18ebf0e62032446a8e7d187e198c02b801f08ea001c06e8c3f17c6310c1ab831b160204ac62340579bf225240f789df03da13cc77b826511321cc475b80c90b863bdc0b981c31f3a2b7c02b86632032429c8358c491cfa3e1c28c8f8f0eb602e410a8c471fb239a47f1842f0d66084205ccc4306ae25843fa866320322f8c853906b18923adc73e907f159e2d8c16d896b170e326405c866b0d2e269c7f78759112a1de414d8e69137e10bc3d086b311422d6483988f3210e209484d86230bf21bc41dd86ed068e3f6c5628a010cad04ae4b087f516c60b6c4b58b870f02305a036c06d09f1001e75b8de50b863afc7668ed509de001c314802a81b30b8c5ca8ca2814b39f406c402b9bca24da003cc3f000e310c0158c4918161fd45678b6303ea093c043409d86c62c441c58c7d084d02668358c49099e1bb43bc83ab0f42) (q (ReplayFast.packedGroup 6 0x41ac6f287311d6e007c0648c3f1cd20fd41318ebf11aa3e1c39f8745090e13bc02984a70bf628fc63087e704ca2fac374834d1bf2017423a8c6b014e1f34471814b02ca054c3378b15074d014e38380531559002677b8007188a312462180bd214e083c00c86190ca2277c7ce8de50e623adc0648e6904c623540b986090e8a002480c802f06ae3f642438fef006e37e41a68f8718c213bc51f8c4b0a3201aa01bc03707f100266228c430ca23e746f287311d6e032477b8e6904c605cc3a288d50c123afc61f8007189202f4853820f013e006430c85bd13be41fc835835715123fbc3268f8718c227743ac8009188a310c61f8007189202f400c861916c61fd405240099fb228fc44a828709de0bb40aa8709153a2f1c2538009027a0fd20aac79d0642090412e8721213e26fc14f8ff71fc614646258ed5069a3b346fc878307f207745db413d8b4610f44f940098e122a745e38008813f31240038c451886006461f8c470c32083c017833306ae11641ee833114fe1f6465d851d118e289404a8bbf06ea17a2035d06b099e1de483f809e803331240038c45188618644ef907f20d637943988eb701922e3c5cd8b9d172e01ac6058c0117f230346fc90191dee10fc1ab80bd041e05cc46a90a70c1204f4734834d00321c2c4f388f5059a0b0c7f78fd90c9a13bc0988c4b088a11bc23984c71f0e1b5a00ccdf91bca3adc4ef8e69069a30fc77b87310192001c21f88d50c12311462186511f3a05cc3a28c49017a429c1ab901920fe41ac3268f8718c227747f7875909de1de462585191f1e1d6c44a829b137e1e840988019188631141ab8b6312c2308c4858ca1014e2f1c6498b5080333b343128c8100321acc7ec88a1066623d441e8b5901be038456290730dfe236484388f3095a20943ae909b068225c40158a590356104a09ecc490c32083c6058357172e2e745cd8b8f0b7a311c199845911ea20f461f83dd06620184204840501c6038456280950dfe200405782ed095a1d7400083250682096c47c88c514b2293c53586eb063e06c400181b318c62a1a098c59b095a04c209ac357066623d441e80df01c22b1437f8783095a0d043ae413197e60fa43ae8b4a818b081c3ae889081331bbc37680990a8e2b5c4df409f9fc6027a00cd06b1fde1d643bc907f112a0a6c4df87a11f3a3114624812b19023f8c7fb8b59018a41cc098908711e63ec43258019104904ae2ae851881d70fd40d940138552004c46340bd8c2a02f206bcbc3149d03461678acf17c225045428a9113b60c4c52a83270cae28a4075829c818732640ee849c817b1264642406b981a302c107835705ea00de6368ca2800f001c30b40358d8603441dd8c7d07e500ae25383f51276251c4c8401f81920f0a005d07f20d63124320806a800f007c003800b006a31246218333006e00ac05cc4590661027e7fb812b13c61ada01ac00b000e312401a820f07c9022606e8475091500d600380351892126202bc2030b9a020c044824b054d00d600f8007006a002a024c6df085900d661f820306d631242e68c43147a0ccc2998459146e13443fa8a73037618e42b4832b17be2cdc4ce8b07159e2a1a015cc49013e310c51e83d90a6602e2005cc49001600ac220402d8ede0c542e4402b9892001c6238c3f0b7a1264107812d091200ac621800b000e31247f78c470c9a3f646f287311d6e03242e188d5003e30fc2de8499041e02f4096848901ae3bdc30481731d7e198c73e83e907ce28742998c8d1cd2182c44c8741090e1d64328836b0a561fd483f89df20d63b3437384ef0b3a030c7c88df9198607ec44a85e3050e3f8c7fb829f137e1e84016856306d61c2c38482b9009209844c280d8805b00d4376848120e623cc84382892136188c84990950de22c240168bcd00ae1002015cb630fea25843ea88c1005605fc5708c17073e214c5518aa515860de447b83ee81b311bc22440d7901227244ad82db0e0e2e1c053836b178e324c1df8c4281870fa43fc402d9f3a41fc8358c491bca3e1c35986ed090241cc84388f30512426c3119093212a1804147400b803e001c0058c4318920f640cf81a108f9002e5678007188e002c0d389610dd21f5461f80d701862d8c53186cd0f260f041b9885317ee268c1c781af0c1a17fc40b87550ede1fca005c4ef1d6e37942e18ebf1d9a3b540168cb9189630fc3318e7d04721b9c7c88fef0e163f646238f8716c618ac3fa87751fc63fdc06c8c4714022f7c6378fef005a32e461f864d20d640645ac9073026a03d41028f9d1cd2002a09acc4714022f7c6378fef187e00b43858cb9166e0e7c4b4895319c217d47348583014e002c33c83f51f3a1a9c4a38ac1081a30b206cca9d0062302c343402d800e007c6218359187e1fd45b18eb71bca170c75f8ecd1daa080c2778bdf188e280432686631fb241ac73e8fef18de00b4383895b073e0364556402d9dee39a409a823918961b9c7ce85190d663f8c37786ed090241cc00587090156015c1cf8423014d002e00f8c430ca23e1c2778ecd187e277c623864d20fe198c7ec800720d6312475b8e7d1bca40640168df9001504d65ef8a01134a1b6c4198205073e1dac02b40d999260efa02bc3f509b20b6a029cc93198900b6623801f198e2fcc1f48a1d10f6310c24c836b198e2fcc1f48a1d0a56) (ReplayFast.packedGroup 6 0x7e6238009000e312462183330926116465f8331011e31141ab8c49066617342b687bd144606c400c813b00b6067200ccc45067a06c2004c6170011002e25184ac801300c4624800b0e0e30fc0038c45188624cc10d802b003219347f78c65214e0fd41ab90191bca1cc475b80c91cd2098c46a8ebf0ca241fc7ce906b003e00bc7ec8035188a31240058707187e001c62180091266086c0158019005e3f6408580310c9a3fbc2778c65214e0fd41ab90191bca1cc475b80c91cd2098c46a865113be41fc7ce906b003e255c159805311a2129c7c3873f0e8a121c2fd8a3f18c209941a68df908ea31ac0bf8b630f56281c347856e806b1f9c14681c3090e3e1c6308a3f0bf6129c2fc8793006900c66248c451886086c0158019005e311a005cc45188600ac1ab9019003231240038de50e623adc0648e6904c62354004865113be3e7477b8037017a083c01781730c1237e48538fd91fde1d141a6848709de312c28c800a80573fbc015864d188a310c3288f9d1bca1cc475b80c91cd2098c46a801f001231240038f870e7e1d1475f8c3f0e12015c55c8b0b139a272c2b787e718c227743ac8ecd1daa13bc3d9893307ea129c018835718ca429c4fe8a9d0ffe086c2d080190b7a277c83f906b05da021c61f8ab90e122c2c018835713fa16f422c83dd0822177c22885d50bb6029c23781bd00d60ee45d08610810f3f6451f8895050e1e74190828104ba1c8484f89bf053e3fdc7f185190c5218946fc8475010e2f9c1f48425144a0b0416682c3011a31145f6889d014e0fcc1d88c7d134e2d8c0a7408d8b5201c40a88ad509461bfc15384370672123c2b38cad032a269c5a7875f061a2602043c9fd0b4230fc3ff8163184e123c053810316c6256c48d87cb140e32845a7877b0ec6068c39e402b80ae30fc6248c451886002410d80190b7a311c199835708b20f742088cbf035217542ed809500560ee41db82a7174216da02bcab91fde1c2400c8c49000e31146218de50e623adc0648e6904c6235475f8c3f001216f4328907f1f3a41ac77b80bd041e05cc30490a70e8a015c54e89fd0c9a2c2c5e38f870062318435f89dd0ad20b34161875907ea129c27787f50952064c0cb82e30e92058c613889d014e21dc0358fd9147e2254143879d06420a0412e8721213e26fc14f8ff71fc6146462588991daa0a0c766805d08ea030a035c33308b202740524057988a310c0038c490032311c199820f06ae11641ee87d90822102422886bf015a11bc23982cd05860afc5c5404d832e013a00ccde520fe277c62180091cd230fc6248007188a00640f68ecd09de3e747c38eb704c63afc39880c911aa1f9c630804d00ae1ffc49987070c9a16845ef8fef159e319424790a707ea28041ab90191daa007c39f906b021623d47ec806b17ce0fa42cd8a25095a0b8c656804f18fa17e436186d70f261e5c31480a70c4a10a46fc8b4f0ece1d7c60a406b8e0e30fc49983f5188a0d5c80c8de51cd2098c75f8ed50e62032446a801f0e7e277c651855b1bf22ab431284a715f9015e6228357203219447ce87311d6e032413188d5003e3e1c39f874513ba3afc76a906b188e3f6c6698a1f11ea28fc8538fef1bf232e4312812b19023f8c3598098809b006461f8c4518861ffc383800912662b3c0268a01153a1ecc1fa8bdf15721a1c4e789cd13960ebc0e987bb062501361ab8007189207b4176821b0b7a311c199845907ba32fc0d4809500560ee41db82a70b6e05442ea85db174100ae3ff835107e629f463e8382803337943988eb7019239a413188d5003e3e1c39f80091886277c83f8c45000e41ac6248ef7017a083c30490a7003240641ab80371bf20a0c1a68fef17be13bc0988c4b00ae2804326806b0c9a311462186511f3a3e1c6f287311d6e0324734826311aa182463089df069a13bc62585190f8a3fbc1ab9019003e1cfc3a289dd000e312405e90a7187e002483f906b0e16037c07086ff095a1d74194834109c229943338a5d14c600ac80c8fef0c9a225414d8c45017a429c75b8459026a0234373808f0d662d74026402b9fb21b5c01589690e4901ae35f88f50c6a0b341618fd908de11cc2344057988a0d5c62480bd187e16f4623833308b223d419880e10dfe02bc5ea404d9142119200ccc45188619447ce8de50e623adc0648e6904c6235400f8f870e7e1d1477b860918c227740038c49017a429c1078acf1d7e30fc004907f20d61c2427782ed1fde2f7c5078ab90262006454e8bc70c9a2c2c43b875900621afc25489f3059a0b0c1fa80a7094e013454e8a0f0dd20342026cecd1daa312c28c87c5112a0a1c3ce806b032e0d5c176820f06661164228846f08e60c8c02685d504fa09bc37f82710dd6015c0ea81d701ad01ae7ec8fe31fee0a7c4df909f104a426c843907309021bb435986e70506017423a8b630f960774241401986ae083c0038c49017a16f4623833308b20cc465f8019188e1164624833306620d5c10780070062021c35f8c3b08a20b0c250846f08e6013415f401980d60cc42de80e10dfe12b4057875d168200041a0801880d71afc3fa8c3b047e2d04250896f099900662e7825a8013027c6248c451886186400c8007001230443268fef041e00bc7ec835720322464490890f0216340c38380bd214e19444ef907f1f3a)))) (q (q (ReplayFast.packedGroup 6 0x52632686871f0e270c66e8f9d112a23b4143857b0291045e21f811682bb311c52f805f145d05664df8ff702722d6409588450482426c0984155905e06cc3e488e281d724f405c80ea82a704ac098824082a31de4630813c829f1e742da414b98c228fc44a82870f3a04bc120825d027226fc14d829f20323fdc608857b1dee095209eca3f027905267fb879d053e16d209ec79d02072254097829b048226fc09c825c80b7016c4f0408f8cf2023a00ac0fd02060862008c011002a1b5209dd0a10c7504e684f863a826b41cc37a4131a14e1632097d0a7064104ae853872882432774267411b8e8e133a085c33b052d03ce2dc829681bf178c7f240439106010a030c50500c1036e3ca8148805b1da401640d9964e076a043cbeb010d035e5ef84dc80cb185c03240d199121f62062cb4f095502c605883228187088c11289e509a902764fe8c6a80e3177410d8bd900e2311415382ef01ba166423a8357057602741a48243046e139402c815b0c7d02e644488e711d5015620d8c4509fe0152056c35708aa0362054c0df0459015662289ad133e0152052c7f508361b64319409f94661ab204ec0711969015620d8054811f1a24047409b8cea1fb204cc85b10be1972047c7950df228ea046c6d1199901ae5b18bdf0f9601ac576401f96b21bdc00f40879106239c3e687d2806f311c209803680d7106c4d188b280bf05e40b784e080ab10640d7404f959e051a021cbeb0faa255446b4037856e1aa200fc6ef1469002e4a18546800f2ae440f4003987e083c001800718922782004c3e707d2289463d40078c2e007c0018c490b7a002425e800715aa141403585a4800f002c00f80571892000c0048ac1134a01541f580070b421c1c3ff8b6100be13745eb8043000601541f48c43189216f40048007003e00dc005805707d6017c5f685a50946279437f8ac1134a0f341f38c8f16c2036c027810312b61a54408404f88e2017c5f68b5505fa054456089a5079a2d8416f81b305ae295c002897f0dd61dec0d883fd030209ac13787e90d42013c13b81cb08ea0a9c0eb82bf089207cc4c240438086021c08185fd0f321e5c0068981108e2bcc2f8848f10ea1ad43e389d10cfa1b1c37287851001021e02b805f17ae2b044d283cd16c20b7c0d98a57010e1684560870715f626042fe408785da25f2035c6e50151010e3ff804280c306bc27f82a480bf051c20040559892002c0048ac1003e015c25e89a50b7a058c613814711be130416a4043969e2ffc2f64037803e20dc0044035958a11d4099401f80063124621800b0ffe002430b810b0f9d002e0048003000e3124621801f106e185c01a83e907ce002c026403585da185c2de8b830b46058c05484a309421bac3ae8c3b05a61afc1198b66803f185c623802b0fb20f8a006c583160600d2001cc3f00aa017c0048c49000e310c0018159003e003430b847c803f312406687ff181a021c2f68b4d169e14dc0f6820305da24cc25e8a0115821c1c0ac89e5006e000419483af17320acc375895f129a104c5298bd306d22604551801f0d4900de62481ed04060bb45608a25008601841018c490b7a00dc30b80f314421ef40354087897a28043838adb02420ebc5d8406b8462288a030c6650dd609a202fc0070006312402dc5bd0c2e04c45d140558006311c624839c809b1d7461d404382b21d7451289e515fd007e4fb825e8007013461f800916c22b3c021801f1886001c5008ac117be0e040a389c5078a237c372800300ae185c3eb8a01078a26941048b61159e312402a82ed1362172c0e687fb0b220cbc287827e80af1c1c49983f4809b010c004801f1886001c026405584060d7c062819900a70ca424d8024809b080c1768bf9180230fc5b08acf189216f45cd8b8f15820e040a383c5185a1f5c46f86eb0b96298452e827300061e5434586790b2214c413d85450d4e0ffc19789f90742134462b8145179224ec33b4043803e20dc0044031828e1d4c27f8174803f310c00480071892311c199845919a62b3c5b0801f15822f7c1c08147138a00c43eb8bdf134a311c22c82ed04062e6c1ee82d7081615240f48003039900c60188c3f16c22b3c6248c470b9a12f45d6836313820ddc09c851507ba2eac030809b03620ffc265403196c22b3c623845918920ccc61f84bd175a0d8c4e08377027200c200fc00916c2310c623845918920ccc3b8812f003e2b044d28a170d22025c4e3830513da0f6c61b403d85da00f201ac67b0b0500c61ee86f2805f096c379402b988e0ccc05c401f959e04bc3a983768033184c24c85aa8013002400c8c4913c100666218009187e007c0038a01189231140ac83570ada16f4249820f0c2e1ef400c8617188a056402d847c803300d40188ac50056269c47d803708fa013400c402b988a31240ac8a01041e124c2de87bd006a00c4239846f158a185c2b68bdf07520ee41538037005607b437486bf14aa0b0c166802f0462174c41883448063311401a861706ae15b434182750692269c19f803717c6228c018844d07d20dec656403782ba0bb42ee8042806b03843ae82e3073100c61cc8b5a805f0b0c08d402b841e312424985bd0742017c27d84fd1741007e0048007188a15b400f805518860eec0158c4718920ccc22c8331144a05643ae865e8057311419f835503bd) (q (ReplayFast.packedGroup 6 0x312419987f50c6211645b1824f0cfe2eac22d8055014a194404785f91cd23e1c7ce8de50b863bdc61f86631cfa182c08288ed0e62221c3048c6113be3fbc8358c4903f21e4480c8ecd0012310c26a8617073a37e483f801e81df086c1ee861701a2111a00fc28b0d66007a075c70913960d8c49e845b06962f4418986c5055e1e643cb84e9092a07f2024c7930091036e20d878881370d8408a404d957227f43688a9d0e122cec08d80db009a026a072c9cb17b901c605c8bdf140224f4368817f11d203ac053870b0b9219e44d1807106e1013610d82ed0c2e2fb461383e707d2289402682bd02ae08da030cbdf140231144d28b610836025c56086db01ca119c05c837d09fe018407740e5940231144d28bdf0db62b0430b8b61127a1b4417688330dd604ac0278b81014e04cc3eb811b0cf20d8c07240ef934206ca072c5350e16333c1b8409b93ae273a02fcc490f56124c4d18beb16c6310c1b28a71125208f428184d08097119c54e871301360df200dcc4920d6006a022cc43153a2dcc30b862e805b1a542598ca910a1006e3298685025e090412e813902760fb483f88448013185c10d8b63188e3f6477b8de50e62310c016864d187e1fd47c380090e061c1438587090a0a406473485b30e720f0c4dd801b0f96040c8358c2f1fde064c0cb82e30c6a18dc0a38aed188a3e744d1865108ea1d141be8571189a1de40ae401b988e30fc368893d00121c14381850519e61fd4016821b16c6006c50282d50fa21efc18c85f71892309c2608951149222c4358401b988e1b4461f893d001231240008371003619e43b6877701c9006e61f8c470da224f40048c491fde41ac6f285b31cd21c2480c87050e0614147c386630c9a00b483f89df1fb20dc433c82df05c217445de80451dee37943988739078626ec6fc810b0c121e4462687790506086c5f58c2709123b3408283e907ce128c66e804d112a39f414d828b137e03bc3d08389025e3fdc00d4045814e138c1bc85c9115e012a000c93d0e16310c551872f154a00043fa821b16c62f946138bd70a4a0fa41f3895316960b6c0f187f6800301145528aa3127a1c2438587030fea335c2fb8b4d0f7e17243c4800109c6156c53083e910e22d2c16d404591be10045628c4506ae0efa00dc24116b20974422813a801330fc49e87f5188e00b410d86d11892002454e89fd018a329c07d87990f2e08740a98b4d092a00da004cc49127a1fd45b18ef71886406400d80dd008a08740818009184e18d423a8c4513d22c5c0a34045988e037408d87f518860b7c07d8b730c5e311404b89e9134a1a5456085bf016a0fac00485c50efa295a00dcc471f0e379439885b30e720f0c4dd8fef1cd224f43fa864d13be3f646fc8283021618243c88c4d00360f5c83586750ef201145028a03184e14140ae4045a0fe311c08d80ff094e3f643268f871bca1cc42d98739078626ec3c88c4d127a41ac3bc879d0fea0f5c33a821d0cc60114551815302ba2b3c282812f0c4e09040828164808b24f43fa821d169a2d3c6238f870c9a2d8c3688fd918862cec02287990f2e00dc5f28855162a2c7402f814713d20a6c7ce86510fbd006e7ec8fef188e19347c38de50e6216cc39c83c3137639a44ef8df9021618243c88c4d023624f483f80fb15462a940798a01140a309c0a781010036267425384c105aa04948358f9d02a103ce7ec8fef188e19347c38de50e6216cc39c83c3137639a44ef8df9021618243c88c4d0506046c331906b0ef203cc09a416584ba33745c2813882bb310c0a3806b188a3e7402f86510f0d054e5a68b4f17ca2f5c4388587108d053e2c181b30d861b7c33a842d05aa291c2604135988e046c16f893d0fea2d8c368858303661b0c36f83790d7a19d421688ff1586211c1f781f1117a1efc4568a2f100214140d78169168903ee623811b0da22cec5e38135140a309c07d41358b061e5c3cc8c4705be24f45b186d1014e0b843a586af17ca2f5c5e2817b1302211c0b541038bea338411340fb94062d8c3688b3b0136160c16a85050fa22542079c10102fe129c05381050f3a2f7c66e810280bf41fc07d80ff094e41ac0a7405b988e1b4416f82e10d5e174402d848900bd016e368858303661d4445d8378808b311c5678a01188e2ef449e87f516c61b4459d809b18720b143cc87970b061f043e5821d169e2d34274842115ea059c0b28bd1047500b610d802d0bba1d0c6244039891a0b62016c05b0e121c2c62385dd04362d8c6218a01177a2f7c61f87f508b601542e483570002268c270815d005a298c59b8045109e28c41768b4b0b9632a401c8ac5061d01c65b98b9280b705d461f8c47023619346218a01177a116c5ef816f00aa4064624906b0ca20fb40ae890101d6016c7668fef188e3e1c77b8de50e6216cc39c83c3137639a43fa866316c63f646218e7d0c1603cc3048791189a1de41588f9d18c2041451f88ed112a15ec14d8ff70afe2d64329813902a6426c09a86f10dda1acc64080710a3d05d62ee821b0e863122075c8e901d505be5de8acf0836302c598889310150086010847d03420f620acc95b18b21ec2098d01905363fbc0ac412b84360bb45cc411b927a0fd206fc5dd0b5a23d405481c6803f338c06f800b053626fc09c811b1fee1de43ce812b048204c484d801f1089) (ReplayFast.packedGroup 6 0x24c45a3802b17da177446f82930f96061c4bf402b8012272430b821b0016007c1f58c4916c6310c1b18c4700220efc5628b7317d22a9455183e707d202b44ad87070b4204fc01a82ed144a33a401580d510420e442a08030806b0024623813f0e0e256c485801f07d6312411580e7126227c41f4880916c616f445c87730dfe06d461f81af020605a450940318b9625fc284800c80570bb410d8493025628842d486eb00fe10b418881c114c2260200fcc430012086c00586511bca1cc46fc843f0e720f0c443870712b6242c623822b027e19347ec8fef0c2e272480c89310ab613d47c384a70e7e31243a48c270bba41fc835801f1f3a1d1462687790f3a04bc120825d027226fc14d8895147e31842b88e68803f269426084fe80230024623822b0e0e2a0c08485050cd21e64368842b12b6242c2d0880916c624c407389f1168e06bc16a81690a9e1abc0c788b5115e0adc24282df030e1f2c34d400b988e08ac04b87890a0a0c5c61f400980120f74008801f1826002c61f8acb07920df46218097036a096c0048c490b760ccc233831317d600ac3698ad502c6088c112825306860d0454688a2805730fc008800b15960f24025837d0012312400f8bfd0cea24f432c85bb18860ccc5f5870908b22a3465b840b164a1e5c534401f8016004461f8acb07920df4621867504b6012c0048c4908ce0c4c49e8beb0cb21c2422c83dd1682102c65d8b4f169a02543a6893914d229ec5924011803e03740058beb0012310c22c80c307ba185c26a80650136112c1b18c45158a20ec5b089a5023a30fc62485bb02c601ac0088c49188a2d8456289a517d6310c5cd80f3006a124c05c8af90742091465d401180222bdc0a3818103661b84075401f8012310c22c800b07ba185c04d8c49003e0d5c05486ff1036310c1ee84590c2e026c1ab80a90dfe20b4385897b158a16ec19986e917d6106c53a802b18860f7422c8617105a1c2c4bd8ac50f2a10b2015cc3f127a119c1be825b0cea01c465b840b015e1e4c2138352803f00246218c4907ba116430b809b001631144d28ac1003e00c4621845907ba31144d28ac1003e2d845f58acf083600ac1ce4031802200c40db820f0e5500c662289a516c2025c5f58505005700c4622401f8dd22fac0758c42802316ec30b83dd188610d42d384f70021004e006897e8017185c009801f011e2fc4004821b0952065c0c9887900163e741968089189204041548c27028e2d846298bc9187e018c38485bb18860ccc49e8459009a042a005c0091886018c032906b0012004c10d808918923fbc62180630ca23bdc6f28731003e023c7348263110e18247c38c6103f21e446fc8ecd13be045c61f85d911da338c09087090952064c0cb899711c2040483f8333127a11641ab8083096e002c7ed808d009a31f43da400b8af6002c7fb82870f3a04bc02a825d027226fc14f864d0055029662184590229023e004821b0112034462440898012004c61f8c4318161cb404440638c2e312400480130436311461f8b430202018a035cb6107ba058c5d640638b7631144d28ab513862d841ee8c2702c603cc5468bac80c32f7c08d80a70f261b4408d82df09ce023a027cbdf1402046c46f402f8fea01ac33a8698802700246218459003e0f7430b809b00260d5c41680a918920ccc37f802f068212b43ae402f80120f740178c3f0026310c22c861712f62b141ab80e318920ccc2dd839d0436309c00f80ef0152026c37e8163173617545fc8c0108e611bc49e88c509c22a1c0c1800d196e31f433c8ba90a7e06cc15f8c6303360b9a009cc3f005e310c00483dd08b2185c04d821b003e31145b089a5158231242dd839d184e058c0a38af7002631145b0839d0c2e0f7410d85bb02c626946138af7028e310c1998459158224f45cd80610816013c61685490e1629ac33c88388027029406884a300c61a8c08e8181036603ac375801281d702fc5288a6f081500be621800907ba116430b809b043600bc4bd835700ca20b456280a90e1630fc62483330b76309c07786ff17aa1fd40248bc9015e2ea4180811b0d32029a017cc4300120f7422c86170136086c00f8c4516c230fc62483330b76058c5d68363138203bc054806108361bfc017408997aa2f245678b6317aa2c7c5d68b4f169a03aa02ac24118260a0200fc01f01122a4c0048c4900aa03ec56a80a481f704146218c45187e007c62480891a2e2d8c1b2800901f616ec199893d021624f4621808d022b0d5c5d4410b988629fc1ee83570e75041600f80891a2e03ec0048c4918862d8c1b283330f5e0a541de83570cfd0406249847a81f7002422c8c4281e7051c099408980aa3124004808915aa0292044cc43003e1c240048c3f18920ccc2dd893d0fea2d8c59f824f06c6022422c8c4281132ea40468088814b185c455408986c629f41ee873a80ab30fc00f87f516c62b3c22d81f508360c4a00fc00918861164624801f01de0d8c1ab89e880a322ac624404f988a18841ce8b9b18622b040278132803f007c61f845b159e002462487f516c6040c02a862118860d5c0448bdf0666116449e85bb07ba0e745cd883d01c631bc56285830092014465b408f927a106c2e48945035d007e0048c49003e2b5456786171155007e61f8c490012310c22c87f50c6203bc0048c43187e))) (q (q (ReplayFast.packedGroup 6 0x21c202ecc4513d2270c1b180d30b1e1124562805b188e2694591805913860d8c069858f089217941f483e7143a2b141f5800f062227044e38b6b08761a5437280f880b331145b582df14be016202dcc4501a630c44f440598d1a1a8402ac0f50245014e4898c4280a31fc44ad8c82809f034c38d8992809b19141c3823d00821c7c24b4045966e0e7c29782f30b9500365b18c110e461f94006888d101a1a3c0228b4880970164065400d8e462d8c60887e502b2272c006404989323122023c68f008b207461a404388da150c30281c4807b1fd44b08b630faa2fac23383c900460b6c5fb80b7159a26a446b40199d9a00642ec403789263122017c3e1091100565f589fd12c22ae400a8902803f299c00f402597a2290a011c7f516c6040a010d06b0d02129c09e40198e6a39f461f8e690cc6299c2ac4001800200640048021001205bc669402180f2312200cc00100463122000c02f0042311c004861b18860d7c1018b63004a1c1c38287030a0a30fc3fa8103189216f44f0849901ae006409683e707d231bc0008a1d08ae00f2012c0210012311c30d8c4306be080c5b18c490b7a126406b8019025a0f9c1f48a1d004a08f461f87f50236040c16f80a7145e22fc1bc402f988600241af861b015211641018b630b82110c3bf83dd01be1c2c0708c5103d62b140b88c3f189224f40ec87f50206013c0214021988e28045de80090c36310c1af8b631892008461f87f519e6040c01b4021801231245678c471402186c6218045004230fc017845b00c101165008bbd0012106c4f480db012e2ce44498a408087310c0048359187e126419985bb0a6611641ee80a5015e0dba011c709188e27f454e800909322d8c30a86d1187e24f43fa80230206016a01ec93d188e1b4451586ce806f24f462180090a66311c368803d006e1c1c0004037988e008c5868036807b28ac170403785be027a01ac009040e066430d803d042e00240298c42804719e40114031988600241af852d080d008e3ca8754803f04642ec40098012000a008cab7008d002e07a878c8013002c0048c11187e1ffc6248c4300220d5c011888b111a0c4c5a08bc9003e0ccc05287a71956087a011c00b001224c4608871513e1007e004800b09e2311a008c009187e1ffc62286170012002c6088b611386323c0088c4680270fec623400b80160f7430b80091392310c22c882d11ea0d8c4f4401196fe2dd4028400d99ce0d72005c009001600343838c431392185c6238a050c6a2b144418955002220244988463188e27fc68c8a0502522fac3688c4306c62cbc6678a830cda042416a80d9072e05146248043133a1d8449484930a0605ec14283a08023004459a801280232fac48580490dd21e0c4ce8154801b00243838009188e002c09486d10c2e2724621800d0022007c1ab8045194619a454183e907ce31f40188cad0372008c0748c3e80630024006880912aa1d8c41f401f8012311c00580110faa2d8c622801f03ee30fa011c50500be06ba00fc00902522fac28285c7045e25cc5e48c490926140c268823d19b20df461f4011988e007c006cbeb0faa220c4aa890b010e05fc46b400b8012311c3688b630c2e27244988c430016008c0088357001a281404e8ca30ab62b14334866d009216843cc8797006203a461f40319406281409f8b6305aa14141cb8b0f03662ffc624899d0a1224943a4400d801600340188419187d0036004801116c6002c0118c47027e2b4453889870556171c624823d18122ffc5e48c4306ae311c64e800d193e1f2c01a897e80630024623822b0522141418b8c3e80471c4438685051245004e62289a5027e2d8c30b89c91886281431a8ac50c5a1a4c009401193d2002e0048c470022002a00fc011188d004e50282d515a61f443e1808080230bbc1b186d110122d8c30b89c91262310c383895b045600440098475008a328c02e8c6b0cd22a0c33683e907ce1e6c3b3875f0ec631f4084810d062232b428280a305be06e40de87cb09fe1a0c42b815f12fd004e04b87890a0a0c5c61f40118456256c38383630da2202430b89c9126200ac6228475008a31ac334866d0ece1d7c3b1831102c20b7a005c00916c61684383895b003e0fac0088bff165e3e1c0058bed0bba31bc01180d50b1220843e5801280170044597800917fe272410d800b003e31241f383e918861c1c4ad85a106c6311c09f8b6300960bb401a80d510421e643cb8037077e2b140188390809700247c38c49188e04fc0118617088100de6218a830b7a31f43ee85a4806b185c22040238012311c115802b1f3a41fc73e81ef139204fc1b1870712b6002c30b8c43003e0fac835801117fe19444858df9087e16847ec8fef004640647f7864d188619446f28731110e1ce41e1873f0e8a31343bc8aa3077e324c253879d025e090412e8139137e0a6c44a8a3f18c222a4433886b17ae029a011cc470c9a3f646f28731110e1ce41e1873f0e8a31340048bff0e0e1684766813f0da219a42158799167a00dc0d2886b11521564011814a805711fc27f40118012272430b801f07d63124621870712b6242c623822b06c600441df8ac500562b5458b8505021200d45f688df085100d60048c47027e0d3a015c363188e00244e48c4300220efc5628aa51546007c1f5870712b6242c2d0880916c6) (ReplayFast.packedGroup 6 0xfac562801701a600b401280111326311c3268fef1fb23e1c621807d001e30fc73481e1183239f42758663021e37e453388a90f2231341ab841707ce0fa41f5846117d202b42248ac5005e406400687f51a260f34624906b0ef20064115895b00560b6c7ce8c610042110483f4019a032034c4c98fd91f0e310c03e800f187e39a40f08c191cfa13ac331810f1bf2299c4548791189a41ac3bc8c4900862fb42308357089202b45f4865104363bdc3f18019098e337444a829b003615fc5ac812f1fee09042bd825d11da04e47ce89bf0d2a0e6c1d283a320fe2ba451689eb092620c415a806d05d5005e46c88df00a20b6c179831c80230034012821b001e2d8c61f87f51a2e2a2c54280111892005c016800f0022312401d8c431f0e01f4328800d13863e743a28a85152229f44e589cd1516345c012821b1fde309c1ee8c471fb219346268c3f188e03145f28bd717da086c5b187f50156056477b8033091e217c024403380660bbc022849f05be297443882da806730fc73481e1183213ac3048df900323f64623906b18923fbc02082df0bf205243688c75007241fa00bc017018a345c5b187f5092a237c16d885d12a614bc3e883130b9e02d4572848f0825005e6218c47020e0f742dd872b02c6093c1844011801a2a1454889cb139a2a2c68b8c4316460044669821b005a003c61f87f501a602ac0ac88df009603f416d80b305e6047c5a987a31305004661f802d004a004462380c50c1e003454889cb139a345c621835708c2086c0078b630fea034c0ac87e31892010c29984990b3a26f459489eb002d004610d83e518910036621802d06ae1184012800f187e1fd40698037001e30fc008800d006500de80c8993082e043c5f480ad0892311c7ec83eb07d20f9c6fc8ac5005e01340078c3f16c619345628fef17da344c1e68037045628440238ae3100e1412023c22b089e2d8c2e382a50522011c360404d91b2237c02882db05e60c7201bcf87188601f40078c3f1cd2078460c8e7d09d6198c53388a90f22313483587791892010c1ab865108c2086c0698ef70fc600642638cdd112a0a6c00d857f16b204bc7fb82410af6097447681391f3a26fc1cd83a5074641fc4f58831006e13e40ad8302805f086c00787f501a6287421d805505b6237c62484990a5600ba019c0d3004a086c3f18c43001e30fc3fa8b6300223124021802d00be311c06289fd06ae118455c804d17da2f5c5f2803305de011418882df14be297416d8871013201243694033801e30fc3fa8b63002200b4012805f188e310c069821b0fc6312402180c513fa0d5c5f68bd717ca00cc56a8ae30b3a0b6429783f710be0fbc17b81bf047a017406982f1063900ce00787f516c6312410d8c2707d22f945eb8bed188e27f40558ab9018a310c2308b3f0da6307453f8a9300820b7c02782d919d61bfc35780331411013e62382df1886013c57881b9047a181c171404f988e27f40558ab903660b7c15280b515e223f44c6404d957227f45b187f5092a237c42e852f0fa201345688ae50b9e1552026cab913fa237c42e852f0fa20b6c4a98c4918861b4c60e8413016a013a024cae30a5d01163be877b0b9628b2020c0fd042601142164011987e00b4012805f188e310c10d860f0082012462480430b3a003c608801118861fd45b18aa1089e03144fe835708c22ae4055822b0e4628440288a9514be2fb45eb8a97093e05342e58ae305ca26f40264041805a00943078c3f00be311c06289fd18860d5c230821b001e2d8c3fa80d30fc62ae40558c49008614cc24c859d137a27ac1f9864500820ca400b88df01fa0b6c42e80b3056a14bc58d8a1d0fa206dc0264017865212641ab8bd717ca309c24483e905c6132402d8a1d002e154c3eb83e10a5e06fc1f7405f80be0f7462f8c4880bf034c621846106ae0f74228847308de086c0078975001a31242ea87e30666010c02ec05918a9009610d8bdf01a600b41ad8acf001e30fc3fa8c4308c20d5c0128c47177a04fc02e805f18162734072405f889a2b1446f82db05e60b2c15d405d804a311c621835708c2086c5ef80d306b62b3c0078b630fea0174069821b004a311c09f87e318860d5c2308bdf06b6003c3fa805f177a310c1ab846104362f7c567800f08b62d8c3fa8c0b17662a8444b8c490086013a02fc417089a0fa41f38ac5143a237c21d82da80bb2cfc36981f50be6300420b844d0b262b1446f88d901fa0b6c022895312b1012e069804b0aea2432027cc43157202ac02688df113a03f42aa804506290096621835708c2086c5ef8acf08b6034c4c983dd009e1cb460587e300ba27344e58a9106262f44012830b054101766058c4304362b3c5b187f503ea2a846248645008622742a5405b943a30ca02ccc430a7a310202ac2c7198100b610d8c3f00b6311c62289a5001e1fd406989e906c6270c2c785e508920fac5628059188a27a44e1836301a6163c2248ac5134a003c5b58c3f0fea2f5c01680fd0a361a3438e86a100aa27d45a78870805b016c4f4805d188a270c1b180d30b1e112456285e507d6271c0078c3f188e0b7c18886eb17ca2f5c5f68c45134a2dac3fa86950fee0f34372802d0d4217140d985e70f12217c0c88177108e201415b818d09bd016652c88c505be297c52e8a6100b2165c346871d169e)) (q (ReplayFast.packedGroup 6 0x461f80050046185c069800b00061ffc16d80070012185c000800d189216f43278935041e309c24483e90dfe0db46218461002100260048c428027311423f87888013118400488df07d627f44164011854e27aa007c001000a185c069800b000630fc3ff800700460b6c16f80b50012310a002cc430002003462485bd0c2e083c00280d305da24140c9819705c6058c3278935000630fc3ff82cb08c2010c4b68cdb08a21484622801108e611bc634808515b2195429e8bf48013118400a4003987e001c3268fef000200340078fd91dee3adc0018df904ce03244d9873511aa18246218013112a39a400486408027185c001800101a6118400a80170ca2003c7ec8ef71bf2099c0068eb7019226cc39a817311aa182400c81c31fde001c3268c4d20d6006c7ce8c490b7a001410787eb063a0bcc7c3803b1cd20024476857b003a124c0968012803b0a1c3268fef20fe2d8c08182db0bf21e740988709153a27f454788df17be052200dc001001a26cc00b861701a60c741798007041e0b2c61f8c4308c2005420c8357189200ec2de87eb16c6040c16d82df016a14141b28ad918ed00660018001001a26cc34a80d3041e185c3f5831d05e6321c00b8c490b7a0b2c6218c3f007611841ab8a27072a1b7c3278c8b007d005e62180010c2e034c18e82f31366083c3f58003188a07fc64381430fae1a54624800708c2010c00b83eb187e2b0428d839508020b7c17885610dca1b7c1368a4d12ee0a8c32d836309fe27ac0dc82ea802f000400189b3188a1a545b580d30c2e1fac18e82f30bca005c1ca86df0fb5005e5628abb0c6900565608661144d004e5b1848902060b6c46f4011854e118463489eb065e06b437f86aa801f0004006861701a60c7410782cb049a01ec048845d07ba001c0078709153a310c008817d181626bc622835713161a1c05d846f18920ccc51c81d101610046001800f0e1200042e083dd01a6083c30b89b30fd60c74179800702c62d8c008836318622a144e6898b188a153464985df019d00460028001001a2d8c2e08617041e0f740b1800f0596093406987eb063a07d42088256801f000422e83dd01a6185c4d987eb063a0bcc00188691326112c1b18c45158a10745b586950dbe1f6a003c001188618746244005800a000406980030c2e002c4858707041626cc0e782db187d001600080d30006185c6248c3f0022002c002800707ba0f9c1f583e9188e2874105870700260dac06b8b630206029c2c7800e8027082c1ee8c4707d6002c62284b50d2a035c05080a6800f185c001800101a6002c6248499041e2ccc4678015000200341078c490932185c4678bed166600442de8c3f0596034c1ad80171892126430b8001041e233c2ee8b3301a60d6c1b58bed000600440058c3f0e0e001c3838c490002083c24c8617119e177459980d306b62fb4008800b187e324c00940078c8e001c0094017863a095c1268b650046311c0788a5b11bd005662280ed0d2a2b041ca85dd0dca13b40d7816d00a5004e5b18acf18de2842008c00106cd002e179895b0639000e00080031891001640787f10415000e0068935188600140018617018e311423080c113a616f410780dd02c616fc61087b90136231a002cc4308c200342de864f0006030430b833506be1b8c0d084af0a66024a001cc43001a0b2c008800300de0b8c1f480290b16083c00583e707d2004450e8b63000601bc17180270052162c56a8461039e003410782cb01ba185c624804307e6274c3ab8471089211e415180050a8612fa002c0050a75002e622800b188a312423083b513d5002e624803b18ed001626183848007000c2de8c488007185c2448003021e0f9c1f48011144a118461f81cf01ba001462289a507ba311c1f58ac505a202fc462877d0b2d0016224836313d1000e1f383e90022289461f81cf07ba311c1f58617189216f424480030aee297c0094003801a083c1f383e90022287462485bd000600140458617008610e42188b6308c2073c62282a70016007419789eb15b201641718bc900d2314c1d08189159e019c2d481131005002e6228c49087231a2001cc49000605041d040058c2e00341f383e9002230fc5128c490b7a122421c8461039e0fac10782cb01ba002c039802701ee04440028013188a0a9c4f54013956a269454f88c5024d004630b8334801f001c64984488017083453c81ac8013072473e8663003d000e03a80768003000c005870b00121c1c30d8001033212a2005c00f0012002c621835f1892000401a400f9892311c6218333001214cc22c8499197e09141d6400b8002310c004800b019a3122005c015188e30fc0088c49027e03540058c43001214cc24c861306be2724107819911ca282c018813708e215945d0400b801e31145b08009093200546238613134a002c560822b192e015c35084ff041e0e5c096801280172b0400540158012310c008861313921dfa008c00f0012184c62484990002210c4f4400f8012310c00080bd1891002e07f800a801b185c006800f004630fa006c00d17d600b40078c3f0fea034c621846106ae00446238017187e00b40068011188e003c3fa8b630029005e416844907d62b144b0878311b22de2008c00f01a600f44c9400d801e30fc01687f501a6310c23083570022264c20b8449188e) (ReplayFast.packedGroup 0 0x3c00280030026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900080100000008000a0000000000800000840000008a0100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900080100000008000a0000000000800000840000008a0100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080100000008000a0000000000800000840000008a0100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 55, 59, 86, 91, 115, 157, 159, 175, 204, 215, 228, 231, 235] 0x8900080100000008000a0000000000800000840000008a0100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
