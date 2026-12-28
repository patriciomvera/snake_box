import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1d439865) (leaf 0x1378be))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e2744d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744688b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xce595242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x102dfe3fa)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de39c53867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x128649276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbf57723a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x85)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14a864))) (.fork (.fork (leaf 0xce19431843) (leaf 0xf75e725a)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1a626c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xdcdb2362)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10e615266)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc33857) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x102145) (leaf 0xb6565234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1422744a81d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12b826)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd5da4346)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc53827) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x10960b264)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63bc768eb)) (.fork (leaf 0x18628c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc6d8623e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x12f8ae)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe2dbe37a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394568a5)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x113e2043e)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb255d2b8)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744d895) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12a824)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2444788b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd259d338)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105e04406)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043f879) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xc357f23c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2744c895) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe05b924c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x110e1a432)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xba56d236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149862))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12c8a8)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1a224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd9dac248)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xbe16c2b853)) (.fork (leaf 0x1622a452889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x133836)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63ac658ab)) (.fork (leaf 0x13623445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc214427811) (leaf 0xca58d240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xda1341680d)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1005f925e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722644b889) (leaf 0x1458da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xe5dc4250)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba354668c5)) (.fork (leaf 0x15a2ac4682d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1368bc)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d432855) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc758e3)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762744d88b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe9dcc252)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x122894)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x103e003fe)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc157b2f4)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf95eb25a)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x144681286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdf5b724c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x10fe18268)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13a844))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb8569236)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13a2544681d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf15db256)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16224447889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15229c52889) (leaf 0x151872))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x10a60d264)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63bc758ab)) (.fork (leaf 0x15226444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc8589310)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xff5f725e)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe45c124e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1622b45582d) (leaf 0x2b5))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x114e22442)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4561234)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeddd4254)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15e27c4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xd45a1246)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10760740c)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23a472869)) (.fork (leaf 0x14622c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba296))) (.fork (.fork (leaf 0x10a163) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc71873)) (.fork (leaf 0x13e2644b893) (leaf 0x146685508))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12781e)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x111e1c436)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf61cc3583b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xf55e3258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023c4778d1)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdbdb035e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1d239434865)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10d613266)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15626c45883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13a2540e815)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe6dc638a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1a233c668cb)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x117e2826c)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce394718a3)) (.fork (leaf 0xea1cc32855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc728e3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1298a2)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2744888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcf597242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xda19416825)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1035ff3fc)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce31c53867)) (.fork (leaf 0x104a07) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc05792f0)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x87)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf85e925a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x13a2644a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12681c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2b45582b) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x134838)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d239462865)) (.fork (leaf 0x1021e43a859) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce12423843) (leaf 0x11b806)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1422744681d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf05d9256)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x12223c46889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x124818)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xba16c2684b)) (.fork (leaf 0x1101a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x109e0c264)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f63b47586b)) (.fork (leaf 0x15224444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc758730c)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x14227c48821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xfedf625e)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe35bf37c)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1121ab) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x114621440)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb355f2bc)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x112a23)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xecdd2254)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x123816)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106e06262)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e23a472869)) (.fork (leaf 0x20220430841) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f89d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xfbdf025c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe0dba24c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762bc5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x11161b434)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x126645274))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbc5712e0)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023f4768bd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf45e1258)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdb5af24a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x20238440861)) (.fork (leaf 0x1d22a452889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x10ce12266)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13623c45883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xde13c1780f)) (.fork (leaf 0x15629c51883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x130830)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe65c5388)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2b45282d) (leaf 0x63e))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x11762726c)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d639471863)) (.fork (leaf 0xf21dc39857) (leaf 0x138840))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb155b2b4)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xeadce252)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744680d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd159b244)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2d452825) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x105603262)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x11e88c)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x5a034)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12e8ac)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdfdb824c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1de33c5788f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x110619430)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb956b236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xf25dd256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14224446889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x1722a453889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x10ae0e264)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1922a444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x120890)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844e821) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xffdf825e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x128820)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17a2b45588d) (leaf 0x2b9))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x115623444)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb5563234)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x17a2844e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xee5d53a8)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd55a3246)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1328b4)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239454869)) (.fork (leaf 0x14624c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11f88e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f899) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xfcdf23e2)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe25bd24e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11361f26a)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2844f897) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12d82a)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a625449883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xdc5b1360)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10de14266)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xcd593242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1025fd3f8)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe75c738c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x118e2a26c)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 29 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac728e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x129822)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xced96242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1035ff260)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbfd782ee)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x7)) (.fork (leaf 0x17e27c4781f) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xce19431823) (leaf 0xf7de825a)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3d479873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xdd5b324a)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x154878))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x10e615428)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17a2844e88d) (leaf 0x148860))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12b8a6)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141852))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd65a5348)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee19c2b847)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10960b414)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3b47586b)) (.fork (leaf 0x13224444809) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc758723e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xfe5f525e)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe35bf24e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x10f1ab) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x11462126a)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x11e635270))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12a8a4)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x106605262)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2022043c871) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xc357f2fc)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xfb5ef3dc)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe05b9370)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d62bc558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11161b268)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbbd702de)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf3de0258)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de39c678af)) (.fork (leaf 0x16228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12581a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722a452889) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10c611266)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63ac6586b)) (.fork (leaf 0x15623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15629451883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe65c5250)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da394668c5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x2bf))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x116e2626c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb0d5a2b2)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xea5cd252)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd0d9a244)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b452825) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1318b2)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e80c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12e82c)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdf5b736c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x110619268)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca31452865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb8d6a236)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17a2744a81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xf1ddc256)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd85a9248)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1a233c2884f)) (.fork (leaf 0x1622a453889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10a60d418)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63bc7586b)) (.fork (leaf 0x19226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120810)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x19222424809)) (.fork (leaf 0x14227448821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xff5f73ec)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe45c1380)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15a2ac5282d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11562326a)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e639c718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb4d62234)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744d81d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xee5d5254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd4da2246)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x132834)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239464869)) (.fork (leaf 0x18622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f899) (leaf 0x160eba572))) (.fork (.fork (leaf 0x10c163) (leaf 0xfcdf225c)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae2644b893) (leaf 0x144858))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12789e)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1358ba)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 5 (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbdd742e6)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4b88f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf5de4258)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023c4748d1)) (.fork (leaf 0x12e25449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xdc5b124a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (.fork (leaf 0x1d22e454889) (leaf 0x153876))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbe15c0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1025fd260)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722844c889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe75c7250)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1da3ac668cb)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11862926c)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d432855) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738e3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762744d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe95cb252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x122814)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x103e00260)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f43d875) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf8dea25a)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdedb624c)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1348b8)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da39452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb7d68236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ba2844e81d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xf0dda256)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x124898)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1111a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x109e0c416)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19224444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc7d8830e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x1422744c821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xfedf63ea)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe3dc037e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x2b3))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e2226a)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33857) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a804)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2744d88d) (leaf 0x1478de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xed5d3254)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x123896)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x107607262)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12622c41803) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f89d) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x103163) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2744a815) (leaf 0x146685286))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe0dba372)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc3585b) (leaf 0x126645488))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf4de2258)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdbdb024a)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd219c32863)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12422)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1d632c5586b)) (.fork (leaf 0x15623c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba1540e815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1308b0)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1722644a889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xe6dc6250)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x1de39c678c7)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb1d5c2b6)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xeb5cf252)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44680d) (leaf 0x140850))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd1d9c244)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x105e04262)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10914b) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x6d05a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfadee25c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2744c895) (leaf 0x145683286))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdfdb836e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d62b45588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x110e1a268)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x125643274))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb9d6c236)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12c828)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1de3ac678af)) (.fork (leaf 0x16224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd95ab248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xba16c2a853)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x10ae0e41a)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d638c5586b)) (.fork (leaf 0x11e23445883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc9d8c240)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xffdf83ee)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1288a0)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2b45582d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13683c)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2844e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xeedd63aa)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd5da4246)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x150870))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x108e0a264)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3b4758e3)) (.fork (leaf 0x18624c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc658523e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4c821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xea19431825) (leaf 0x12f82e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe2dbe24e)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x113e2026a)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c53867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11d88a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12d8aa)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023c4688b1)) (.fork (leaf 0x1a625c49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdcdb224a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f44087d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14426)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xcdd94242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xee15c1b817)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x102dfe260)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe7dc8250)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13783e)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd364a5827b1312056a1a4c92d1026220a179c2f3129d0d1e169894e868b05fc0de432d8b862212151c32d0d660a8a19cc7a50291056e0ad894a866f03ec086814c86670be44a7432f8efa1dfc4ad432d8382075c362832b8a622764297431d8fde0c4e17e894e861f1ae44a6430b929217f44f485fa860f1dc44fc876e85ef253c00f8279064a10fc17c42f5929217ec3a8811104dd0bce3f782ef84f20c02171c6ff11e220ba16fc38d13460e3a169c43f0886225c2e188af057b1c9c43e42b382ee109a152c9490d66173414f42a3929e075c17e85050fde14c214fc9490912225c2fe429d829a09bc38387768537252c07883d903950a664888670852f05742bf8576852b05742bf85c90aed0a1e0e3899903810a0616d82d7029509ee0aa894a84ef1a2c13742758ee627dc3bb427391ea23dc154426f8f021dec0a6426d8e6a22a43b74269890e1e043a94267867e0fea132c7cf0fa20532130c0c10186052a12fc2870506051a0f6c94f047e07b212dcde51be907460e88c2684b30744612425383a2308a127c1d1184109360e88c1e8307060c59d423783062ce211ac183166d08ce0c18b348457060c599419f833e2cb2113c19f165508960cf8b28843f067c5934217833e2c920d1c1a3161d08460d18b0c841b068c585420983462c22103c1a3160d08160058afe836b06d45574203836a2ab2100c1b5155507fe0da8aa88337066c54741a7834e29fa0fec1a714f906b60d68a70831b06b4537418994c206240c68a5283f7062452741f9927e087a045c943011501d649f807483ef23d426a865a83eb251c04381f3866202ca0f6c30905f507a64a58625139a188a0f2c28f028d077e31385850c05076e2b0856312b5076637e884d0e450106020814683af02dc4a341d19836000460e41cf9622162c58941cb82a2252a0e4c81d103e05220e2c9490c06270c30041b7950e2a240d7c4d71299068e581815d1609067e5908b2301e71684079894a83332cf459f818b824225242e2894a83072cbc0b08b3083032bbc57689811589002e559800b036606d45748181153e2abc55f800b036a066c574818115d62b445698ac515762ab40db8a9c83032b6c56c8a9512fa2a5a005c1c5039206d455881b3154606bc54981a7150a068c0c1818b0332067c0c0800b1be637c450a400b8016288a0c0c1811461067e0cf8a3a83330664524418b831629620c1c18314d1068e0d18a7683932acc56141c5836a06cc0cd8ad515ae2b145598abf155e2a840dbca8f150e25e45444189831228f40a78a3e8313062452041b5954a057c55341b3833606bc548419b836606d40cd818d0312298c5328a5d14a2294c5268a41014228fa0dac1ad14e506ce0d38a80835f06bc0d681a314e906be0d38a82835b29ac0018a6c834f29e40a98a7a8347060c0cd8a668307062c0c18a56831706640c58a468333067c0cc8a38833f067c0d18df11bde284a0d1c00b1441067e0c08a2e8337060c0c68a548307062c0c18a44831706640c58a36833306640cd8def1bda28420cdc00b143d06660c08a2c831b060c0c48a428307062c0c18a348317062c0c68ded1bd6283a0c6c00b1439062e0c08a2a8313060c5198189031637a46f38a0a8317002c50c41898302289a0c1c183031237ac6f48a0c8313002c50d4183945206064a18a24801724fc50b4009801227040054179801226fc0054177801226f40054165801226ec0054163801226d40054007801226740054005800a25ac0034161800a25a4003415f800a259c0034003800a259400340018002258c001415d8002258400141538002257c001414f80022574001414d928a25044ab414b928624fc4aa4149928225144a94147927e250c4a841459272002a0a1c931001504fe48d800a8273245c00541378ff6002a09ac71f000d04ce38e800682631c6c003412f8e32001a096c717000d04ae38a800682531b9400141238dc6000a08bc6df001504562dd8006822716e400341118b6e001a087c5b5000d04362d98006821716c400341098b5e001a083c5ad000d04162d58006820716a400340ff8aea000a07ec571000503ee27d800681f313e400340f789ee001a07ac4f5000d039e278800681cb13bc00340e389da001a070c4c10005037e25f800281bb12f400140db8976000a06cc4b7000d035e25a800681ab12cc00340d38962001a068c4af000d032e2568006818b12ac00340b98952001a05ac4a7000d02b62528006815711dc00140a588ea000a051c471000502862378002813f001c2368004813b001c23580048137001c23480048133001c2338004812f001c2328004812b001c23180048127000c23080008123000c22f8000811f000c22e80008103000c22d800080ff000c22c800080f3000c22b800080db1094004406787ca0022032c2350009018e104800080c3081c000405f840a000202ec2010001016e07f800480b303f4002405781ee0012022c0f50009010e06d800080830364000403f81ae000201ec0d5000100ee0498004806f019c000403180ca0002015c05f000900a602e8004804f016c002402580b20012011c02b000100860148000803f009c000401d804a000200dc023000100660028021000d005e002801d000d004e002801b000d00460028017000d003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0xa4019800d011a009c05d830f125a252444b894b069a1c9c0f5837703ce0bcc195875101b61d8444181c90a02138c262853304de02bc03a867881b71c9c4a488970ea20d541b980db0dee0f2205dc35b0019009e4a48897001a009c21f894e80ef36ec2108dbc804f006c013808d017601dc1938948811b252444b808d001a040c4a4412b8fb61f5c0a6410385a6253a046c949061e0efc095800d0066253c014801d003600d44a58949029e01d4046810312960f0c4a44103887e0d8c0ee844303d60eec39381030cf2138c0a481c91106229417887e70fda0d3c1cf42f18dee0d52095c02f006600344a48029006a000c00e801b029e0c3c1d182f10fee253c4a483c5064a252c3f387ed02561fb43f3894f12920f144a580910e4a0dbc26e83b103d610fc22181c9110622c445688a502ae03cc1e3867882570ec40f5843f08861c9c1e4850109c6152c2aa8551029a09bc3a9812b0ef222c4452815701e60d42178c32b0e4e1d44178826e879305240e485c910f50f1e343868912b50d264548348878b252c1e1c1e106c50efe4a38325129d0eb61d6867901c6039429743af902e20540a443798e5a1d3a1bacb7b171d003600f800d05f907e626e8674817702ec4a3400d929200cc01a801f029e00340fc8379112e0ebc44b86d10fee127c4a78321064a26c400a837509c60d540a48123115e0c1a1d7c9490c4e16fc2bc860083f300344a48033006a007c1d786d1129e0c944d8801506ea137444b81f8875f251c192894e869f24141a743ad81f603dc297400d9292225c0064379928e0c944a7400d86f200a400e8027003600bc01a800d129600cc00f814f075a0ebc1df81eb07610efe4a483bf0d7225321dfc94f13620dd41958075011a19e406d835502061bdc0a443af804e006c0178035001a00cc4a583ad003e25241d786b912990ebe4a789b106ea0cac1d784cf12990eee2aa863d0dc10ec64a5815b131209ea1d7c26f0e4e1d42046c08d12910eb64a381e701790e8e190894e873f252403a808d0ced0dfe2c0857686fb038c07a854a82cb367c0b28da086f30df40198035003e0dfc4a4889706f2253c4d88375073e07e21bfc949061e006c013800d06fe00bc01a801f06560dd44d8894e873f133c4a64385932e06fa1bfc94703c602f21bec029003a006c1bb434583c20d121bdccdb05ba33721bbc94b01e207840ad42fd929e0bf44d782f8811302242758946868f32c466143278b8622bc393836c85eb348c0b18d24801b007c00682f4844336fc11042f5929e0bf44d782f8816f251c0f380b68547253c14682f8815f1d443bd833705e901de193814f0006006c00e802f006a00a40138033001a252c1a384eb129201dc1ad832680ef0d3444b892d0e4e02bc0f580770ea20a8c1b9876111060724264894c86e71c9c4a4889706a61d8c44181c909922532193c01f001a0c9c4a743479296251c0f380b6864f09e417c42bf8f520cca006c3730fee003415f835f129100364a4889700190c761a38dc884430d1c6e3400d929600a400e801b001a07ac1ae40b1909621244ad400d92960dcc3fb800d016213ac0198029006a007400d808b04420d7417887270ea209bc03a81e106ed0afe4a48897057e00341b98033006a000c0a78949064e13ac058831c86f32524193c30f129a1614185431d863a25241aa830f129a0c2c26484cf0afe05343778148863b144c28f808b1392153215fc2bf064e253a15fc0030036007401a802900660dcc006801f057e0dd40588949112e252c27587270ea21dec178814d063a07840f5822100ea0dde33c810d05e90c764a5815b131209ea178c4cf12990ae63b287630ea10886288851d0a9507e613787270ea1042e4a485ff021617f2081c9490b9215e42fe408d822204342fd408b8a26147c2a5407582062522006c949001a0d7c0068373016213ac4a4802f006a007400f82bf063a0dd419586c503821b6400ac7f7093e0d4a007c501098500361bb82bf0572252c1b980b109d601d44a48033005e00a401a801d0036000c0098011001e00344a782f106ba0784151808b0fd602341568015055e08840fc4377857e0dcc4a4802f006a007c1ba832b0d7225320fcc99f0e0607e21bac7ef05f70bec4a7431d863a253c3f782fa86e725ec4a34371855a267c157436f829a09bc39286ef0ea50db643f8a0910f90dae6b4839d1ad50d5e3bc89cd0eed0d563a789f90e990d1e6e181771b890a8e4a3832b0d861adc1ad835f1296225c496872703d607841ab874f0ea21df409882a311061d8c3b083528547053c00681c90a020d4429b84c30aa2234c1aa4077803e0bca03ac347005e06bc151894706d613ac4a48011001a0d7c4a581e10116023400a807700e90d4e1a989468207040c08285fa86d7252400d801d068e00a41b1c35d06bf0b4c4a7435d9296056c4c4827a86b710fc4a74349912e1c9c1a443398f4e0ce21acc92712790d1e1518947005e06bc4a48035068e0cac35c894c86af1dfc44d875086ab19d4083814c86a715144ec854686a319e4338813f069f242c4ad4347929e007c3f782bf05f50c7635985050a610bde4d882fa85472524014801d00360a8c1a3834e854725ec17b87271292225c01781af004e00d400e801f00360c7415181e71296170c457887d141221fa1a7c94b03ce)) (q (ReplayFast.packedGroup 6 0x31a2119cc390465109661d8232844b30dc11243f5986a089210fcc33043d0fce617820887cb09341f983f5185a0f9462043f587ea313a1f9c3f318b907465fe81d083ff2fec0ff41fd97f207f21fecbf503f50936254824d07fa2fcc2128c0287fb0ff460844a997ba129e5e484a59766128e5cf84a1971a124e5bc822b96c6085e0cc8b4e840f2bcc0c6419987d206641158217162a2bc4103419983322d021f4cadd04b72ad45634151949a0542101ca4b02a106d612d81b50406376a0dac1b51bc5096e12d83e9040637621f4c1b51bc105960b28d9d07d2364a0b2c1651b4d0ffe1ff8d9b07d236421ffc1651b49096612c8d9907d2363a12cc1651b45094e12983eb1a41094e17a8d2e849f093c1f58d1e849f0bd46964235846a0fac68d423585ea34a2119c233046a0f94624423587ea315a119c3f318c90896112823307ca311a119c3f518a908961f98c62843f087c11283e5188908961fa8c52843f0fcc63042098412087c1f28c42843f0fd4628420987e6317a0e8c1d104121094605420987fa30620ffc25903fe109460441ff87fa305a0fec25303fa109460341fd87fa30520fdc24f03f6109460241fb87fa304a0dbc1b7046a06b458c8224836f06645a2418d831a08cc10f8209162d06360cc8b4282a307fc0a881b703fa06340fd83fe879f16344a643cd9022160c22e43358fee0cd44a343a38cfa1a04341867f079a1c240a684950ee60e8c1e743d78cfa1a04341867f029a0f541eb4373880601d40a4849b06e5123e4a78291064a0be2245c94f0612104215ec897057911fe0a7837286ff05741bf447d82a60214034435982a601bc13f8068801300241ac447b82a6003a045c08b128d005600a894683bf077c4a441d9800a0762167c2cd13460b3a23cc2d112f60b2a0e1c1bf1322070a23bc94d0cb2274c32b447589a6057c34987e309fd0df61be894688e7187c4a544718caa2532237c653129911b632c894c800f001c370446b8c42252a234c6051291119e00086ec82ef05dc48f4465800a1c8a225c17908950c0e181894e86030c044a742ff85fe253a231c15f09fd082e000820a8677000c25c416382c60cea230c1610b79117e0a98068805b053c016415782ae252a11cc005047104060b0810088bb05742bb445b8c02252222cc5fb1291115e301894888ab17f44a4445382f224da228c651129902ce0598946889f152c4a3444d8a8a251a224c547128d111e004844e841b25242e188970c0108062478948835b08341008af703022bb45778af90ab22b6c56f8ac9156606b2100c201088e080455981ad15962ad40ff8151036e07f40c683ff03f6292c4b78a4c888f2b145648ab3035904ae66d812b19b9111620f80f101b511064a381f1009a02ca219cb750c5a2dda1ffc3ff14bd0f9e1f38db888630f9c6db420184022b920dbc1b7151505460a88a9888572534340865488532f143428bc6884f253433f85850cb1109660081ef17fd10765e98bc513362f1a20dcc8f0f06324202ac0550942251a20cc27906120ac220ac26f07ae05320acc1591295104e47788ed12b5104613c82fe85f30bfc4d282f8881b13a414c440b8e5e120c3a744038b92173c0a441ef83de1b544a34401830e06140a342d99296167c01742d58bba177c0a440db87ba036a102c14f08f5075e2ec85d3029106ce393888f0ead068e4a6865913c619520cfc04300c2051a0cdc5970cfe19ca05ec94703ae25ec05e418385b20b544ac400b8802100c0c1819f034e2c7c0d1800b1566066c55d820503022b32005c205030206cc5688ae700162c02201c199169110065ad8b4a842306645a341a7842210041008ae7034e06cc569440195fa08045718ad915b62bec577898315d908060d38acf156606b60c48ab6834f06240cd8abc831308042008403034e06b41ff8188880706dc546440182a22a6a1ffc3ff128e296c2508a5c87ff296c02a8a5c87fb30340038c0e87eb312c0028c4c87e731643958c5a87d70fac4a38d17066a34521f5cd150fee345a1f4cd8b113236321f3cdb5011a36ca101cdd502f2375a0dacddd0012377a0d9c19b158206d40a881b3153d066e10183e7036e066a1f3c15115390f9661f823118790f8e4a688f302ab16243284151952a022454b404592960544022815487c323cc47343d78df61d5a1eac7e90fca256a1e8c6810cfe09ba109c001047a084a1e7c78d12b50f363b78779092a0e8c0a6878712b504be3bc8773025e12540a643a38f0a0e8a1e5c921112a21ea1e4c8a5111621fa109c21304150f1e4a68589129a23cc35e8656878b22044fe887a8787133c32d43bf8cae25321ddc5890cad0e8e3c5814c873f201c1bbc89110fd0dce281847f08f50dbe393888f10fd0d8e4a384dd0a8e03ec33a435f929a23d4329435b9296187c08280d902990d461a6868d065d04164a5802f020a187a1a6c68f0d2609ba178c94b128e1b4401783530b2a13740a641eb91be27fc47341e585160792081c87b13da220a06dc22f070d02ee404880b029102be2ff8948811b24044a640758e621ccc0a44055894601544a5403587320e6c0a540339ad221446b5402f8c36252a014c2290732009e1c889890715007e2b6856f12b50076322864112b5006e321864912b50036006894906be00740178949029e006c00f8003006a) (ReplayFast.packedGroup 6 0x188e0c2818711a212dc441461f8c3e2522310cb750c7e2dda30fc94d0cfe161435c83be8c3b15a4300461b9ad221746b5461780e20b6c1b842e799b60b9c66e4615929222444a4894d100e0f1c2c48681026603440a64613861a253a307c5930715182e02f85ee8c132324463887a8b5316a422d46058842105c2f24603973a2e922bbc7810aed14664878593046210840134357903a0d5a1bfc51906fe0522083c675020e19c2004c8ad0011157e40386ff111e157a300c59312b20e2c15a82b286af1bd423341359222253c2b28335064a0b141618947081a17a427480f30cea2534340814d0e0e1f3409a85cb0b660d5c1c385ff87be252a207c40f072e0e2a2fec1d51292225c0ef4247848e090c0a345fb82f605f40a340318062051a2fcc77313ea1dd22fbc4950ee517d62bf81488aab1e043b980ad092a251c0f38949112e15522e3c94d0cfe171a193c897064d167e6aa836b0a2235846ba859e8be330a43818c2a8b270e5c2c9405f915203c445783df070e017c0a380230042072a2f7c11f0242252415e8897119a21fa2f5c1d3039a25622f4c91109d2103408386748bcb239450488e28bc70cd41928275092a251a2dac67d0b6917864e387548a8b0c942ef894707a215122efc335064a1dcc24f89468a7f19fc29f41b38dfe06ca295c94d0cfe161c1df852b08dd175e2c489488bab229445683d68ba325240ea83bb1299172e45484e50a41171e4a681d5077e16144a445c588ba05222e0c22d004d16f608783be8b6f16dc4a34265829a09942ddc7070f9916e60a4814f080116de0f380b28b6b1a0c4ad435b99a633a2035c06b08bd025604c8095018a0d6a2bcc1e70ac7047c0de40cb819602b42244561929e0c4417d8241047a10022aac9490ee602e42c4857882871e044a3849508921dcc2aa85610ac622940a1895a8b6709bc0a687070ef116c618682fa8b5f1a0423745ad8dfa1d4a068c45501a2115a2d5c40310f5083610685a993be02ba2d3cd611ae9169638888a90ef1168e176814a8b4336541ef8d968b3f145c260859b863a13141088221046d164e1ca89588aab251c22480cb0ea222242aa458f8e161bdc40484668b1b1a040a6458b848e090c200457b929e0bfc4d382fa8af3116422d81d503160a1a2bbc4870aeb225c2b9c75113e21d4a2b8c947092a11322b7c6810ce915b6137814d0dfa06ca2b4c39507a60e3a2b3c6fd0f261d4a2b2c94f061a0bfa2afc82f021e20da2abc4870ea2036405745559126076a2a7c115021219da2a6c88f0dfe1d3c06987568a97122444f874e8a931fac24484d50d7214c22a3c5c3129103de22880f7077d148e13a8522832306440c981ca8a8b19dc33a859509ba09ba2a0c90f09ca0f44137853f8b2e19da29ec8a51112220a29cc21905ae0ac229bc125024e079229ac4810409149e379870508cd04b63b78773025a0d6a292c3430682051a291c0f1083e11143bb877304620f7c1c34521829a09bc3848778826720d4099882e8a3f0f44137851d8b0e11ba28cc6f708cd139626e86810cf2279c33a416d82ce05b414044d991e6238225ec325060912ee2e6889707890fee20283fa897323c440388e0896f09241258146896b203c40881488967203c385846689630dec67440ef883e03bc1c344af9ada0962256cd451ab108d669b8d0b046912ae6708cf4895332dc66844a7996e332a252cc951951128e6358c7e87fb31ac64243f387fa0fca250cbcb17bd124e12d8bb487d72e845da422b84562e3a1f4cb5116d506660cc8b6487cb2d445b2424d841235bc25e8d56841307ec25e8d5a83f708240fd84bb1a7108261f58d4683f707ec11a84b91a1907ee0fd84b719ed07ee0fd84b519c507ee0fd84b3199907ee0fd84b1197107ee0fd84af195507ee0fd84ad192d07ee0fd84ab190107ee1f281fb0412093461843e587ca31b20fdc3e903f612a45fb43e987d2129c5f043e987ce12945e643e784b6128c5db425b84b612845d1425b8456124c5c8422b842e08ac5be42178332085c5b34199840e06645a9406982a601bc0be8068801f1e9c264815309ca003a0bcc6bb02f21fa445088fd126d06260c484d8831b062456f818d07d22bd2103c189040e096c570416582ca0f9a261c4c307cd13460b284d08a2f130c26845159aca35ea289cd671af114466b28d788a1f34fc6a945079a7e3542280cd0104a513fe66c8cec89fb335c67644fb9962331227ccc8b193d13de6468c9e89eb323465044f3846631da212c42518ed13c62128c7883a32fac0e844ef97da0742276cbc317ad13ae5e08bd689cf2f0c5ec44df972e2eb226dcb99175d002e0058b8889b32b7c103418989b2062455c44d9956a2b2a0dacdcd036908de6e581b4844f37346e842119b9637420d3c1a716dd06de0d38b6c8017069c0058b72835b06dc5aa41a789b2084411b8227035a069c58e44d9836e2d6226bc1b716ad06d66e781b4863b370418e43e79b620f9a268cdaf07cd10c66d68430898b36ac21841659b120592261cd8702c90ffe6c283fe8983360c1ff42599b02096225fcd7f04b112f66a183eb897634d2129cd1304a5093e688824e85eb343c17a83eb1a390bd617a8d2a897712e425d8d0907d6346225dc2f51a4d12e667984b799be12d666484b3996a12c665384af992612b663e84ab87ca))) (q (q (ReplayFast.packedGroup 6 0x5f40e084b704ae04844a4889700be0db212bc94b115e177c24f85db0f020bc4096405f883e017a018c03111e6253212ac8f3129907e66ae8d70836f2dd40b98b76824703a41cd82de820b23cc4a64031929e184c17f83250af604140188897129104164a588af0bbe251c4a5849f115e048c4a581050b862522091c26f09ba005203bc43316c20f92018c0770ac217944878421129e184c17d823f047a090417f832506460c6c097857b066a095412b861f1292048c45283df00622414485894d09aa04ec340867d0cca0f540db814d0df61eec3ee81f9069d00c630b821d006a09a40184123929225342f7836d038207741b784cf0992122413784030a5a1de4091875886df253409d83d10ef21464204844a820303a4080435f8306164c171c407056502a64a6868109a604ea018c59303ba03340e080a9023200c2134c40908950876013838f056a00f4018837083f324840bc41b7928e12541a9407780ee225c4a4418d8462164c01341899976050e6678ce48277253423789df08e104d613783d103f101de4a7861305fe15ec4a6861f0a820c944a3812f100e252409a88ad07be04ec4a786130af604d44a68949100e0bfc30f8541064a04bc19a826900ed04ee2f288e907e22484434813b0dfe185c4a685890dfa087431b8142827716242b38839090626e4013838f046203cc1bf84e30ce101de4888cc70842253c2bd841b18f6319c5ed8bef176225342148b9b1716073c10082ff064a2b64559814109ae069c00584df09d607444578639172a2ea45de8bd317ce07fc21284f916c22da41b585a100ee355417d8d051a6233c46528cb30c2e0dec2f8834709fa0fd42808c73190e326c6578cbf19a633a467e824f1a7a143c2888b4b07ca2e045c98ba517722f3c5f181fd043e31bc6418c99195a32ec6678ce519f20bd469d8d4f1ac206246ba88e1030a061c25b8d7d078a13040c584c303820c7409d821106ea08dc1f58221094210c41f984bf094635c42528d5d094e352c2558234831321ac4688d7d1b52167a09acbdb17de2ec44a6842917362e2c4a481cf0402253c30982ff064a2b64559814109ae069c00584df09d60744403857b0c3e150420d8c67128e31ec19a82fb194a04d4100894f0c260bfc1928ad9156625344a481cf0282201c2bd861f0a8210a45cd841b18ce2ec45f7812f18f60cd417d8b8b19e232945ed89110c46189421085ef198e36a45b08639038206dc5ca800b09b62ea42758bbd03a22f4c5f381ff084a13e45a581ad16d20f945c08b93174a2ee45e78be303fa08946398c87193632bc27d8269030104d62f2800911d215140c2818712422d8431c84b716d22e541b68ba903162ef40e08bd317ce07fc21284f916960f945c08b93174a2ee45e78be303fa08946398c87193632bc27d8135129a18ec26a85ed07c504d64a7861305f606140c384b71afa0fc4097836b0b4201dc6aa84290af6106c6338bb118f60bfc19a8d051a622e2c6788ca517b632cc30b837b0be232fc09d821f09fe0dd4637850107d6320c2508c9907e632b42518cbb094a33542548ce919ca33f467c824f05ea34f469d850f1a9e14446b08d750982130c18e8211046e088421884bf1ae235746a582350956129c6638555026906061b585a100ee35546828d311966185c1bd85f1197e04ec27e821f19a60dd42808c6f19d20fac6418cfd0942326412783f3195a34f42518cbb0a1e12946678511094e33942558cf9046a0bd469d8d4f1a9635846ae8d751ae213441ff859a828306240c0818c82772dd45bb813b028205cc01a838e84d3242c4a685890dfe13541af883904d211bc3bd885307ad050e01a8632825f253c309857b05fe201c0a1836f03aa175c4a6894911e622441e383e301ee04cc41a8073022a053406885470316252c0de81e103ce251c40388f3026620d408a814d000620bc19a82e30a820f44381812f055e0f7c15b863086df050c403861305f6070c0df894b077a176c457836e85e30274178451b91e625321afc94d09aa0d7c22886810cca053428d85708287253c30982ff064a251c403857b066a0bec447852b028605fc4cb817b02fa253425b88f30bca108c291860b129622bc2e54523838207542eb8949026603dc193826f029a148c4a54143828623cc4a641438a56253c30982ff0af618fc316894f0c260bfc17d857b100e223c2958625129625244878421111e0c944038335129a16240998835105e1c0c37b862f07de238431b863107b20f7c4a6890b120a251c1b6840302861ce426485af025d050e4a6894709c6050c0a686810c6918fe2f283ef07e225342a285411296253444788070c7e2534447880705c616244a4463f8c7e16244a44523892a148a2e5c5db06d915061928947066a172c2a085e28acf159c3a9463f826620d441787030c5d151645785448c7715cc2b3c78104de1df426e86750d0219fc341867d029a159c4ad463996c206dc5c28b69169606b231bc94d0006053435c80f68c6b131c23746318c660ea41d382810c6118ce013838f04520ad40748631829601c4157462f929a0aa415881af056a11bc01386810752053400182808c5b201c44782e30bad18964858905064a251c19a88af093e177c311826f11c2137449084490ab60cba2ebc5d7129914ae29588f312990806101820102a1) (ReplayFast.packedGroup 6 0x11e610d830904f20aa2093c5030bb214d2092c125024e051a239c321066511a634081a2889b1e7c3d0814885cb0f6407681ca85c30b8417289588893110c49581c2847b08f412081468823253c1868410884f0c341b842f985f2253a212caef0ab22bb20c4ccb306f60622211c94f087e07b220acd751aee00cc6aa8d5c87e31ae422a43df9ad20d5c6b5421782a2080c10b8375045610cc5b043d792960784078815885df253c18682ee87ab1c943948148879f225c2d543b18d02137433943af8e4e21fa189c94f047e0c4417bc2f706250e6e447888286df1be4417400b84062d2c1b7800a871734c44108d3284072c441e78b128353365c2d081a882a30544246820286ff341c3f78d0486df06b40d341d583aa175c228435981c2037c226435790ba216c0a6435387be0f6443e430b823e048443d42f187be0f6444142c184520b5c23c42b3861a0c12139c22f06420b42106c5c30419095e0a483af0b3a0a5206ac0b901aa1122051c5b1129d028605180a1089902d622780b50899095648885e4844b244421082d0834b13742b74047832e273c0d2400d801a011c016421d86420cd413785e30a410806271847a83d3157c447854d00e5077e35c84890655073e19088af0bbd06a6457894a834b253433f851c832f253433f8587077d064e4a4889f0b120c2a0c6c6b50d7e0cba0c0c9490912225c201810a826322bc24f876e825f1d44098874e80a3252c028894b07ba03c408e81ca806325242e18030825b1ae44a4410d88a204342384105928e125403d40d781ae034c297407b928e13a41a9406b80f601aa07dc6850275039e2ae855b12b5038e24b84951296079c4a340a784de16b40a6405b870e0e3c114805b029502564a586270b2a07a2039c26f029a1bf43ab4067921e14fa01ec5e10ead00c64a486270b0a077c4e38468801307842b14007929e184c17f82fb0af60cd4097803103aa074c0e6894d1292001c01e832506360c8c4a3800906460c6c0f081bd0232047c011818b00ce204c454889710fd019e20f80f10b260e2c2e082c106b2051a004c94b0a8e22bc2ef849f0ede04b4017847305e2038c314800900e611c447788ed065d00f601881cd03a604bc4a786130af60bfc19a8095006225340e681d3025e253c30982ff06360c8c01e88a90b26017c03388f5014e0dc2033c03103aa2fc45ed894d08522ec45cd8b8b1292073c5a581ad034e08044a78ab30c260bfc1928ad902820fa45c28b9517522ef45e98be703fe002c26f84eb03a215ec01e88af16c20f945c08b93174a2ee45e78be303fa0894278812f11520f7c18d8323039a074c2c98007066a0bec67885c70c0a17040c6838f004e03b416182c1198e019c1208359028d019e4548605128e25342148bb117362fc463d8b8b194a2f6c633841b07ae31cc27c8777190e125424d8c9b195e13ec0738897129a17541ab847100ce0efa073c359028e008c0de83fb1b52060204ac94b0a8e22bc192831b0646095c4a3407381ce03ec224406d8c4e0532033c4cd0be900f64a688f30062253c30982ff0af600f4097405f856e0ad4013403d864a251c191831b129225340e681d303aa0cd42e385410b2618141b7852a800f00c44a4812f129e184c2bd82fb05fe0c9418d8323000e05ec0be84b7064e252c0be817b034a017c0ea8949064e06940d481cd03a600f44a688ed011a23bc4a38335031e064c0ca819700ce064c4a688f50c2e023429c8161084e052c039827306e201740c185fb02e200840ad40678a56137430e890f0012136c2d287730ef20154389819102b60b2c0338182807b05fc2f28423129207340e981d5066a063c0c985c70a32243c2b487790bd61804137806d06fd001e4a7861305fe0c944a38323063600c44a481cd03a604bc2bd83350a5a00c4309812f020a09544a7857b11520f7c17f8323063607340e98593064a251c4a4894d066a0bec2e38095000e1584120823d0bca10841c7821d01e600f4054814702a609bc3bb8495093605340e4829509a5001e0e981cd115202542e383df115e251c0d281a9129a075419a83d70eee01540e580f3000e13743408678800f06a445788a907be069402a81cb01e60ec424a8949112e171c09181cd03a6164c4a6814d000a0acc24a85c7029a001445483df024607340e98593129225340ea89050842009c15a839b092a225c45288ad082a17543f487e507aa19e400d853b000d0e6e30b8371029601cc0b88471084a17aa159c5e50cee0fbc1f886850baa009c30b82b502960acc2614105820a0e6a296c94b115e170c12b44db928e1df426d832f0036156c0ad8055089114ae13787730ef21254290818c8a47090411e85fa89b70cbc1a8855b000d095e24f876f025a0b64017836301e6108412b44d382921bc423344c382e217aa212c68505c50f5e4a6876307a209bc0718470873700c40ea8949129e184c17f81cd03a604bc2bd85c7064a251c191831b129a0cd42a08593012a1de409a826f08420dba1bfc0a9085606bc1b8436f815210ac01381af056a0dc204ac5930a3208c42f283f1004d00c64a7861305fe00c42bd81c31296151c04a42f181e6108c42182578462183a071c0f501c6112204ac94b115e0cd419285df128e025424f82f1025900c64a786130af60bfc19a82fb064a251c018899702f6)) (q (ReplayFast.packedGroup 6 0x179632f813a82ab253447f81548bbf174c0a445398e4e14e22e9c14f06e5042e4a48489112e042a29ac1ef037913ee4a688ff08a3162422844998ba6166424c44db911e1c9c44244cb899608020afc15f029907b613c81ec898b243c2f2438b8c7e05321bfc77513961de212cc49b0a6909360ee81c0842f1a0433f85b50f0e0532104c4c50441080e5c58ab3042d06a65c58ab30bbe136c10441518bbe2e2c55984db0352080c1c5837f0be20544126825883f7177c5c58ab309b607ea252c5df0949137e2ef84fa868f177c1a3449395662e2c24943e795662e2c1f3419995660662115cab3171608aa0a0cab302810dd65c5837484b72e2c559825a883b2e2c26f400b9716002c5cb8bae863b107418e4221883a0882326c5df1959192e5c58b948c932e2c5c946478bbe32ba31fc7090a42272c3ba43518fe6126c3b7427786a209dc197433386520cca2c6c67f0b1918ee3f981308c7318141c446378b0611ca31ac055039518ce447880710f518c6403839a895712ac63d441d9b7610846de4171977e10720b6c16d02e2060a2dec1150b790cde228833708e118be4a7831105f5189603f849d0c49169e26083f50b4d12862aa8d6087e712841f94069810a09fc034462d929e0c044d482fe8c57253c21d80a28c4b01d42fc42079566081a311c4c3190d187e396872f029117764478836840f081c0a0842515b508e62ee845c8433086414082390295187616d807d059d08e601a8238859307f45e78be280b301640a542c7858e26b416441898312158a277c28105820b3403e814a821b10ac08641fd89b607f21f9c4db07e507fe26d81fe8447136c27741d189b60742105c2230415185640988a91105147e4a684d50a3d01360f081bc805b0134016443988720022309c50d026604540a6403b85a200ec163460f882e1084473460b91ea1e6c471449990161262301cbd3083a10a43014605874e0ea40a5460196ea191c5bb435787520d5a233c0d108ce115a2ffc94d099a1142002c00502990d5e1d3835680af015c1c8458180fe023c2df85810b3212d21a2c121068917d62c2867f0c4e11822f7c53111bd0a6e4a581e1023e0a6a2f1c6830ce5136e5f885cb17dd069e26d81a70bc22da20d3c1a7170517865ba8b7716c226545af45df994a14c465145c5929a23cc22845098a1214d225ac4b50b8910de21b85db850a028a286c83113e620d2285c50b0a1a05222ecc72b05f5169644189eb10f1036e06d83dd045e26dc1c4451f929a23d435c85a48a0b253c13c83210a090e161c281c08a0b253c11d851e821b04340a642d99296127c16c444f8d9a1414227421d8d0219fc10e453383de078433a432d915e0cb2298c291129d11fe040847e8a3f0c2418142d992961b4416c407b928e1fcc03d417182d205c4140447f880611fa276c8f902ed139e27684e7178a2f1c5de899b176111ce479882e81eb14cc07a85308517253c145847289a7172c30a44978a3e2532129c253092d087e12984d283fb07f410f44db834e2e1224bc49709b50fd624b8d4e85eb0bd46708cfa84670fd42f8823318f1175e1fa8c7489870fd463942f585ea130a127ccff049d175645b85fe8b971b044a6435d864e0d7205dc091017512e6049881d07a90b9622184b88237046c1724047808e25322c7c3210bc515864cc856089671cb42c7428f8f4a12ca093c72f024d095e0498256845b05f4147847c84270d04145822d04250fa626b83e88b6309e4139412f912e04ba2d7c6ff111e1d3a2d6c33505fd16ae24287548b4b15fc22845a1929a13542cfc6b907c5166e67e824e805f127c01741ab83560bea2b8c89709121d3a2b7c79b11ea095224cc58308b9049e24c812684af023c03f82568a971bfc2a545018a02134a2b3cce50ac7130c67c82f48abf21546b5401b96ea006c5bb417596ea05d45bb40b7928e014c05b406d8c5601b2233c1130299105620a84c0817702ec37c84668957323c4d58c90846b12ac11a455d893e1dca21ec43d129d156e33a89e50ce5033e2c48891105d03262c980c9019e00d21f8cbb108522ee45e7438f929212241f8438d87b20e344d1838e8ab3253433f813a883b2f5420e8bb11771155624b8d4c8a9b0f641c3438f87b20e3a2a3c91111d1151616689a10595150615889770555086610c814a86af0d5c001814a8a77252c0ab897302b114e644b88848a5b07c40e5452b88363262144c94f061a0a242bd430f861e0f8a28ec7ef04f20c0a159c27906420aca28cc9490b12224422a4517929e097c05144b9887612e2153c2a7135a0aa2287c94f05de26a420845078fce1fb44ad43d58e060f54233420986fe0e2c0a885f104060822280c37f0a0108d61c5837f046912be0d484ae897f06a425f41fb84060e2c1bf81510be207ec6af42f586fe0bd226bc20309ad0fce2f883f2843f17c410f43f58be20fd2279c5f109e506b610181ac834f080c0d344938406054424943e7840605441f3419982a2080c0cc422b840605441154207840605441034141840605440a0425b8406054412d8bba89bf002c26f44f18352145a0b2c1a902c913460d484d087ff06a41ff44c18352130226dc38b0a1d134e1c58506849f0dfc127425386fe340c12944c3871634ea24bc38b1a79114e3f68452891b051c0f2822d058d11ee08c811d028d) (ReplayFast.packedGroup 6 0xdc33983d10bf20dfc3bc80550b6d026603c83390f4e07242cc894d052a252203fc531129e35f421f87a700f20ce43d2842305fa0bec3f7807f1402079c4a384e90a6607bc0f085e9066a0264082858d129901fe4a78d7d087e0bec3f78335023e01fc192894e80ff251c274807f05aa113c2a88553096a15b2052c26f0e4e142c2b640a1938a1d4a04cc099013a15b203fc1c1129a172c4a484030afe0a7a03cc94f1afa10fc3d38a010a621e9403f8423014a35f4298894f00fe108c397814f140209141d983bd0142120403c8055093a02ac248829b1296079c08d81cb096e03cc1a88807015e24ac26d40af9afa10fc0f3894d025a15e401b80b3066a1de41e8867309c20d8c2d940a581460bec19982fd0fde0cd412c894b03ce047c6be825912960f6415f84810e5e07044a685cb014a01543bb830703ae1df43c0877f10da218c45680f500aa172c4a68d7d07b204f44a48181015e11dc14e8413085503d629d83d7021502964a684810e5e02946be83d9129a21b443188af0ea20ae414d81cb0f020f4408540a58ede029424880f506c616ca215c4cf0855042e079867309c20a7408542bf89021cbc49582d5057e201c44782b911090d8e479819686a335f443182b90fce1fb44a68d7d115a22941248531025a16d43398089020e232c2008471035e117a03ccd7d00fe01e4500894f0e5e09144a5843f0f4a1e9c15f894d029e09242bc840106a235f4435886707c10d463e3876e857f1cbc16a850883af35f41e8867d0d0617e443188a5115a141c3a840799afa253c03f8245077a0924397814f087e1e9c50087a5115e075c03c868b0ede1f140f1855b07a225320f1c1e30bf606f212cc49d115e0c1a083cd7d10d6219c1f040a1929e35f4122872f06a221b412c407f829e01fc4a78d7d087e1e9c50087a5128e13a415f872b048a09241de83510c76126c3f988a5115a21b4435886712961ddc050877b0efa1e0408381bd129a10042fd858d11ce19d43648412857f253c6be843f057e251c6be86a110da0962083c9470fe607bc0f08363020e0a72350c9470d420c844a746a18e660d4214cc1ef03c20a62231c4cf08c51a7e38182ae804b056401281ca8cd319a443e469d85b60ab203bc0771291167e15781af0b3e253234dc58911e620d20aac15512990cce199894e838b223c081405780ae0e1a087c113021e0712165c2310e220b2a18ac3150812086c15844af895a12ba12dc25b03f91a660d780fb12991a5e673856283e303c40f8819c8d2b162423946938d9a19c22dec0f70b7a0532334ca0710f5180e5d28bbf0c0511464a686b908a116ae39582fc8a9b0cd417f403b864208bc01d425b840e135c5b48597174e096c334894c89f7224443d44cd8f0216aa251c279097110ce63384a28697253426684fa836f0d2c2a6416b96ea2ddc4a48433129606dc0b5469188062212166c2cd066a1dba335c5fb0099190e4a688f308dd05de20981768103187c040814883f30ffc0fc866b1ae518a63f584890a5d152e24480ae82ab13340aa44778c8618a429d44578fd6152a088c94d0b0a115c088847688cf119c41a416b82d6052a1d2c891100e20ba1d0c3a5074225620fccd5506d607e20bbc17712b501de03b8b4a8abf157c6b4445b8196035422d407787d2165c03b862484d7014c194878304d5163e3c0858e8d0b1a041e1457d89861a1225ac5910afa12d2050c9470d9a0282347cc9b09bd0e6e393839a8d1b0fcc214894c89272534249842907e5128e63d841b0945085e3c2821687e32e941f842cf81060b3a113c22703691a2e24e85088a4309bc1c5434d84de148424a8274849f0d3412746898bae321a00fcaef003e2bb2108c211046d08161f881fc8143251c27487f301420812343c14107c91a16643867b99361922337c30905f519b611a84bf9a9635746bb84c102ca084411b8221097e35c46b9836b0cd73504256465798ce14722c0ccd519d114761fe841b0b0d140e6b483571ad50a8e4a78999054513ce28e894e84b31ca428182588627024c2c04233929e10fc18941d183a208ca111c22309e5191e0e884f2844f0c741134211863a084226fc64709bd192e3238cc08c93191c65f41a7834e192a312cb810c9117c6335894e8bb7176c4a744b98cae253a23fc5f1128d07b60f6894e80f301e43124437886e253a227c44f128d02ee03c847e8103020405d4091812212e21eac09101260f52218c431129d080626482008237046c4a5466b850a0c342bd41438286093a182c43b060910c6146843b086119a62148bce8ccb253c13c83090601198e49088930d7e114a1cdc8070735198618d89588cb7139429f814c8b17110c21d88f511c10a8e190858b054519664ea819a8b6f0cd42db4657864a0bfa326c3f51ac10c16190823b060910c6218894e8a5714ac32646559906161a329c27903060b3a168c27903060b42066c0cd019107fe5f381fe8b2f2dfc324458799321932230c597109e161c33f846086eb0dd45d3465186ea0faa16cc32505b2251a218c32505f1088621882208bbb1bfc2ee464f9aba32ec6a48ccf0acd07f65f181fc8c7f1ffc1cd45f1810602ca285c4850ea10bde17b894e869b32f4667837b19c9081628581490936081213bc34d04ed0c1614683110609129637f888f11fe20ba251c4a30949)))) (q (q (q (ReplayFast.packedGroup 6 0x147a05fc681017d102e64e864887d7327432543e9993a137a1f2cc9b0c950b062eb8c88857f130c1f2415d82ba2ea2005c15d0015069e0d38ba8852f069c5d54283834e002a0dfc1bf07d5099e0df8ba6840f081c1f441f1840e135a0a0c14107d101b604d806c83c709e423e419d8b7e06720e3c245052d06ae13e8266802b0c9400a40eb8e5612ba049c7a10995023e047809280ef1624252406d80da1614303402b846600aa02cc44d0b1500b6221894e805725240ae84bb0b9a2f6c03b84bb0a7217342708bdb02ba102c0e881ff03c6252c2e685cf0b92253c01681e70622062c0d58443086a10bc14185310672021c1928069057e08f429180eb038e00ac0e6841f0c3a194c16081f107a60162141c5cf086223cc10081c911c1078e24e8b9b175101de56c814100ee120c5d581d103fe2e6c30141ab8b9a062c183838503c6148c14181aa89c32f6c0ae8adb081605040e8807703fe2eac5cd86028977057425d8bdb0a921c9c25d84f3129e110c29d807702822b64270894e89e714fc44b887b040213ca2a4cadb028201dc2418bab03a207fc5cd86028a7f12ec4a786330a6214fc29d807702820c9456c453f88860be229dcbdb02ba120c5d581d103fe2e6c30144bb900e24ac25d4539929208cc193451f83fe074201cc7330a3d00be017894a805b00e408e8241005914d60a084d68a3f126c05d44ed81e2036a24ecbb108521272241c00b1756139a205c00b09ce2e6c5d440b1816213b21b9c659070505e6454863e829f252428f87a100ea1e7c4a48403089a237446d89ff129a05e43d0879f089a053c4a4843106e6251a0bcc483112e14e40bc8573115a09dc09d87ad0f62102a1f3c3e70d1914b663d8c830a5512be2ea83b306d907ee21d85f0835307ec0d48d72886f253c1928410874f0c3421b4115895e0882084c109022a19e2062c0c50edd0e2e274838a82bf35a46b5885b074e057c4a4450b8842105c471444f9296014c1ee844e86ef1ffc1bb447d896e01bc23e4509913e029a27bc33506010a5e21f82b2833b166414b40fb81f606721ddc94d0d720eea27ac7eb025d13ce40e81c9103e174a270c30d086d11ae2f985e710f50de644786f706f1044e089810908d513363f7857a87cb13d427b84ab190d030610383e4817f19fc1e884cc80fb030403e80be89b709bc266c50b00e5113e4a580f10a590b562668781090a113a0fecbdb05aa07f225acb690b2d128e4a7823d06220bea032c14b050208a41588065004d016e012805b02b104be244812e893b2ef45e94499912e152a248c359040112362ca85f488ab31ec20d8654805f22bc017415f8c02057a1c0c24508a908ae1c0822a89031c9c1a644778636058a12dc49504b5119e233894a88a7114c4a440c5818a1de2239c94b00a611c64a580ed08cf0f740e544659292122422c445f8992187a22ec0550baa18640e5402f805e252a1eac8190e1a0f5222bc89f0b120e3a133c40504cd115619084f288a7122422a420f890216ba105c20f041501c6038869c889f27cc3a8444b883e1232223c3350c590e460a5802904520e4447888070c0a1772133c41704cd10de251894e88571c9c22b43f181da0b7a1e6c5490d7213544ec8628873b2524244819287171a4c29a86708707139429f813507150d8e4a7828d0ac1057e310815f02d50d460d782a6860f17342e1818b009a252a16ac17f129a2e6c1f842d183a6112a14ec807053904ae4a485c300da16a2064c12b0006032215fc94f064a199202cc05901d2052a15cc9490b12224411c840308cd0a7e0f786cb0381068e267894d034609dc47d889d08a50a76479813c8537229445685b48533012405e4293913e1a5212dc78104e909663c085f681fb03f44a742398b122244099407b80f606f2115c383039501ee0f7807a84070284267826e83af201c1f040a181421d5a0e2c323088d06fe10189488303172c35781be82bb069c0d68b4a82b708ac12d41118222252204cc5571291024e0498098827b239c50088e080d70a4c0c3806a825b23bc33140c98192336a00cc66105a10046009801102d5005e00c801702d503ee0d788f501f500ae4a5804902b600ac05f411b912e170c1b64041900e0712011c0610046010205ac0b5029901660ac802500b1042e4578538820f03442de40fd896e10da04cc9490806225c04c40cd8f020cea064ccdd05ce168a063c94f087e028a023c94d11e6011a057c42b129902ae4a688f3079a160c32e83be814b012c13d403581920334063803480f31f2403c40998afe0e3a03fc94f087e0914199407980fe252c03c83390932253203fc94d00f20ce4055859101fa01fc1e8826f025a133c236407f9afa0f6408f807f0e56253c1228099015603cc03c83390b2202bc07e8a01014a1a0429981cb00aa17e409683c31196041a052c079067202ac2c8894f1afa01fc11f82450e5610fc29880a51afa0f6408f807f0e56253c1228099015603cc03c83390b2202bc07e859d076e1e9c0e48a0100aa072c0f3853301c6251c2c6837f10c60e343df86fd08e60e7423240a58eee17e42d688630fde029207ac30d00de0aa2057c4e909c21f144a3826f03ce18d43bb40ab929e35f403f824500f20ce40ae84b70496092439587a7039228043e582990b0635f408f843f0472117443681bd0cd6) (ReplayFast.packedGroup 6 0x88432382a318f6106c27c8187030a00f4663843b19e2105c6aa8cb306f610dc18680fd068e2b6427e8535034e12740ff84b106b6166c12983f7064e0fbc5b08017096a07f41e08cbb199e159c326851505d610cc1f986510d0e2d2a01ec03d029e0bb427482a5129e10ec02e81c3007a0a34393889700ae244447a80a90b8e001c0f783e9021e047c090836d09a61754091894f082e1fcc132800303b601ac1c8405d807a053c4a7828d0ac2225c01e81db129e0bb43f984e9051a158401e88f5122202a413285590f721edc244835480af208419f8076807b00f43d284b2807b253c146843b0bb6159416181b7007a0aec19d894f08760a3418682b10ac900f6152894f087600f40bf8307090d00f617684e9054a253c21d8437051a0c342a68897007a054c02b894f08760a342b282bb0bb61cac18683f707de001c156854103de06bc02e847b050e172c1f14057838606ac24385cb03161624479880707d2032c286403d929e0a9421d8403090e06140c380fd00ae100c44b81fb129e10ec14685650586176c395841705da1f043e1806508060a944a7843b05da03e44a7828d0876159415d82c3082e158444b84e9129e10ec2ed872b07ee0fbc50483cb01d6249c1c380070a820f2407986c90e060c644ad832f026e00f207cc1c30356231c2e5880703aa03e415c4065879e05541a9838701e613a433983d10662126c0e44057912e0bb4274894f08760a342b282bb05860c342a685db0e56105c1fb83ef122203ac1c38057055a01942dd80f3035e000c1d8814d0c12156219dc30d051a0a9421d81c3035623cc40381d5019e06bc34f42b191b60ac20dbc2a50876105c176811f067606dc124824b122203cc200838a890f225c0e181ab0b9614642c488f3100e121c28644f1823e048433444c38dfa1d621b7c80906dd116e22d858c821b172c2e3810c88b310841c3433b82fe10e2175ccf11aaa32cc07e84a71afa19b2158c3ef0e4e0ac446e87a7079d076e3938576821b053407c810c81ab076c19d40cb81aa032c22c4155904213ea088c2310261043e08c8185037903464a486b9021e034410540d99292162447f81551292100c448811081a7034c06c42e985d20bac4ac44b98ace169a095c89702550bb64a3894f08760a1418684b8819335546ba8d771ad235ac30d8d5d07520322173ccb30ace1a5c66d8cdd05ce129c17684c30865134628084d0895b06d425644eb82822d2a273c515093111760da845c89a30d6c26844df98f6106c27c44d18a22166c0da84a1095b089c6ba841c893306d46ba845d84221076260815085eb339417a43f5895a35ca18ec3f50a250b261fa8d6285071554289423799aa33aa111c28309d5088620e84ea84130a0c27341b59b5213c20aecda909a105466d4820881831fbc22182fe801705440ae81ad16d203043128ba502e207fc311867b19a633a42cd85551ac22ee41648c6f1906161c65d8ccf19ca158c6a48d5d1aee0ffc110800b09ce088c15f834709fa140428a8165036a0c746e941b5836a08dc221894e85971514165409f8842137a036c09f00d90f7e1ef894e885b14e44a7410b8b86042a022c045129507ce21681f288ab110c2ec4409893225221d7c8a9075d0ac63d282b083f707ec4a742b18e16024415d82b0802f004400b80648783319c22a43318fe61dda088c0d101ee04440a6427584ea11743bc4319920e178a06cc0d908b10b46307802883e70f04204831905a101f6198805300f9020e04181f28757164c1f841d98e121dec0ec40c5907a0312038c55f0756076c03844b198ce31ec20d857c88ab31bc22a40058c42180400243eb998e12c40fa8cd287cb331c1bd84fc83eb0f940fa83ea8883251c043832508810f7e19282fe80d710ec146862f00d608f2166cc7b0d120f7a165c2cb059913be19082ee87e30d0c1f8446f98e2320c295439984f20c94277422984520e641c443fd86ca0d8407a43df883619ea002c00502d50df6633865707fa0faa073c37d08dd01c66b48d6b0abe0f7c42c80e680cb01c4032450d8a1a04cc2de4539864214e229dc90f070514e612282fc8a5f1fbc15843818702253a105c58d0415147e56c86871736194201bc947065200dc123420b87860532059c7e70efa1d4201bc037016502e6637820a815b02e4056845889db107c27642a592921624152420b8582082a279c94f04f219ba14cc299129112f611f830909790a662c4829889c3086c20282a8851f1c9414741eb83d6053c47440c981923522255ccc7199d114e24e8b9d0c05102e21d84d681cb14bc072855a87d307bc36681bc834725340c681a2808b0f74022428f8dee0a3a1d5cd6910b235aa171c68f03ea0fa211dc23b129d082e33d840b03eb12ac641404f928e013c0fa41a192b206841d582e2824b082c09242999292227c22940c3928e030c14c44df907618e2103c2070b2e18942f080c089af079c0de4377860e0dda265c43f0691130e1f9816b0ca103262b180c919c901164a5805303ce01120ccc94715b210940cc44bb96960502257c72b0601129618684a484770c8411d8664894b1fbc0ef41bf969606fa1cec6b9073907ce02981f2842f085c2c6427b9296056413d80e900920a02241c94d09aa23fc22841418282165c31285e10d0d099e1338b4a88fb0a0c14b84e7093a)) (q (ReplayFast.packedGroup 6 0x97410c8013002201f414b849d03fe0afc1a3804903ce2b643438b9b00b310a45d88c67174a081463780b909fe19441f98657197616042cd82530a2206d41138151098235d43268567053a12aa024c279061a0294238837100de091a014c807054a055401480690e4e0c344a48049099622a417b8175096e0c9c0bf841106460e140e9831b0b2603c420f804d04f201640ca83d307ae06441c9816d00aa0b0c1654049854a055401481e10e4e0c340d48949083e03c4024856900b2016e21f84430b49016620f817f082201341c2831b0646063c0e9835f0bd500a600b8727054a05544a48029121e132c45484370822251c19a858f043a039c29d809d076207bc36486d301e6211441f81c104ea1dfc3be841311ce043402f4029973633c46598019083631ec63382a517b62d2c0d68bb10852088c32384f9068e005c393830d03520dec4a4889702aa069c24e81ff096213fc02d843f088635f443d85a500b2173c2e48339198e00a447982d102d5017e490817680b732cc20d8c7b18ce0a945ed81ad176210a4111864709f20d1c1bd81a7093a07fc25884ff1aaa0dac678872704f20c3400b82f702fe10dc208894715b20cd418d832302822e9410283c1197616042cd825300b602a4013805f04620b0c1258131198e35f45b0810680bf0cd4659841b18f6319c1528bdb035a2ec421482230c8e13e41a3837b034e12740ff84b109fe35541b58727002e1704013805f04620b0c1b88131198e01bc5b08147020e03b41c68d7c81530e541cb85930bd60da4134405b86460c6c6aa836b04f20c341bd8017058a0adc6638371199e01bc2b3864d09ce35f425b81f307b20eaa00cc8070476006202cc01709b101262ea88af00b500a60d3849d03fe188c1b58d55115e2d8420d84b50cf62e941ad82050b3631bc1298c830a22161c0da8cbb044e333c25c8150800b23cc002401982aa252400c82a503c21c9c44b831104660c9c0cd84cb088621ec178841f01e2173c2e4805b00b206a200cc2331292005c1938b611afa055407d8cc708522ec463d802b083613e4393889706222d2c0d682a517b633c40148cf11292055407d8cc70e4e0c44152802d00320a4446788c5091e0be44a380491152163c10e838303de0f1c0e04049854a2f6c4a48017064e2d846be8c7b0056106c27c85a10009006600b801911e6131200cc2a5002e00b44a4832702aa03ec393804902e623d428588e3003207bc13c8006803323d4152831105ee094412081c10b8e02a4137801901da0794003865f0ba1006615281c103a605fc2b481870baa0f6c1bf8231081e00620c3c1c505be016c01a859305c211da0b9c2a502fe005c18882790822001c18d832303de07040e9859300be23cc1b888e3035e1792024c02d086e251a014c61510f616946aa85cf0b9217541b5812309b20a44226861719660dec1a38b9b09fa069c24e81ff11e6183c014814b02d612d45d28205059a0d6c2cd82530a2206d41138151098235d432685670b12333c65d846f07e6147c0f3804906ba05cc0c341a984f2185a0cdc2f70a4601320c3c6b908c900161b58d55169606b456c8141052e12740ff8429176231ec4a48cb30c2e0dec1a38b9b09fa2e9410282cd06b6166c12984e70c9a159c6678cbb08de0fcc35c80af000a147a07dc233002e15bc13c816f12221c9c44b8311054a03ec016841102fe0c6c19182bb058a106428d8371062a101c471806f12b21e9c3d284a3080603b41d78568830b079c23941838f4e1e9430f83ce82ff0734126417582f6013207dc91111be17bc3d387a508460f3a042c11d1322084c23d8085045a107c07885fb01f505be381821b0b1223cc1d2416389fa13420aac949112e04842c4838e826f03a41d482de821f2dd45bb817502d605bc1744107996606b40d3849d03fe12c45d881410d0e2e9410283c11976333c11b82e70b36193412984e681fb25242c4838e802f005c4a440f9866a1042075c515097d039e12d83730699005e15280e7002e225c0bf8439129e10ec4098307075d039e073801711ea243c05480eb054a039c00b894f11ea02a4146890f102607ac21e82ed06c60c1418882f90386115419a85c711520d32075c1db0e4e0bb40fd88a906e61482005c1a90015039e0738821067e0a4c38180ea80fb12ec25a8ad902d6079c03e40e784fa005c15280e702fe10e40bf88a9129e18ac21d872b06ed039e07c81fb01cd03e62c488f3074a1c0c075c01711521c9c479827d002e0a944a7843b061a159410e85d10276070c0d783ef054d039e3938897002e22a4487825704fa0bb4152894f08760c342b28335043a163c29d81ef13aa043c0cd848101ce185427880fd030e06f2073c40504fa231c46d80cb027606bc1b882a7056e0f5410a85b907f5032e34084c7027502960b680a5050102d61ca859303060c7c138816280ef037409d406b9696081a01ec03d021202d2032c5cb020d015e12382b2807b1a040734017807a005c47a82a5129e10ec0e185c70356015a02ec3a1035e017c157405791ea172c269858911220d2c1b78402807b253c21d8017051a1594152843b0386074c18d8323039a0a340d588f31122201c2c48835074220bc381830d0676075402f81af07da0aa200bc94f051a1584215894f051a0a942b08c6717b605fc2148b9b1762) (ReplayFast.packedGroup 6 0x4cc41a82a503c223841f081290cce00341e2811f076a0122006c077080500164a480050856253c4a48007001a0c34479836106ca0a9c0d78450801b001c13c800d000e208400b801309b2252414981290e4e0f3c06e88f308a100361db80c6800b005c00980071042252400288f511c21e843cf82330806225c1e24005929e001c00283b5002e25240098821003225240038005085e10d40b7800c80331624479889109b20e941e281290806208426c80dd11e61142006c9b706820d0c13c88f306c20d9c1fe803d083211e4292823d02da1a640068101050100164a782a5002e001c009829d06f6331c4a48cb31aaa20845a581ad17b61c9c00c82a5002e001c009829d0e4e331c4a4802b10422f6c19e8d7d0b4a22bc5b084df062e09e46788437000900666a0858911e6224426c883502660e94185832d02522d8402481e715b205043438297093a07fc00b802b09be0d1c27e82a517b633c411985011afa2e6c0214013805a253c009830d04f215ea009c949112223cc2c4894f005a001c410802903ce251c02b85310b42233c009830d0aca1e9c27487a50b5a100c00c823906c20d9415d854080af252400b88f304aa1684009ccc7054a2f6c5a581ad005207840f38ad9028211f414b849d03fe137c0098017129e33c40168d55000e2524659827901460dec1a383b709fa35f402b83b7129e09e46aa834306c20dac1b283fd047a017202bcd410a02015c2e18b610d0e2e6c0214057800e20844798949047222442c480d0808710a45d88ba5040a0b341ad859b0942145427381b502be0844328815107e61304638852d0c9e35da014c01311e625242c482a5129e00b40038821005214c42d080a300c2010c186834306c20d9401e8056808708e406781290086062c02440439292224407e40298026252444888f30b120a944a7802d000e2084014818b10e221a40de81c10086172c0ea805b085617fc18884030a4e16f405680d305ee1dcc120833503ca0bfa02dc86910e2004c4a4889111e6162401680071042016c4a7830d035e001c1b08365054d016e11c85bd015a034c3b98335082100a60098949112223cc2c482a5129e00b4003882100b6017c21583110052253c4a4805f08560c44152802d03362524042842a805308e40148065023a11242fd852300c60bea02dc01711e6252412a85a100262524448801711e61624152894f005a001c4108b4b17b609e40518727076e21fc6be88af16c201f421b8ad91aaa0d0c1b0836b06ca016a03ec23901a1017e4a4889111e61624152894f005a001c410805f002e253c18688f3000e2084471894906c20d9433383510275017e11c802900ca046408e84490a2e05f40cf403d823a11ec12f80f4802725244488017054a253c0168d55000e20845ed8d6b0d360cf41a1836106ca00f40f081e715b2004c29885a10a820ff42b284a305760172009c0071292224441080170d360d941b088f30b1220e46b582a5005a2f6c12a805d129e00b418882f7047a0904009403d800e252444888210d3623cc2c48839054a00b401e88f3000e20844a488910d360d941a083610686162441c811d002611ea01ec1c10b96075437e800706ca0d8437b803c80bb35f45a5894908560c9c5b0805b998e06b40a0847d09be10a4678894f196609e41bd834701ea128c27e8b9b020d015e0e082a9035e075201ec1af129e036418682a68027253c0f286ff01e9001e4a481550026201c44888f30b1220d409983a5000e005c4798589054a131448785310252075c4a7802d124e248418685650512012422a833503de07840f388a9128e0e8c32d80c50ced001e4a78007002e004c40383e1054a23cc4a48589074a015c0948891026620d40aa803d03c2199c024813b087e037402f403d80ba079c4a381ef0026005c4038949112223cc2c48835000e0f8409c890b00ae0c34298813300fa037c07080dd0212032c01e85c5029a111c35d805a80fb25240098891100e23cc02b8589074a04a409988350806034202fc403078901760038017002623cc403813d129222442c4883507c204e4485842100ae0a941d2812902660554024843f078a100c06e805d0c86032c2e2858d0d76016a02ec94701861c9c1cc82f1026d016e24a8891078a17b4393853d092e11ac06a4057800e005c40388f311c1001e00988f3129216241d286ff054a00b40aa894f002623cc4a48589074a22444038133106a0c340038531119e04a417f8335086e251c02481ef03c206942a7814d01c60d642018056800f0a940168155002623cc4a48589074a1c0c4038891106a253c186817f082209e418d832308aa001c0f781c103a601740ea40579292162406840499122070401481d501ba100a014c065038100660f7845b0a65004e4a78019002610ac4a44013854a05544a480290026111403484cb02ea015a01ac05b1291004e009881300520f74091881d141200640aa830d04f215ec217843506420bbc67883dd045e35540e381a912922d2c193826304ba00440248219057a07742018153048e0fc401a80b480b71ae4204401380322d2c01481c7061a09e419084af1292225c0aa8cf10af60bbc22184cb00b6040c6aa85d502460046117836b16c21754152842f086a110c6338bdb035a2ec421482230c8e071c6be830d03520dec659801704c6))) (q (q (ReplayFast.packedGroup 6 0x6fa015c94f005610fc4478009025a00b447983e1120a242c4a486b90912162423287270a7a02cc2da834f003a0f0c31e80a680772f6c6338ac503e2252c03582970412191c24e81ff057e32cc1a3837b1aaa35f41b58cf1129e09cc01d810f17360162015c0cb129602240268cc701261fac1bd8cb317b6319c56281f10fde00644a3842515b213ac14b82090c8e099c0b881ff057e0d1c27e800919e22ec4102842918de02e41ad859b04a602d4063851d031200ac6be838110ea00f2015c94f0fd609e41bd8cb30fde331c6788009005608d4253857b086500f621983e1094e243c11a8d551a96193401e40c787e62e6c0df40938196252c479888f0e4e01ce16a80890302065c0498072815309fc1674089824202d2038c7270081001e4a581d711e604f421088e10a62223c6be8cf1129e2f6c2d8803b064208bc1ee810f05ba05b41638089000e079c1e2818b04f5001e6338429158a07c45d882230c8e2d840358297093a07fc15f81d7121e3554485812d1a82251c56c8049084a0dd41028c6f05820b8c05480070a0601c406340a983e22d840358297093a07fc6338c6f05822ec405c837d1966124c2158b4c81432f6c0ad8b4a810b02142264009815224ac00440999292225c35c8099014102a64a7894d0152002446c88db087a25344a382010356252414980c38dee0332054c0cb016a03544a540a189121ae409780c280af15c402b81de8013253c4a682a50012253406540698fde0062005c88f00d2136a004c94b08760284004800a8143002c393894b08760d143194083890a01ba033c90f0cb2019a03dc94709b62714053849500f5002e023800a8103252404785de8017002c21d81aa80430fa4272400b929a252c21d80210af202a408f872711e6223c403800b0a8e251c3f9843b0f92024c13784db0eee271424a80a68017319c4a68bdb12962b140f88b6100d610ec010857915b2251c2128267040a31bc0548c7b052e12740ff8623078207d420d82090c8e13e4347809d1a820fac10f837b198e0a1444788f3023e1c9c2148bb11736020c1f98433197a093c66780811966129c17a8d49012609bc26d80a119e21fbc4e28703046a029c0058d55088e096a005ccb306f6251c2128ad9158a12840118d5d1aee0fd41ff8165044e04540af850300160b6c2cf8b4c812706040574081900e23cc39387eb03d207ac0d9855109ba11d448581a28043011c010843b035500866be87271296035c44788070c6618c429e830b0816251c0108039129100864a5888f0e4e201c185840b128e22b46a0894d0042201c44787eb0dfe06cc0a780930c6e1d74040402180422444007828f09d2052407f840d0762036a010c0a9129a2f6c4a58ac503e201ac4478727100e0c2c2058ad9128e10941338205078232cc65d8c6718de355420d8c7b052e082432384f9093a07fc311868f08522ec421d8cc707ca0fac10f837b01b2333c2508b9b01060fcc21984a705ea0084678823481b70c64364850709b50366663837b0285035e393817881ab062c20540d192921224097812a819f133c34080e4815b252405680b4819b252420180b481970e744a440a9929e02a421d894d1292122435c827d03260a644a5818b0816251c26680ac8193252424486b905320de420140c78d02118a062c0d70299030e0a684cf065502d622b8948815b12240ef83790992100a054c94d0549028e1b58d40813f0dec2c0409d86f613fa042c61f041d020e5628ad9037d01f64a3805d00ef0c9412383dd045e0bcc135875080df154c24a80cc80d31fbc1ef406587820622031c4890ae901864a782790665017e123828a80bb251c0f3808280b718341d640578e0606bc3dc82aa80970ca417e4049958a0662021cd490592008c0da8211082a054201fc279087e12f201ecd550a2a35746bb815d044e07e40a8402b9a960b240108033063a1262014c567005219346a0836b09cd00a66a482c9004611746ba80330191009618e84ac80470a0c28a80331aa900866aa80ea8033253c13c83de802f2444305401391221a42008cd5d044e35dc20e400d912e21ec46f85c90305001e663837b02c50016393800d000a001c4108949115216941db894f04f2031a006c02d129e0c3400682790af500364a7830d054a00b40028007129200340f0806905ee01841db80230cd60084193822a801b0014454802d086e251c4a78411066a001c18682f7076e243c4108949112e163c19383af01ce0e0c0c583b103de08ac422805504d90016002800d0e5613bc4a7400d929e25240068891000e2084009830b000a005c479813d045e0f842108589074a23840948531106a0f740e38273061a00ec19083cf02060bfc1778153086a10bc123816d007e055c025809e801b005c00688f5000e0cf400280131042252447081eb0f421e7c21080db01e60f3c14a861e801b253c00284ed0e4e25240038013067a09e4002832110421694457834307ba35545a58cf1047610441778435085e098c123889700de0c2c008842701d205b40ab4005800a16844a44005929e004c002800d1292225c009800710421c9c185800503c20bc4078810b02b200940e589b7061a03c420f8069035209e411483890a4a052c010816902ce028c1808435085e0c6c15a81a0801b005c47989490b120e9444880071042) (ReplayFast.packedGroup 6 0xedc395894b0b86251c368802f01e603e445781310aba08c422c81348013253c18682f6800f253c002894b000e092412585fb07660edc39583a70a1e078c4a38335022203ba003c94f061a0bda001c94b0da20252000c003000210fc4a740018002000c4a7823f09e5000e4a68001129e0c24001800708620064221890f03ad001e4a780010476251c4a480030e4e225c30a89270006243c000816f025a0f3435c827906121624479859f0d0a0b740ec8007032e07644548481029a1fc43228641003a16d4058400780061184041814c8007253c0008009000610ec2824003801210ec00589470002000c368848b0e4e00540e784dd008e09ba001c94f00120a340058947129a105c4a58001100e23cc184800d12921ae40b788910b1211441dd80070b3e06bc26482db09c20a9c11c869b07da16341ab8003092a009c1408231026e175415c80d30e621dd2006c5a11291002e004843100010026004800b005a253c0008309003100264a480090016253435c80470b1223cc1df83e3128e13a43f98921124e00e444882550672172405581050116082c10b84890e4e130a005c94d053a0026000800b001200b44a7830900310026004800d115e0e6a006c00b000200fc4a7400b801600b40048949115e251c24f86d10b860c4c4a6894f04f200041848947001a07b4000400d873e1cac03a84f70921002e0058009115e0e6a005c94f000209e4211400980120a944a64009929a0024241894880132524004802d001635f41bd8cc7196600042828bdb158a07c45b0806b052e08244a7830900322b644a3842504ce05c40ff81d109be0d1c27e8c7b04f233c46aa816f0b3e0b5c16d816b01420b340198017031211bc5a58b9b07cd002e0f680008013201c479888f0e4e239c09680090c6214f4456894909121ae42c4846507760f8c08b8277027e132428380c30eb10026000880709b214c42114001929a00041524007899e11a2000c00700120fe4000894d1332252439386b9001600344a3400b91e6002a003c007002600b414e894c800f25340088013001e1c9c4a787eb005a0b941cd888f03ae02fc0d98007115a24140c6858303ed0046009843f129d003e009802d00461c9c02080090022252c0be817b129e008400789488023008c3938013005a0104659800117b62b140f8802306f6331c009802d16c201ac14b845303fe12c41ad8949069235544a4889700021c9c24480b316960dec6638cb3083631ec633894d08522b140f88bb10446191c27c834709fa04b46be839b001e075c45288ad15b62414678801b003e056c0084023802610fc4a74021928e110419280870895005e2cd82530086028c026401380262522005c047015e002a009c94d0912225c393801300d21d441e886b901921624264846c8027251c007c001129a00362448727112e02cc09686b90b12201c47983e3032e03dc1dd84c904061424341829b0dee01bc12c801d028a004a000c94f001a25242448001129a0f3400481b10372225c1698947129611cc393807c801b25340008949079a0034004817d02f6265c02785fb00be253a006c001129a23d44a483cd128e1ae426a86290912253c44b800d128e0ca405b80610ad61cac27a8336801b252c2e1806d0051001e3f587a101090006015802d000200940384001805600240dd80010012001c01581b9089d001e4a7894b0002014c0158009133200b40dc81b1004a253421784351292023c2448897008a061423380f3001a005c488800f081a150c30f8057000d005e393807c801b252c1ee8329014a02a400b400783920032000c009000e25344a4802300020334264830e800f251c0158009133225344a78021005600944a48009133225344a78349005a10bc21a800716c2012413c803b0842075a003c94d100e001a015c94f001200ac0be817b048e0c8417e402b929a00dc012894909121ae42e18035005625344a485c3006a00f4018402b928e01a439380d10056046a01bc037129e09e42664037929e01444a5804b0486002402981e7006e02b44a64051929a02b44a3403780ba00dc23d8472804b00944a74033998e0dec1ad4025887e10b2011c99700a217ea008c0650b360134129836b1a820042004c009129a0a92008cd49059200940118033036a355400840098012253202bc72f017501362cd82530c9a139c01680248053253c16987eb09aa253c117832104f200642d582a1044a00a201ec94f0642049c368803d039218342648279094a12bc1808245023500f609381c90402138c46986708013201c0044031929e09e44a4819d0d720c842e18031009a09141c0807f0606251c01e84a4809b0c9c4a4403d88be0262015c61100b500a635c848900c613d406780c48043023c4a487271222003c27487f30072020419c870b04aa09e43e68091011a0b742978056802f1c9c03b4009819600ac00488f3002e00b409e401792960224026802b001223cc48888e306f6005c6598bdb18ce2b140f8894b00d60a5c1048647093a07fc15f8347011204f401684d7128e109456c8267040a02e404e8079176233c44478021001200ac479891111c6252c4a7813d0a620c84447802d11e61c9c060807280430f043938cbb013e166c12980211aaa00a4254803d086500864a3808900ce008403d403d88522f6c56283f31736)) (q (ReplayFast.packedGroup 2 0xc9405e847f0a6e04941304009800e00144a589490c4e002444b85850136025c40388f30c2614a409d4007800e253c19084108013252444b820c800f252400589490012001a005c005064e252a004c005129622bc4a785c305b2143a003c00512962524193894f000e0c3400c4007800a252400380090766) (q (ReplayFast.packedGroup 1 0xb4002894b115e0e6a001c0051292252c00385c30bfa225c2468161115e000c04a8727022607bc14f80550012251c002894b115e253c1b683b9077a) (ReplayFast.packedGroup 0 0x129a00044a78003087e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808200400a00000840000200000000000008000a000000810100004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808200400a00000840000200000000000008000a000000810100004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808200400a00000840000200000000000008000a000000810100004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 44, 52, 59, 85, 87, 103, 157, 178, 183, 205, 207, 218, 229, 235, 243] 0x808200400a00000840000200000000000008000a000000810100004000000 hsat ?_ (by rfl)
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
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
