import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x161ebc576)) (leaf 0x1822844e821)) (.fork (leaf 0xe615429813) (leaf 0x6704e))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ea3544a855)) (.fork (leaf 0xfe1bc35867) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18624c41803) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x18ff1862e)) (leaf 0x17a2e45a835)) (.fork (leaf 0x1b21642a849) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12689c))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2644b893) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1736df2a0)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xb215c23817) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61dc39863) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x122814))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac6686d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822e45a899)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ca38c52865)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43582b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 50 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(inc h 55 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x168eca592)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0xba15422815) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b859)) (.fork (leaf 0x108a0f) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1161f5)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1548f8)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xc21642b855) (leaf 0x20230440841))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3446684d)) (.fork (leaf 0xee1a433847) (leaf 0x124898))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1a625449883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 52 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1656c3298)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0x1aa1742a853) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023045f8a1)) (.fork (leaf 0xe619431823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1d239464869)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x63e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1b61742d81b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ea1d432835) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de33c6388f)) (.fork (leaf 0xd219c32849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1528f4)) (leaf 0x17a2b44682d)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61cc31833) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d232462889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x123896))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x11718f) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 51 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(finish h)⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14f86e)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xba1540e815))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca19431845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23b4758e5)) (.fork (leaf 0x10e18d) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1822e45b899)) (.fork (leaf 0xfa1742d855) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e639c718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c66851)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15687c)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xf21642b849) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21d439865) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ce19c31847) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842e859) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1111d3)) (.fork (leaf 0xfa1b43282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x1c22844f89d) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14c8e8)) (leaf 0x15629451883)) (.fork (leaf 0xe615c29843) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac32863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x19224444809) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2b9)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1181df)) (.fork (leaf 0xfa1d432835) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x176ee65ca)) (leaf 0x17a2b45582d)) (.fork (leaf 0x1ae15c29817) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce33c63847)) (.fork (leaf 0xea19422825) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da394668ad)) (.fork (leaf 0x11018f) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1722d44c839)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4b88f) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(start h 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(prev h 56 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x14e8ec)) (leaf 0x15229c52889)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c437831) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ca354628c3)) (.fork (leaf 0xda19431845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21742d855) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432829) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1558fa)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da3746688d)) (.fork (leaf 0xde19c31847) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021f42e83d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0x12c828))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023e470881)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14d86a)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0x1aa1742c855) (leaf 0x12222408809))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a899)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a631c61883)) (.fork (leaf 0xe619c31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b616c2984b) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21dc33857) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x111197) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1538f6)) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61ec39833) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da374688cd)) (.fork (leaf 0xee1bc34867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe16c2b84f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x102a03) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be27c4b88f) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1706d929e)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xbe1642b847) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xea1cc31833) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f22e45b899)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e43b875) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b435863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x15787e)) (leaf 0x1762cc49833)) (.fork (leaf 0x1b21642b819) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfa1d439855) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee19c23827) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1d239c728c9)) (.fork (leaf 0x12622c41803) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea35469895)) (.fork (leaf 0xe21bc3582f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4e01c)) (.fork (leaf 0x1422744c821) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 54 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [93, 73, 25] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1626bd578)) (leaf 0x340380600a113c26048020)) (.fork (leaf 0xe616c2b853) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1b235c69897)) (.fork (leaf 0xde1ac3382f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xce19431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2b5)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642a819) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1141df)) (.fork (leaf 0xf21d42a835) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1de3446788f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10614b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1518f2)) (leaf 0x1622b45582d)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1b432845) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d239462865)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c234466851)) (.fork (leaf 0xf61bc3584b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x112a23)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 50 7 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1696cb594)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0x1aa1742a815) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c43786d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219431845) (leaf 0x120810))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21c434865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1722644a889) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x181efc2a8)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0xda19426845))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da374668c5)) (.fork (leaf 0x1ce1a433847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4748d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de39c53867)) (.fork (leaf 0x1021f43a85d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc60881)) (.fork (leaf 0x1be27c4781f) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 52 7 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x165ec4298)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xba1642a845) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31843) (leaf 0x11f80e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de3b4758ab)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf617c2d81b) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x202384688a1)) (.fork (leaf 0xf21dc39857) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de37c6788f)) (.fork (leaf 0x1d21a433865) (leaf 0x12789e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17aeee2a4)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf61cc29833) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14224447889) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c718a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2582b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f81f) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 51 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 57 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x16f6d729e)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1151c5)) (.fork (leaf 0xea1b434865) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e2444788b) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xfa1742d84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ce38c51863)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233c64851)) (.fork (leaf 0xf61bc3686b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1887092ac)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xf21642b819) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439835) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ce1dc37867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa25449815) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0x1021842e821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2022043c871) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1aa34c62895)) (.fork (leaf 0xfa1b42682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x1822844e899) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 54 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x164ec2298)) (leaf 0x1c629c51883)) (.fork (leaf 0xe616c29843) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1161bf)) (.fork (leaf 0xd619431823) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2bd)) (leaf 0x16e2cc53837)) (.fork (leaf 0xf61742d81b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023846f8d9)) (.fork (leaf 0xea1942a835) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21a433865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1776e75cc)) (leaf 0x1da2b45582d)) (.fork (leaf 0xee15c23817) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc39833) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x11318f) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2ec598ab)) (.fork (leaf 0x10c15d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2844f88f) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 51 5 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(start h 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(prev h 56 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x16c6d129c)) (leaf 0x1d22a453889)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c436851) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca334648c5)) (.fork (leaf 0xea19431825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1857032aa)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21642b819) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1da3344684d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x12589a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x10aa13) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c69893)) (.fork (leaf 0xe21b43282d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023c460881)) (.fork (leaf 0x14227c4e891) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 53 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1686c9590)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0x1aa1642a845) (leaf 0x15222414809))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23646b859)) (.fork (leaf 0x10116f) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1dc39867) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e6f52a6)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1a433827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x114a27)) (.fork (leaf 0x1a228448889) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ce38c53867)) (.fork (leaf 0x10817b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023fc778bf)) (.fork (leaf 0x17e27c4b81f) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 52 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1508f0)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1ae17c2c857) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439853) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219422825) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21742a84d) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1da39471865)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61b43582b) (leaf 0x129822))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x18bf102ae)) (leaf 0x17a2e45a895)) (.fork (leaf 0xc21642a819) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be35c6789f)) (.fork (leaf 0xea1cc32855) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce19c23827) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea35462855)) (.fork (leaf 0xe21bc3382f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5b036)) (.fork (leaf 0x1c22844e891) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1626bd296)) (leaf 0x1c22844e821)) (.fork (leaf 0xb615c29843) (leaf 0x73066))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a473869)) (.fork (leaf 0x18628c41803) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2b3)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xf21642a819) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21d432835) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16e2644b893) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x173ee02a0)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61dc39833) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x122894))) (.fork (.fork (leaf 0x105147) (leaf 0x1e23b4728cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xba1542681d) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e434839) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc35863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 50 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 55 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1696cb29a)) (leaf 0x1ce2dc53827)) (.fork (leaf 0x1aa1742a845) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x10a16f) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ca324628c3)) (.fork (leaf 0xda1a432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2344580d) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b616c2581b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21a432829) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1816fb2a8)) (leaf 0x1762d459833)) (.fork (leaf 0xb215c2a849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a23344684d)) (.fork (leaf 0xd219c23827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a625c49883) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021f43d83d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023fc70881)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 52 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1656c3584)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1aa15429845) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023045e8b9)) (.fork (leaf 0xe61ac33863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1d239454869)) (.fork (leaf 0x15623445883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x19e31c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a6ed2a4)) (leaf 0x1da2f45682d)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61ec39863) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x12223c46889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2b84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1d239c718c7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f81f) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 51 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 57 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x14f8ee)) (leaf 0x1762b4558a3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61dc3a873) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ca19431825) (leaf 0x121812))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x10f18d) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822e45b839)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c2344678c9)) (.fork (leaf 0x102169) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1568fc)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21642b849) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21d439855) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ce19c31827) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a25449815) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842e851) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba35469855)) (.fork (leaf 0xda1942682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1646c1298)) (leaf 0x15629c51883)) (.fork (leaf 0xe615c29813) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c4b857)) (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xd619431843) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2bb)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b61742d84b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023846f8dd)) (.fork (leaf 0xfa1d42a835) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1de37c678c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1776e72a2)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1ae17c2b847) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc29833) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1a232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11218f) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17e2f45d8ab)) (.fork (leaf 0x10815d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da39452865)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1a233448851)) (.fork (leaf 0x1d61bc3584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1be2844f897) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 51 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 56 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 93 [94, 95, 85] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16bed029c)) (leaf 0x1722a453889)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c436869) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1b432863) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742d84d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21e434865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x184f022aa)) (leaf 0x1762dc59893)) (.fork (leaf 0xc21642b849) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc33863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfe17c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023c470881)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 53 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1686c929a)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xb215422815) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c634c61883)) (.fork (leaf 0xe619c31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19a2444688b) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21dc2b837) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x114197) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17def42a6)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c23746689d)) (.fork (leaf 0xe618c29833) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1a433847) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a224446889) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee39c71867)) (.fork (leaf 0x104a07) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1b635469853)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc778df)) (.fork (leaf 0x13e25c4781f) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 52 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 58 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x150870)) (leaf 0x1762b45582b)) (.fork (leaf 0xee17c2c857) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61d439863) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ae33c648c7)) (.fork (leaf 0xea1a432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742d81d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021e43b869) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c48851)) (.fork (leaf 0xf61b43584b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1578fe)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xc21642a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d439835) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1d239c728a9)) (.fork (leaf 0x14622c41803) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3384f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5702e)) (.fork (leaf 0x1822844e891) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14c868)) (leaf 0x10e1a1)) (.fork (leaf 0xb615c29813) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ae34c63857)) (.fork (leaf 0x1de1bc35867) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1c619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2b7)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xf617c2e85b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x116a2b)) (.fork (leaf 0xfa1d432855) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x176ee62a2)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1ae1642b817) (leaf 0xda19416825))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc31833) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1b432825) (leaf 0xd159b244))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10d18f) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea3b472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e234466891)) (.fork (leaf 0xf61bc3582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 51 0 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(start h 3 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 56 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14e86c)) (leaf 0x1161a7)) (.fork (leaf 0x1aa15422815) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235464859)) (.fork (leaf 0x1021c437869) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xea1b432863) (leaf 0x120890))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432849) (leaf 0x128820))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x15587a)) (leaf 0x1e62d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da3346284d)) (.fork (leaf 0x1ce1a433827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021f43685d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023f470881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 53 0 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x165ec4586)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0xea1742c855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31823) (leaf 0x11f88e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc39837) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21a433849) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x153876)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a23346288d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1a224447889) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e27c4b88f) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 51 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x16fed829e)) (leaf 0x1762b45588b)) (.fork (leaf 0xb215c29817) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61ec3a873) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ae324638c3)) (.fork (leaf 0xda1a432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x106a0b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x188f0a2ac)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21e42c857) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1d439865) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ce1bc33847) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2744c895) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0x1021842c851) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2022043c841) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3584f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x87)) (.fork (leaf 0x1c22844e899) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 54 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x164ec2582)) (leaf 0x1c62ac51883)) (.fork (leaf 0xe616c29813) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1be35c4b857)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x118a2f)) (.fork (leaf 0xe619431843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2bf)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ea1d432855) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a433865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x152874)) (leaf 0x17a2b45282d)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61cc31853) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1a232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x123816))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x11518f) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc217c2d857) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2844f88f) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 51 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(start h 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 57 0 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x16ced229c)) (leaf 0x1d22e454889)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021c434851) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ca354668c5)) (.fork (leaf 0xca18c22825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1822e45b8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744a88d) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x185703604)) (leaf 0x1762dc59833)) (.fork (leaf 0x1b21842c857) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xce18c23827) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2744a893) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f851) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xfa1b43284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 53 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x168eca29a)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0x1aa1642a815) (leaf 0x19222424809))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x10616f) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19a2744688b) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xf616c2581b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ce394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d21a433849) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x10f1f5)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x154878)) (leaf 0x1762d459893)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3446688d)) (.fork (leaf 0x1ce1bc34867) (leaf 0x124818))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778ed)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1021f43d86d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e635469893)) (.fork (leaf 0xe21b43582d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 52 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x172ede2a0)) (leaf 0x1d62ec558a3)) (.fork (leaf 0xee1642b847) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439833) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da3ac668ad)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742a81d) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x18c7112ae)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xf21642a849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc32835) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1de37c688cf)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12681c))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x115195) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1aa3144a855)) (.fork (leaf 0xe21bc2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5d03a)) (.fork (leaf 0x14227448821) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 55 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf165fc88ed07710f0e33f866a878327b44398764877f16146368586877b27ac13c43bb852a1b1a1dccbf914a21ef21b7c54d0aaa02242c8827c86d30dbc1b443b7833215fa1dacbfd031a0aa21d9c46708c609f21d8c20f17f50ebe0048b59175a2f821d6c8bf074d0eae4cf8cb513450ea65588ab304f10e9e4d789a904fd0e96280866e87431f045fc439f8d4a198a1cbca15072d0e6e206840f04d10e5e50c827e872b1f145fc436986d209a21c9c6a50d4e227a1c8c145028e09f21c7cbfd0d5202c414f438d939e274c13c438b881610241344383934230021bfc09302150de620083ff04d10dde840909085fb0bf476e437585fa3b6a1b9c2fd1db10dc617e8ed686cb0bf476a429d853a37d21b1c29d1be50d8614e8df086bf0a746f7435b853a37b20cec19d1bcd0d660ce8de486af06746f14355833a37821a9c19d1bbd0afe15f8dc886a30afc6e3434f857e37121a6c2bf1b850d2e15f8dc08693002c6dc42f985f235a21a2c2f91acd0d0617c8d64867b0be46b142d385a63522176c2ed1a710cee1768d3685e70bcc69542b985e634a2156cd1b055a0ae46864339855a342219acbf312650cce5fb8824865f2fcc3be432d97ee1d12193cbf70e850c4e5fb8740861b2fcc397430b97ea0d02184cc0317660c1e4a38ae6860b101c134430385061dc44ec876486033bbc77882ff9292300217eced100023b4a17dc20b17f50bd609b802d02790b7e55b8ab904f10b5e6a0809f1a850afe6de82851b7d06766ed8ddd03372fec0cd819d17fa208c60142b39b9631246e6429d9bd20a2c6f5429b9b52369c6bf8c411b01002e6b6800b05ee0be46d1829b1ab235a46bc800b05f20b4c6d1829b1b4a36346c78d7f1b0235d46b382fb1aad0a6e6ca8d4f18763542005c2fd05fe0be46b582f71aba0bd46a682ed1a7e0b7c14e82b3057e0b5c14d800b211e4234667400b8016337214dc29b19d50b5e16b8cf4857f0afc68142b38566344a14ec29d1a450b7e16f8d3085ff35b46be42fd85f20bdc1698d911b2635fc6c08d6d1af235a46ad82fb9a9235046198d42855b0ab467b828119f10ab61568cfa85f3357c1438d6085ef0b4c17a8d4a85a70bdc17c82d305720ab468e8d1f1a2e342c6868d0719f605d467c42f985e634b217bc2ed1a750bd617a82f305be34ba17ac2ed1a790bce69280031a4d0bb669982831a690b7e14e82d31a410a76159829d1a210ace15f82b31a010afe16b82bf19e50b5e16b82df211a422c66642df8016336a16bc29b19d10b4e14e82b91a1d0a76159829d19fd0ace15f82b319e10afe15f82d32116422466542d38016336215fc29b19cd0ae614e82ad19f90a76159829d19dd0ace15982b92112421c66442b98016335a159c29b19c90ab614e8ced055a0acc842908319890ace0058cd2855b0a6c670429d853a0ab48439085198d0ab60058cd4853b338c14dcbf519bd002e5f88cd080130024648800a852f0024647800a852b0024646800a85230024645800a851b002463f800a800f0024630800a800b001460f80068517001460e8006850f001460d80068007001460c80068003000460b8002850b000460a800285070004609800285030004608800284ff2fdc5f98c0a84fb2fd45f88c0884f32fcc5fb8c0684d32fc45fa8c0484cb002c5f7800884c7002c5f5800884b7002c5f4800884af002c5f2800884ab002c5f1800884872f7c005423197b2002a117cbc90015085e5e3800a84032d9400541ff96c6002a0facb61001507c654a800a83df2a4c00541dd929e001a0edc94d000d076648d800283ab244400541d1905e001a0e6c82d000d072e3d58006836f1e9c00341b58f4a001a0d9c7a3000d06c63d08006835f1e7400341ad8ec2000a0d5c75d000d06a63ad8006834f1d6400341a58eae001a0d1c755000d06863a98006833f1c5400141798e26000a0bac711000505c6003870f000905be003870d000905b60038709000905ae0038707000905a600187010001059e00186ff0001059600186fd000104ae00186fb0001049e00186f90001049600486f50015047e378800882331bb400441178dc20022081c6df001103fe360800881f71aec00440f38d720022078c62d001103be315800881db18a400440eb8c4e0022074c6250011039627c800881c713dc00440e189de002206fc35b000903761aa800481b70d4c00240c9869e0012063c34d000903161a4800481870c2c00040c1860e000205fc305000102f6180800081770bfc00040b985f6002205bc2f5001102960db8004814706d4002408d83660012044c1b10009021e0d78004810b06b4002408383560012040c1a9000901fe0d3800480f70694002407982da000203bc0c9000901d6063800480e70314002407181860012037c0c1000901b605f800480d702f4002406981760012032c0b90009018e05b800480c30224000405d8106000202dc0790009015e03b8004809f01d4002404d80e60012025c071000901060378004805f01b4002402d80d60012015c069000900a60178000804f00ac000402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x1efc5fc471191ae2ffa387c8d317fd1c3614387ac875f29cc1d7433383360cca187c001061d1c2e05a8bf70f2d1c261468a9687570eac6004707934a3002382c9a318011c0e4cf8c008e030a140b944fd851a13f237fc28b10611bf6141808a8227044c5fc410b82162fe2086c10d17f104460888bf880630a04018421184222fea1aec00506b916062c08c028b13162460145878b0e300a37dc28b037108361068bfa80fb000c03e46f9850a2042151c2a317f90a961528bfc85430a845fe42a7854e2ff237bc29717a91bd60048be08de723645ff46f185061d922cdc8d517fd165e4688bfe869f00243794023804600ac02443418b2e166c60642f3869e0d046d88da91b4e1bc41a08db10536369c6d48db30fe636546cc8d851ada0bca378c14d17f10d061a086f10dea0d046b682f31b0e35bc19e862b05ae0cec15c863f067234146128d068deb0d046c08d851ada0bca378cd7f1b0a35b417945259f1e14947c846ef81b2035c13446ed97f2239c3bd83a08dd32fec0c6821904291b9e174805f026d1b961f783b308691b8e6008a7513451b8628682688c7f18fc68c43e587ca415236fc3e520a50d061a08d9e85af0b5c6a2462b8c56354a36ecbfd01660ba414f46dba0622d5481946d7830a0294139420f85060ff410746c79cf622b473e46c59f1e286c7c846c39cf622cc73e46c185e213a43f381388d7f0bd413e46bd9d6e0bc475a46bb9d123a2c73d8e7d1cde317c73346b99e8226c47a146ad91322ff2084cbf9021630fc08446a78332161a350cb3b16491a5e1d9868f87de12bc219461f874e187c13f421384262fea342cb871702303a32ec7730eda2fe4259810a8caf0c8c346854c8cab2fe40898c23021d192e191867d0a9919265e8873085e30bc45fd4647806a0792322c83f108209e22c1c5090bc615321a4c58318050bde140871685a7163c1e442bf967225da159cbfd103e229c44e429d93b2275413c4141827630e40a0419d88ca1184606400b8566191414e819d05da376415f800b1ada0b4c6ba834905363622005c34905360bdc6c68da1001636ea322c6311c050ace70a8e130c8a0acc702464585da37541ac836306a318c470042ed86a219141a08da105da0bdc6c746459b6e0d046ce8d951b6a36a46218da686830bb46c58d6d05e70ab46b842ed855a0b4c6bb42ad8682191432382ed05e618fc156464785ae351a322c62b1aa918fe68a80671a2d001e76180071d8918f677e80051dfd18de7e184e91f8118ce8138b4120510d16838829720e50be683c800920f50bde1698d7b05f218ac17b8d5885a70d1431982d705a518ce3158d568c6337dc5ff88431bf10c06778830118060cfc777429f853e2ff2317c4ff06dd18b65fd821d00b20ec2315cd4f016a3542314cda71b521ffc3fc827e80932fe43968bf10091083e04a808a8417294438f896e80ff2fec105807f041d189e528896e8c4b0a1c13e462194a21ca44b7461f925625da30cc8a9114e0e9a309c00106ce184a30bc76d0ee21dcc5fc867d09660c6c215461386320c3a307cb0b15e1183680385a52011182e4ef876f0ec9181e59c8b288c07180446083ce8c03230c46383a68bff2ff42dd80ab04f90c16201830485530aa45fe45fb80c601a413745f780ee01c413745ef88a6031c22c45eb96a630022f0caa3154a09e22efc7ed04fd08d6119823504d117763e18bf88bb30e4413e803d0229175611a808a80cf019c5fd45cf8bca142c2a645c78a06153c2e2c5910b2609f22dfc5210a3e09a22dec67d0a1219ba2ddc29f054a02042dac2b104f9168604e810a8b3f1fec3fe8c0e8b172bec57b8af515f209fc3fa87f7181d16168038afd2011141e2c28507164516165918aaf180515e61378c2f04e515b60c183c88ad7164c0c185508acb164c0c185528ac7300c19885910ac31624627858288270fcc209454994ce29cc60743e38d520f8a2a3c76f0f790ef64f683bc8a87415c35a90588a7f0e9c13f891f12e914c65ff890310da235a297c8ed11a514965118a1f04fd148e346842a8a2f313410844fb9172303a27ccc03127a106c27bcaff160a303a27acaad155609e2279c3a712e113c67188e4689df39ec15a8e7c89d71fbc3f8844089cb29d451f44e38f0e227a26fc501087d0f665d383d889b31d9c1e044d797f6085462783b089a72bac65a8aee899b0f3c4b844cba0760a4481e44c98a1219b225fcf8f08d23e42255d00720122c2c586827e893b0fcc333448d87e619a2241cba717620f3a23bcc37027511d67b28f7688e73f341468fce8893416c224446f8cfe199a236c8a317f9114628486648897235c5ff43e187c24192224c3e120c5110e57b8af5181d11065d68ba3181d10fe33e866c887719b462d866288732bb46014437930a25c2212cbad120e2f8220dcc0315d2330c57644138cfa199a1ffc68107f308dc33443ed8d0219a21f4c42f18ce10c21f3d0070b2a40221f2d04f0d1e41421f1c2370cdd0f8682f829520c10f7e59f8839164d0f764ac899e87b721dc43a827887a327a41e843d99762303a1ebc7bd17f10f566018aa915ce2ed40598bfc87a72aa4596430998062aa418443d193ce09e210ac21517f50f3e4d589ad181d0bfe17f8c02879b2e945d78c0e879725044ce43c98aa2319c2a943c3846e0f0a1e3c99d1801) (ReplayFast.packedGroup 6 0x11b4650873e8dc324943b54229953a1b82111c22304520eca45fc269046a05ca45ccaf915f609fa459c2f10e2122be10e803f0ea1228e5fe82a7187a0aa228bcbfb0a2e0ec2450c83916762cba370c9290ed5142e28586e08b432fe416c85a0913f01a413e489d85ca0bac606489b909e20d404c83e8913300ec2e2488f830e17cc19186571902152a446c317061d222e01a80d5037a00c2441c337061d22060c181ea90f71a0404a842a90f3090411f826890eb19fc11d866490e30c6c187485385e2165a428c90111be1c42427c219043a0eca426c1c10b2d0b8e17187109097064c38048498a361464134483d8be6061c41dc1e318a2079241ac219043a09f2418c09d085520be26e84a6905b20e459f8b2490571444414c67d0cdd15862b08c02904b02c4048859e90470b74298481d807e08740f446a190721a8240bc2d902f60792409c37b06fa09a2408c3cf115e0e9a403caa712821cea3dbc4bf1f35044e5fc8113186204323d3c099021d18ae805862a8f4b3f9c7fc43719fba3ee41b847a39ed63e123d0cf6b1efd1e7e7a38f5c8f3b3c6c798463d9e363cda1b2c3650c791e6e7408e948f333a0474d47978e9e39aa3cace551cd51e1672a8e708c6318c4723434b8696388a3bfce091c451af61a58e1c86ab382470e433b86761e9c7d3433b86761e947cb433b86021e8c7c0430186021e847b64301800e1e7c7af4007800e1e747a44007800e1af4799400786020cec1aa80071dcd0c061808f1c86771dfc19d879b1d591dfe3be87971d2d1df63ba87951d051dd63a787851cd91d3e3a7877d1cad1d3e31887751c911d260008c01128626944aa891c8c630d6c3188e3286b70d2c1ad8e1e86970d4c1a58e0a89b30a0c3c184d88db32a1c49a46b7950e1d3a319ca870efd16ce5e2879889db2f4c3a444cb97a2201a1a3c4ed068d0146276805086871adc1a143778db216ca156c2ad0f6d0b5e1568d9905ae18cc6d74353855a0d4c1bb8d9a87cb132c1f247b189961ec23d5c7ab0f61203e8029016901b400c80b480ba00a4052404d003202920067f18ff28ff73f8c7f847f59f163e823f3cf8d1f3d1f967c58f9e8fbf3d947bc47d99e7a3d4a3eacf3d1ea91f3e79f8f548f970d8479342fd9d420bf23e4cea305f91f1673c8e8c8f8739dc74647c19cf23a3a3dfce4f1cc1002e0058e3e8f7b002c71e47b79b320d4a156c7b7055a35ca3dbcd6f1b0d0be683482f886c7419c17c4359a0d241b21a8d06720d90bb61768e2686730bb4712400b85da002c71442f386723832176c7b706a20d8c1ac82f305da375a3dbc3391c211ed619c8e0e85f341ac17c43e1a0ba0f821f2d04d07c91ec682583e48dbf412436f47ada08e1b7a265d02509951eae81184ca8c7f408431f47a9a03e18fa315d01d0c5518de80d862a86eb3efc1ba43739f7a0dca239cfbb08e618dc7e3447388e63f4a3d3cf930f4b3df43d1cf690f433d6c3cfcf450f3b3cbc35ec3011e310d86776836086bf3bac1af43579dd20d5a31ecee506a90c0600386bd0c7a3b8c1808ef28c7b18f478046bd9e163c3217eceb305f90d36758834c867b3abc19e43659d560cea003c79b06ca001c75486bd1d71001e0038ec68f373a4c3cbce7f0f2b39a43c2ce530efb39143bace2f0c63386c1adc34b1c0d0d4e6d682d6869718cc318835b06a6373c6d5834a8c6318c46fd46339b2e0dde6b78d828573341c15c43459a0a0ae217cc37705f20d1483b42f985f241fa1bbc3770c660d1483a463385f241f2265c4cb207218cc81744cb8996410a31fc63f206e18cc816463f89964102315c62b206a18cc815462b899640fa1bac3750c6e3f2a1bac4731fad0dce1b986371f910dce2398fd486e30dc431b8fc486e311cc7e8436186c20dc41808efa86e318f478443619e163c521afc35f06c20c0477c43618c7a3c1a1afcf0b1e250d5e1ab835f06023bda1afc63d1e090d5e7858f1086ab0d541ab83011de90d5e31e8f0286ab3c2c78742fd85fa0d5435e8ec086ab001c767434d86ea0d3435e8ebe869b001c766433d86e60cf435e8ebc867b001c765433b86e20cec35e8eba8677001c764433986720d841798dd306ad0ce63188dfe85af0b5c1af8355069a374216bc6311bf90ae619e862b05ae0cec15c83390c7d17560228bf88b7716ec5fe4285850602b42ea4173850a071c0c981728c1f300c49e860e8ed700044a1891c8ecb0a0c3b587648ee70a0c3ba8764852f0a5c5ea408b850602440454771967e2c9a30bc2850a0a05f40b9440d881a185a3b3c283019a02b4045476391a22ffa305c2830c15132633e84c88ec30a0c058808a8b3f0a0c2ea456d8b2615b22c5caf515ee167c2c5475f8506024c1fa808a801300245f045478a8e2fe23aec2830ec90f761ee8c008eb72ecc6018bb717720edc5fe43c185060f02212c00908491d66178890a8eaf1164636845a8eab117461c84568ea72fe43df8c9d072906e61458593031e08640c181b88ea3079c62281e88e9b19ac63e866688ef11dc09f474591aa2ffa065c287019515fe2bf8c028e8722845fe4741913a2ff239fc89f17f91cf644d8bfc8e77000448e429185222d9a398cae918051cbe5788c028e572bac6014727852a2f3a38ecae718051c6e5778c028e2f267460046eb852e1baa087c10f17f11c563de8bf88e27))) (q (q (ReplayFast.packedGroup 6 0x300435c8f4a8fd70514054813c8bbf02cc22942718fd6177a043c26d010e09c259dc1490296303259ac3f1066e2232595c0df04f91d7e058875e88a319f42284b1f8b220c7c2a54b1980e601b41354b1594d20d4a41bc67f14451c8641b87390e4110a62148c790855296e340842a93272fec0c78219042118ae52d8a61181d131e192873a85e71b6c70c8bfb1c0a28041798e211c690dc64c984c706e10d161a2862a8c6f0d1431b4473898e11ca3dac6db0f690d964d9836486af26cc1ab477d8db60ae43be8e9a86bf26cc1af47cb93661f2a19cc6db06712c4e36d82f286970ae436d834a85db1b6c1764301857226cc36d83011efd1e5e36d82b90f2d1dd636d82b90ee9001e15c86db1366001c7ae46bd85721b6c35e4b1185721b6c3be8e948c631b6c15c863086b71b6c15c835a86a71b6c15c835285371b6c15c829a8e9f1b6c15c874f1ce11efe00587be8f570d143d543e5868a0f923d8c3450f6118fe1a2863e8f530d143d44801932620023fdc9930ff50dce263837286eb131c7d98374961f264c7ef4b0593263f8257cca610ded2bde5fc80d1095a043a2e0c5c116822c9a579c269060a2bc619b845295df09f42e283210a9d01360f2804d03d52bb619184af07de10aa575c4ef1d110cfe601827f117224f421c42ff867e0bfa574c1111842043a573c94313792b8e4ee89df04f12b86302819505f52b7e068813c95b3036c13e4ad7841a315410a4ad580860b6441e4ad187de0ecc1f44acf96421c3a566ce7b059a39f2564c36706da09a2563c86d17f90fe635483f8958b12cc1f447f39b521fcc6d34a0f9ece12fc5074ac397fa1ac40cc82a0957f2ffc4368bff0a62240c65188d095770ae436d8e190c612ad616c810a956729b451f4a9797f204346178110952b06641094a1b8d1a286a549cf351e2e3c7a548c3452002287c40787b10f522a361f087ad08922a32156c90310d60ab2505c64516451ef659c8b2c80171b6c3de800b1402385a005c3390015264e7ec851d1fb51b6e6e581891b990d1636d8c0313262fea15cc2b914162fe43968344898f3edc7da84c7151f298c5fc4a8da0de0be2545c78d0de12a260c381e4950f1a8c26f46158c2a1814593488184322202542ca05123209f2541cbb515522dea53cc6150c0a2cb2537c33108c61d52534cda9029a369a0edc1db0e35299625984a68353291c0d4496592ca2ff252ecaa116f5295e01a8030949b2fe43f68725129e292664d871294831fbc3f88c0e929f253c5fc4a3d813e1dec1f44a3b806601540184a398c0a176a4fbcb3913ed28de4ba89770e5a2d040f2475d8f1a1d7251acb4112e108066018b4d04021cba14bcb3d052d07764b881dd12dd28ce01c8030945717141df41db83b61c72514c6950ce219ba4ccc3a7133209fa513c0a304f928961d3827f125a25da4d2c9a512ed288e352866e80132ebc0044a1fa022404c1f38ff51ff52486490873a943702744f74a199ff64032116ce2b045a38b250bcc03031e164c1df4a159cf622dc73e4a138d0e1baa507cf6f09c73e0c7cc42d797fa0e9c30c84e2855b1e34356429b855a0a6c16b4a0d940a17144cf45418a82161a29cc5390b0d282e1a280450571282678f8f34940f043c025810a940b026423383e8940338ac1108e2c88f33e3c23c8f9093fb09f441a803b1235265e4cb8c0093f725541c149f9816604da4fbcb41138927d61a8836293e7394472c49f1806a246a4f7c18704d9274633f866e939704fc2f7839093932adc4de49c79cf622ec73e49c5830e154a004cb570011270659f8b24937f0cdc2bf49bd924a1cea498c61517f506a649881a8937330043818cb3070526de39b870293673b7c1928ee0933b0c6c13444c79f6a131c7db49918b1e2642452c8a51339267e4cf8c02934b325c4ba492397fa229c49149a3925e0afa4d0c6a31786300a4cfc3370ac126764558c0e93373e1c7cd493b98020e9c13f893b0e0d26664968972932f251c5a987068903120413e4993a062185481949918b1a30324c7c941124e2a8c39d4989915209fa4b3c9671805261e72c8e6e93072cfc4b5c971195e25ca4b4c3a704fe24b415f49678b1a17f42c3496591521e2c39f41ab97f21c944b889370356326c2ee49578eda1bc20e8c1d1039a1d0a4a9cb3912a324bc0d4c96f035225da4a7c7250fda17724a6c6810cc9252e3c786f091f32fe452f872917f21dec47c871492931b7449f819b0e3924fe5fe86b103321b7249bc1ab03521c4a49acbf90fd61ddc1d048d5875623523c3c78717f90a3e144828f05f524ce33186a917f9034e06980d504d10a965a78b3116590a8e1518c4d054924ae120823f102524a644e82129247207c3a1491f969e24765998b2c9237079c62381ec92330c842318432916b1aa421d4811874e22d440849178d520ffa48ac59719461c42489c23d0476204a488c71f05ed243e16e871092172ff4157818d114523ee0e1826891eb137406884a689a7134c6014833906e20cc13c47218e420bda282c5050a0609a2478c0350b41147628e8aaf180523865508a9908761a8c60148db82f606543804825880e034c41248d982f6235e0dd870091ab300c0cc86b10e0a1c0c19f86150afd20be377882e91a709fc1d3893d0e0d231e493873a918b2394460c83911b91e1e3c388a90ed7) (ReplayFast.packedGroup 6 0x3ce2667c67d0a12114462e866c999b278439d49c58bca2712622c18718890ffe35483f30d02199c64383fe93a3142436a840513a1332e64186689993217442f8278998f142440047f390de2ffa1a9c35305361fcc6ca4cc58e3e25d2661c3db17fd1be641f86f8996f10e465b871a878302d405983c117f92f465fc81470225177e35885de86bb2f441d9835d04f932f623380a90ead0d762e2835c997713a43814cb5867a3a1474c4cb387e209a2657c08d04f9329e1f98c9c98f331e42294ca58ada327263ccc7908a9328e039827c993b0ecc5378459015209f264dc17d0a99185e21580710865065e0cb8616867b318419e42b998c20ae21b2cc6106c90d36630834c8f9331843e442fd98c20bf2003cc61000d320634681870a9632042a64c9794a228fa649c6b10156115a648c329061d323e5548c8d96a62cb2645c0d900be00c263fc6730cf230e263bc6790dd5044e5fc803b0225205622e806b08a5062640a81888817239c46e408b847a102c057808a98e706142c985528d8b1b147bd49f39d121aec36389f298e3101433640f381f603cc2a94c6f8d1a09b255ecb41157a14742a649bb9e8226ec7a14c6b89de3a1233dc67b0dd531a6601871d197a1cc22c2d00d201e16147f287a498ab401c8048b0d18a9319e002827e98c7025c08a45898106162261fc27304de0b7404f871490cf314c5a98c3e90cb2194433827895072d04592485b90b62a0a5d4c0b309ba114a455cbfd175222ac3a04c619d4e0b7475242ed85da38647104c5f9eb20fdc7ab4c55a00e23dc8044c53926231366008c4b96a6300a624c3210a95311604e82d904da310e62c826a8863129c25c84ad1819031e06280c70861310606f80dd08612f665238a5317b2036c215437f97f209a4069837e86570cac1874c3f98061a941db4c3b97f2130c02181089873087c10d8c0c986b1dbc3784bc7965a329459142f589ba0bd25dec02d00ae08325cece050efe38d471b8a011c2e0d525c8cbbd0de92c3e5da885b17162972582cbc30d461c72460c925053a1cea13ac903118108ae1398c3504e90896112822b07652b8673d82c91cf926ce2188c35086524a64818596900319fc33547c597221c9a3e0c7c50f8239ec73e8e731cce317c73247fb948e275c51f41b38e2606cc38a46db8e7226e2239cbfb08ca1184427892886eb0c1426e85ef0d7d0dc61ba837086af0dd43fd433d867a0d5a19cc3391c710bb61768e3a86e32c144004361960a3fba19dc4731f2a3eaa15cc37113660ae436d833a86bf0d7c4d983611e512ad61af8f24955f0d7c791447388e62c3a1b9cfaf06e5234e4698c0090c7218c41c88e50e1d238628e88e0860f0c1c60148318d1a20c2475c8e711d51c8e38f8bf90e462ad24f3c1c715c124ce430886310aa24ca428c85117fd201e4f3880691b706ec46d46e193aa1b822cfc3f510da167c0588bfc8b3f21b45fe80950b3d10fe5548aaf087d2b5e281833710e11a9e60186a50d4d2a9e3488b9c819f017c0674a7b93ca252a48ac9eb154d23de2d78bc68ed32b5c5fd461390b21da43c186f0855b0ab45fe400994f60022201c50308060cdc30947a7922a2ffa3c0c85f0f021da4378422993aa08a2197c09f065d0cd619283348eff1ed43bf458b8f4e2fe2221c4430b1623dc1d04c37861e09a2619c72512e930c60c3826a985f14745548664985b17d43754c2b967e1ca44b7481990321be25cccb990ded30a6287851104d11c6638c82f694af04f4614813e819f033c0de8a56984f1614601465597f2025c32a4c2595322d4c4504c2391da305a151c2a317f9307e5fc83a11926177260ec86b10d209e260dcda902a2369a569c06d15a530665ff82dd182f166c655870e982b0f9c2558c0298271ae46004ad380e609ba335c66518f619aa2d8cc0315a616c2608cbff11fe238c3884aad907e2ab45914c0b94ea292c51f4c0996822cb2603c1ed184e07aa0a6c14d0ff22fe2183cb53060d2ba63b6885917dd058e5748bf882bf26440af81630b8901be136806f04e530165fe8e650d8e39bc7424b1597f2360458a4bf785be1cea2dac2af0b692fd6340866e91e315fc064858681ab2fe42598bf901aa23c25f9c6a5046e1d325f8c9e113ca09e25f7c9e50f221bc2317c68d064218ba1a0c14902960d041c846bb9d161aec7328e6e8b7b0fcc35485bc8a2b14544414bed89d229d417a4beb942a271c13f4be9815e1bf25f3c0cd019e09a25e3c5950b5a300c13e8b0b178d2f965828fec97c723a45a286f697c3318c2174bdf980618142c34bdd86422f4a5edc137187e04e25ecca53148e10ba5ebc86d176e2dea5eac2ff0ea92f4e2198c3108592f46190827c90672ffc419852e979f02cc22c4773816a1dca5e6c8e70ef61c525e5c86d176a2dea5e4c391028100f601e8a96978f000c13f4945928a1cea5e2cbfb00b20b9c10a4aa7954e231a5dccbfb042230a41094bb182f62eb616c826c972705fc2a64b79967e2cba078c02b0281038e07180f118192dde5ff82f105d22b1c48a4b67807a09f205bc0b703392d9616a819c878b2fe439483c496c7015c02581e896c31c44178821491d72fe4475803b021906260c481e896bf239447581e696bb02cc09c4b5b88960bc41d84b558306164c2ab4b4b8276019409b4b478fd60bd42f7827c9687)) (q (ReplayFast.packedGroup 6 0x2aa46058b230f7a30245fd8ceb1a022ffc288850f0c8a1bbc141876f0b6230a41e086e717f90c3e2028c03180234ec26e8a4b18a60c3c67586070cfe2ffc1fc8bfd06ee141c30e430f880a300c6008d3b09ba292c6298bff1a82205c33f83f917fa34cc2028c03102e19fc1fc8bfd030e34ec52584a301ae03646148d01087621d43f9854f168217cc5e186ef164e0c3c32282ff186a34dc6944d3386ee18742d88bfa8c0f2a64303461d9a021fcc5a085f3164e19146948c348b63061c629851d14163024141886b186a30a405a805f026e0bc40fb890f03d50dde6018c01102e19fc1fc8bfd030e314c69d828b1a66147455e8d0108761fcc684854f164e17b408f8bc30c8a186c69b8c350c3a0bfc05a837708b6037c2d84d339806207c69d8a0b181221ac2a58c35161a02d4269843917860bfc2294d298f0633a61d38ce897271c944b8481795322d4c3de45cd9852200207dc0fb0c0a2fea256cf711f0612fc7cc40fb87862fe42e185b70b9617342e48c0317fe2fec3048c01095a300c5fd8c0117fe18242fc83c317f2170c2db85cb0b92314c5bc8d29124a10142748a7501a203ec173814915be0504057805f172610ec134844d061d12b65238d01125e2ce449284e914ea101469688f5019e25bc25684b9008a205c3a88bfd03ee07e46994d4194ea249269ac2d503cd20664108818902f34043a888171a6a30e41c58695087534fe0548a569a7b09e439c82f69a6b2a6469a4b7995522de269dcaab15cd2de641c8b788c0308fc42543ad8c020eb269cc4ed0e6534de601881f161a1cc25c6cb8d10b534d65c48bca9a6702cc5ed4b938cfe2e4a492ca47147d1e7e3ce879e886324944a240fb880a137407d84309a630fec6674d2f97fe20e4430870e8bff242c2ff4939814e09f20bfc17f0e01248649c89209a5b101425b88f484eb21b413a4d2390d6348a695cbff10721c3a694ca991141349e11c870e9a3b328468e41a7834e0e822ddc5ef0b7528ce02f8b391465342e6858c029a4b292c38a4d238f2230d2690c64514fd347e31f87b0946728cc018872d14be24bc4b749f587ca1b7c4fa4a7f96722cba37aca7f0de92a364e68a8c9a3b05b40b78d189a37152451f475d8ede1d72046c2dd11da023239ace7b19da39f238cc7350c8a1c6413c4d19980622e439784d3127a345e40f827e82f705ec3804d15880a10ea685cbc1060d33fe40f84d2929b0fec4a64ce992d61c9430f4c1f983e177439681e491a7234c13f40538066014a581cb031612303a64ccc0319fe09e2630cc01070632643834c5f8e7224421e1c3c317fd27d61f0844913e916166018ff51ff616123d6c7ad089119c63388677181923e63bd88f9134207921e1c3c313ae342a548c2dd0e1d0ae662f8d6d19d20ae22a1c54315212aee6748d6d15751e7e62f879e8efb35b4674877c8fbf317c3ef447598be11d21a5cd6d06950c0662f8d6d19d2318418047979ada33a43cb47759ada33a43ba46bd9ada1af2588cd6d19d22c42318cd6d19d218c214dcd6d053513c667484f08e9f33a46b6874e8f7f33a43df400b99d2002c7278e6287c3150c1f044498a861122689cc5f1ec134466748e4c9a1f33a47254d0d98be3d8a685c3c3030e170c2db85cb0b9a17245fd8cfd1472300c33f854d171210145e583e317f93226168821b03d5276e3228b2e9343297c396871491a7300449e88d319320e0a45ac7cd0fa21c5a1e1c3c313b6170c2db85cb0b92314c4008187116a19fc680843b10ea08f45fe855711c21a8c4d08c8918061c6c397882105fe0c3c1348281053933fe27a88210e39254e6008a7d0e721c5a1e1c5c30b6e172c2e685c918a633fc1e18bfd12a63002684c6710d2a19b24a9c4051002061c3f9867f1a0210ec43a823d0aae238435189a11912300c30784d30e5e208440f82ff17f60c3c134828104f230d43c1827f105e340c53189528787170c2e486a90785180e4a3872e875b180c1d683ce80a7014c0184c5d8cda31743324d0784e21f1a67fccff1801262645389889a0b05f43804cff99fe10142e185c90d4610ea681c039191534060c3867f0a9933fe6018aab15cd2a365258ab281f719c433680fb0aa9001e6748c5f1ada3cac00347b18a861ec45464cfd8a3a2aa451c8c0299f713bc732408d8302301c046827299f33a1c7288794926324c43028b228d331a643558c388f331e6419e4cf796822c9267acb3915422c92679c33708ad33c606f88c5814a09f202bc90310aa2312016c02d00ae135a637c0a3011207b235dc18718dd150e2a186bb1806415c5e190588a87150c5fe46bba0ae1acc82c42259cea1aea111c223044a0672677c3a1192a0e52676c2cd059209f2675c1c117f5212e0be884a99d3390411c8e4295d72ff47338e7315d521be33e83fb0cc908e65ff886f04722ff2673c4050d52198a665c6d507f611423f9c7f31001198e665866299cb055c09c4ce380ae09f2662ca5f1989338618d80d293a31aa44e84cdf97ca3ffa66ec50911f71aa420941c5838a23ea66dc79b06c9228e04180a5114530f622d8c3d08b933661d983f30869335e5fc80990986058a66ac5090cfe27121adcd6d1b2a29a41ad4cd384f22fc439d4b158d521b720b9c17f02e50aa62da82a886a735b41a98b1498d7396c7378c6a891b1aa42464cd1955e) (ReplayFast.packedGroup 6 0x340a6c9c5a90b4e09f26abcd57200d31ae2078c6a9b230a7c03482a698d70e6c6148600978b3a143cc477d978a31aa19ec77d06792f365e68bf89b1f19fc61486649b1b29b44cb49539802251c4a945ff8d5217fa6c5ca71124927be33f89ee9b1310c413c48fd94be2cf447e4d87985234025ccc4f10f0923f647e8b988887110c5fc4d8594e228fa4fac7a90c6e27d2224c7a90891360e60086451a7a257c30a44e389c60dca6b2cd65093914d629a853b03d307ac61081e885e70bcc6874b9d973a343a689cf4d1a25359659c88411ac935f6481867a95e70e4452b4acb8d4610145d4833709ba02cc58a823f04821bbc3738af295832b2c5608b2c9ae726446b94bc5978a3a126bdc4b70745001e5fd8e191402001a6bccb3d11fa2be26bbc3310ea935d626e813308a535ce3388d708f7b36a40ab8da68dbf2a843de444987ca18dc1f086df06b2112417c4d718aaa311c2a74d6f92021c4225cc5f10cee12e417086ea9adb2154494484b8376212a6b5c0430be612dc56483a29ad3239c3874d67828e087403e4d519b4e35360ac8d4c937b26f43224d359312222444381da990713d45914c6f97862ed4331c4050cc52c06580827e986f29046774bc58d8e399a3cdc79b06c918968039009095616bc2d686248c0306ec3004b4389ba2f3a586c2e9026d2bde05982e917b50cfe0b8816d02de0cfa47bc5ad0aa9017602e810a91a3240c46848c1843634d242bc3611ffd0cb6033832c8f3733e43cd481990ae20622a8c5511906152a0bcc1790e29069e0d387148d130bfc63c458f961a23da2acce0517f6386450088c08583344c5a14119806a2fe2011c02302322ff45fd855918b202cc160455980462fec08c893e85830ba4561425d9e6a047a08ccc53030e046433f8d508233008c08c849f0a02314c6758bfb0d4617f43088c01186e2aa42b1855917f203446a08bf905b21a240c3858f09ba2cec6b085930372153c12e82c114672bdc606455997fe04646298023093e140461b84050ab11a260c385f10d1215322c7c6830b1e153a2aec34709de3a122acc6a3156e191443684dd030e30d405a84530ab61a342a7449f98a62a843de41198046140468a80230a02314c08c8ceb18dd046608c80230a021a8c0c3867f080a1b2c3a6823d0476156401185010cfe127c351874d047608f42028a3317f51566187854f0ab616442c78bfb1ace2fec2c7855d0ab6046426e87550ab2114c02c8bc509ae038c08e807d006609a425088829acf20d461c84cf1029127e33f80230a021a8c202849f0e9a220c11d86ee946712844418269019e28cc5fc4d658bc22cb268ac6a31a2905860b0815e9ac70a2c13e42c985921bea6a7c03b03d915662ad85590b260142637cb270c0f12743034c378f7a181c5964b1796822cb2578ce9d069919ee42a88e70e2112d636584b50cf525ae3228875983a240c2cb438b8d4609a41c58af08ee738d4687449d964e32fc591449b9592220a187c5011a0107e6340849c823f3d2c68940239802300c0118bff18a634ec40b81870cfe35443228bfb05b20a0c24d851d1552340407484050f0607e443a843b0be2047c5fe886b12d634246a0848b0926128c59d830f14ae1dcc0b1496b850610145238d41147e13a406880cf18de30da24dcd5119d6353c6048647185107e65ff8c01180634ec6298aad0d9604642028023102e061c33f8bfb15aa3544322828319d60b645238d410942129424b8a3f019e30a424d8d010a9e2c5c07481f9008a00ec4b589af12f6358c601886b0eca187c1458d371ac22f0c06480509ac72ff43c1c2370d5211ba3b2c7830ec935864fe83911a7d31be34a844d1676295a0fcc91b18de07e40fb813b1676169c1c848c186aa13c2327c23b047a09a224dc841165a353c5a0864f185201340f5849b05060bfc46086449abf0114021896e893715342a586410935216642c83029abb2d8c0a14ce994be33a26adcc59054135660c986dc9aaf0f048044d5590da165a5f4c6ef17d1354e2788e5a87af027c1eb430b85fe0c2a6a8cb23157b2af45934d4f8f7a2cb45a0854c9a930a8c2f785b499f313c43ca4bed96822c9a269c81f161a134a311c6370c3b1b7c22440ed81d203b40f5444188822dea30dc0390ea116c639a800517d50d1e72d83468937028c02843d3800a18a2024cbe5208a01221bbc33d1cb63a641a3ce65180a39bc67c40ff9d320cf2047c08f0df9014622e8815165501267ff90110f521ec2011cbf91496300c6298377094a125c24d811917fe24945568d47030e1b2c30e867f19d621045fd8c01181634ec13c82830ede16c4680854f168217cc2f683d30c36188c1a3805100922fe43b781870d521a545fe8c1d186a02d452b8d49026e07e4011891b05ba0b446a683a08093199c11c823b186a02d452b84530bde116417f807501fe03941858d49181a003c5f6837505a201246374d4d82b630326a4cd4917f116c62d88c2917fa352e05986e69a930bc40fb82e7121e30340f6815b0e5a1772237c51d155211ba027c21d009e1d4247ccbf911ce23e26a3ca990f7919d634a86750cd119ee16d867a9a8b2d045964d438cfe061c2f98c290a9934ce2f98d009a53035c05781368c3b2c8c59385071532181e5a08d00878316b42d7827c86ef2fe4187cc03180234ec26e8c53061e)))) (q (q (ReplayFast.packedGroup 6 0xcdc2ef4e1fa0221ec63d487b09c3b191460b4e1b97f6084c4788834986726bc6194d3f828a34fa1b2ce6706c92c0e5819006961b02b4586438d81f203f40f2409181220e3270bc2691026322a70ac05f04d137de19088348d7b365453486bc951f142c6fb48b1916220420e8cf1703a112ee25d8a8e918f250c4634e1390aa2132116c00d06f2025437e42279c5638b45fd822d044d1f7605a87dd026d3846473868d013630c616e8c309c1f029404182a08dbb2ff40c686dc810b01ec0428bb89c1b0b740c381e49c170fbc4174def98022d4c6f74d8594a2278c6c24e0987662f4a703c45909d21c5a14bc8f317060a5a6f7cc01128e29f438b4cfb980614142b04a138be2284a61dcb410bca323a3ccc6851bdd15762e2899100b20b9c0a9813a89e32fe404e82d918750cf61a987b51c421dcc1aa84f10aba39443ba833d19f61e62701c2390f4d38063528666975b06142c9854e871b061c5d640eb871a03aa6ffc23717f937f6476870e9bd70bc46f54dfb815204e26fcc23705452eee11c870e8deb0bbc1a7410797761bd2080c107020105ce1198172820304041354df784d208d40b94df591da1c3a6f9c2e917f9089e113827c8e8b0bc43a24089811209aa6f8c2c704d51d1647687449433300c7fb83e7143137be3938c0e97d72fe43bd83c4839307245f54ded8106028c5dc4deb83360bea163c2cb058e09f26f4c18d0555378e5fe82e91bc5236e11d88da995728043b94bdf831e2f7a39ec73d0e8232ac5fe4de78d3e30326f2c2370d52199a6f1cbfd0d4a066414f4de191ca332438745ff8bfe2ff26cbc07f1b2d05fe0e3823b032a05fa2bcc2af0af12fae0e382688af306142bc4b4790c2239438749db96722a644ed4ae795622b9a4ddc0d105d202cc26e8b46936b239c38747d59e5630043ec87d51e823d0c4dd8f39136a2abc5f58ddf9d0a0d32633c8b718ce33b26d5c6451905364e0dc827c994336a46d381571941126e24d82689a4314745914ca19836364c6a841d98e5e328421c40fb81f627340ec481b956e0b3a20ccaaf1b55076607d8a33180103ee690802301f62d046298bff165a07644ec8645164d05ae0b5881b0831377659c8b2c867f300c54c833e9bb727544ec86450a0d37665fc87250fda1c4a6ebc06f04f903ee6298bff01f6275469089d90c8a375c2838d009baf27544ec8dd58c8a12726e9cb3b181a0b9c0a1476b8ed62ff26e8c1bd0c8d373e3c9873e9a4316dc33f8509030e15345fd80fb17fe18146018c53153227544ec8d209b9b1c94389435b97f236041ad4dcb8032005c00d89fc9b933d3c3ef4dc799b61b1c6864dc58a021a8c3334dc39a1a1e5c3638cda997324bc6804179997205e414e4abd957a2c8a303cb270a0e181a6e0c92f12dd1ab6497897883631ab40d8874283a3300479586b90f3d06c60d881d09a5b0dac6964a899a5209a2501c08f04d10d6650183ef06b1076e16c8a8883a31c6c0ed81d104fd36fe2f281870d1a155a6decbeb00061cd21acc4690ead0be61ac82f89b77239c46e4db9815204fa6dbc3a9179536ce2028db29aa335446d44d7b808635ea6dac2ff128e2ea26d9c4dd0c05368e7cc83729ab312b41b948f984a2093447c4d1d942a18a264fcab51e711d9e1208766979f0b8463b4b95993e11b21f1c68107e60f8a301c6a9179d03ee07d8da2847f2ff4354823f1ab103360668b94883321544c488848823104420c845886c7300c5d9860286a30d441b1433f9806347419f45bb85d202cc26e85ba980b301407f4bcd97f2297c38f8bcc990b253464283ec9b63073c26b4daf85b2094c0844dad85360d526d5cf391b4b3d3c5e143ed87f60fb26d1c023146630026d0cfeb1ff6404c3d483e506b20be430e863707ce40326cfcf170c7936761f9819d08b1366e54d8bca972b02bc09f47858c4a40422aece511cb21e142ae4b8f971e2e542a446db9802314c5918ab715720b7c5fd8d830db536667c48f9a9a2701642e24d118166295a5dfc6ef0dcd1e765df86f48c7b18f408f8d130d723cb43ce4bf38a0219fc5f94d0d9ca21dd466d8cfb06c92fde3408bf28e1b2edc52e439784fe0e5c3864719824e1c6213ac8ed04e91f260b2816917ed0d7e3e4835e85fb0bf41af47cb8f921f2a1f0c2fd0f950d661f0835886a30f841a847df9a1a1f7a687cd0d1ee92f0e6868f7286730ce468842ed85da34421a6ce9f06991ad671b8d0e8d671acc6018bc30d6a2ff2162c2c517f1307e60f8bf895972b2c5fe492992522ffa6b6cd6d17fd21d643a8bfe8cf719ec5ff4d7d8cf62ffa468c8d117fd33be33d8bfe996f275c6054b7996a62de258acb1517f926864d08bf893a308dc4e8462f803e006c3174a9f89fe06fc2f28a38903335f45ff46018a22180225cc6cb097117d654f8818896b17d425a4ad799de2fe24f3ccb71805022e066808a877f0efc60149c993ce2fea3bec9dd13910fc61f88ad6864f019c193431380ce0c4a1a3c77d068d33c603b8cf09b1300ec0a3821d00b201f22d4c3c10aa1169e2d385a9072103ae27a8d8881d303a407585509467291c55942cf8c8a2c9a162c2cf058a2cec5194b03960640224e1c9c30e11365e1c8813a9a070b74387482186da340a142c0950509028660188211a15023e050808e962306f40dd826886cb2c441b24d03837a) (q (ReplayFast.packedGroup 6 0xe9c5168e6b029a039460685f103d200a2155c30b06860e12151c2e901660a8c1558e4d0336300c2f58db5155231bc38e4535816612ec41c87530ee2300c28e8c530d62328a1d0c2370942339a013c2370942339c5ff8235004e2aa40b083a1180229d45a98c8f16462ab459e8841077a1d2464b84e507b62fe4521867d018231121d0ca7716a210920b0cb4d1239038e071807c81832144220402987420b7460f4027804e2ffc4218bfb18061ac40cc80270946128411b802919ce2ffc29a8bfb18061ac40cc80270946126425082370052339c5ff8c0114ea1fec249848b0a3a2adc55c81bb01822adc141875f05be2fe439c8e80818309a4060899f16ca164c3088eaf1c4a0f6c64b870f17f20b747558a1302c2162a29ac93116ca06ec13480b10b3e214c468829e804f08dc2508ce70baa009c11b84a30a6a00044f58c03032e30041348a750ebe3a9229ac535148e275c2728c008a6b30042518bfb046e2ffc2ea8067004e1c8424c848b0926330c6c283bd14ea3a945fd84a3046e2ffc2ea8067004e1c846618535107237846818a1a8a6b08dc251875f0baa009c5fd8c0303321ac4249848b0932065c31d8a050a0a09a47548967018202f44cf857f0b2614d430889fd141a10ca752cc9717f136165fd8c0303322ae441f893110a618ec1094b658182030c2bf4a0d85c22d92390cc0303321ac4095812702ca3a045fc8197180229d43af82690a0a0304757857e8bab128411b84a317fe300c6008ea5004a339c2ea8a75000227ac64b8bf90ebe065c13445d58e42210462f87390baa0bda390c4a1046e2fec5ff84990916124c6008ea5004a300c673872114ea1fec6618d850c2217f431d893109ae191417288b3032e0a0c16e82690cfa284c05e8a0c9b0b2fec2508499092608dc6018ce70916300453a87fb033218ec1084a0d833a10ca390cbfb17fe300c0cc8ab7141a1c8441c8b3f1986185442982fa941b2a845fd851d15722adc5ff8a750ff6300c35881971b0a145c26b8eaf19860b7c1de88b30506325c16e826917f2372c5064eaf824e3aba752c499094208dc60186b11d4a14744144ea5894208dc5fd8bff0932124c11a8c0114ea339c3fd848b0ea63a9453a87fb0c753a965fd851718a6302475a4d859d52300c358819912ce20d410e8d851d4918ee60186b1043a08645688d85106a3aa431d89189b0b28140388d8517f13ad63468751123239b441a4eb394861102758c29d1a8138964f18e24876f314c5a98c030d620eda757c7391b062352752cc0315a20fa450b81b90ada184415b85f1033908d61be837b046a3a9274ec2e91d393ab65a98a7e9d5719f45424ea998061ac42b14ea586fa0dec5fd8ea500222a3a753cb5313b53a9625188130162083a34dc6af0d3630e2751c3b31879177e17f89431282177c6014a278aa6289c0f544418d0a1102750cc01079e15241d54ca38ac6393450b8ca29d3f27345194e9d81660bd274dc1870be6195a6f0cbff10723782292c28b0a4932be1098e79195d3a66327894c9d2f1a3418d85ce9d2b0c946b84e93896212a461c4e8f80ee01ac1504e49896212a44c84dbf864235c26aac95f074e25640d94c498782312413e4c43855e06e2595c1870d1a310c35d448189fe09f42e283211b7d11e67c8847909010236476808d1c91289e0268a2692230c5c215453b97fe19142cb82f10c59057e29e81830a762f4c30b8b2a82bb057c0b0815d0b89162e089858b0b891c7e6aa8bfe886f244438f84369d1b13fc4c883c88dd71b343754ad98966024c7418163085e01d456c4e8b828a162a741c4b3012610aa137c09b04dd25a61d38b9312d1325664a89729d031914488495398022d4c4a94e7f8636153a6c5c9cd1b1512ee55484ba9cf3084c01782fa9cef0e4415d8b3a9953166c65485969ceb0b640c381db18a2078a71ace35164d37ae6f58e7198a20832625c51d0a1214046258b289cdb026c4e0c467085d0aa61548bfc8ecf024c3b347539072270225dcb53178d0e563a983950e26027c25d842a958f0bc41748bff158e165a2c4c5890afd043e5fc810f018e0e42510ca1d1442303a68ecdc31a3a336a545c873151529365fc8a5114991e9617f894708ad0cae0a584d502790c46188832a86df09f418f836e868b1e941a24347868e03fa735c4e914da11625efcc0304fa17145ef43cb94da0f2a6f4c2af1bd139a6029827c9cc7012c01581389cc3031422f4e578636153272acbfb04fa20d40408bb89ca72fec0df860514de18b4727cbfb106a09f40c78bb89c9b066417482aa9c9720d41094e49915e09f2723cbf9043220d41c88e458132058a721c46700e210ba720c2191c812c3e1de8b0e9c8306341094e3f8c8a26d26dcc1451b7138f6049816280a3300c10c821d106a0cc402848df97fe237c47f8710875f24141d74e3b97f20b6401d81088b9f061c2e74e399fea3fac7fd85852026112271bcb271c6b3304592407180e2018c22c4be180ea019422c4aeb97c210b24f9ce5915d639d44f94e33803a005c05483b308b138c65fc877b14960e82717cc0114da251c38b4e2985ba08e438740cb88ce02a40a280ca9c4f17940c38835037e07a2712c3050bbd37c65a08b3f03d51a0e3418df080a301442b0474f98361ef413e434786a61ed471087731cb61d3c1a3833c9c47) (ReplayFast.packedGroup 6 0x2d4c2458c091bb60414010801b1c1132c611b8bfc83cf30cc4d787251961041630b842b106a04140f34ea5847a30a22d8ce51046e39647488bfd1cca39bc07f85b11d090796126825103c93a8e06280db08b90e26128824d107502fe05f8bff1d460a6c6ca83531b0235fc7028b13046e193c7488bfd1cca00d407f890317f6386450081bd019e38843b982d9064a08e467787111ca21ee43dd8e591cde3a1473d824503ca2d041c4896e9d472e742ac832e86ef3a44578432f846e3a441bb41b7836e0cba452c90511493a7e601827d07660cc421980dd0ac131361988c4c9d13007c010801b0cfa2e52692c4051b6933066928bf8965f2d4c597472b98061cac66087309d032ffc48187109ce739cc7444e798f7a16c212ecc011e561ae412e4a8787e62a1a726c06900ee11621f1c5bf07c539061f78ea29c731dec3e34e2d91e62be245cc8b903b138ae5a98b2c97eb1a8c5fa4317862e126a712c4cf09f9325639b8c949c2f239c70b4e1d96fa297267bc1a50e0d32be57486451b7530b63458c2c8327064c46c427380de32bc1394c998a3a16e467b4ab197820aec64c4a558c8a2ac237bcb3711e629545c186f68beb20fc2fa43b5855e0ed2558cb5316451cee2f98881109e0ecc01f891a87530ea413c89430e76255463044c79562250c2634e178eee2b5a709c77704fd339602c8ce49ab72cfc6ad4e0d97f608746fec91b0056135a6fac67d0749317e2f18a3893d3210462f494b93d2252a6f6cab905be0f444a5468f86461a3a6f3c3ef1231378610c891a9677178c1e185da95fb01bc513464b8a8e0b7a2cec67d0c960c8c57e85568b330bc43b14341868216642ce8b3a9b8329b438b4dbf8d4632726d7c67d078223dc1e4818304f923de19088f68a5f2ffc41c852e9b4319f454249c181322702658ccb112e114d64078534937f26fc60141918322161a6c2cfff1016387a0fac71703ea1c122e7c3190b9d35e62b68cc319c7007c51643a58d460e921dbcb5318062fec19b83b691a714044c8855288632aac21847878146338a16bcc010f0e248c16b88d29ab720e471a4c7195562cb2039c6d118e10196032807305412ef65fd861103322ef2041c083041907660ec8c028b4f169c59d43cb87963002669c2791282334a66bcbf9028a335a6a4ca75192d34f62598ad097af0f445eb496592ca0e9a691c6a307e629ba688c37d00a50bd605782f49a0b12cc5164cc38ada2d925efcc0309fe181450b856317be0e4465cc059028132a61be80ce994717e43048c0c992b26bc1d54c6f84d2142c68249b7980226bc4db4c67948e370262bcbfb037a0ba402f86e89457300c27f8a2a988b19f42808e0086c7300c5a98362987b034454b4c319552307e5a98b22982f0fbc7364bcf9ab60a7a529c165024e256e5548b5314151c8e5ff83ef13c62acc5288bf91d3e210404e895b14a60a0456288310636193c04e8165024e04ac06887231a7a2f3c178850d12c12f3e26e844717b5256e03389e31566251c53682f712b62d4c4d34b958a022d9613e85c51b7d2d46675891b109e2fea5a3c72d073a25d2575c6a901660ba42f7813917c209f22ffcdff0bfd2b9e1928cb895b30b7c3a94a9d90c2239c4594a95956e0b7c39c87209517036c06f854a884b2d642124a7794ea1fea530c5130daa345251bc067132528ce2f2856c945b2fe41c88e4504f926d636989b494371db456b442595021092506cbfb0c0a2a524fdcc9512ed27760cc8e78939b0bfc4a38c3c936b136c1a7491d87e624724b0c2d91435247641c8bfb19d61794484891d07662c6c33e8a8517a6294c1928d5f03b524c634a8de6923b20e45fd80170036389a484c183043207a2463c1bf147109be346826e917731cc6328bac916313bc4e38bfc909713a41e340859bda02142a546db8db62ffa19cc3391c560bb45898e0518ae38b2186cbf9008a0c32046c8e70119210e56c8bf88b7716ec5fe48379a922ff23eec9031c25126e182849a8f93269451b479d846e20da318c6451a7907260e48e16868f18c41a347679c3a2ffa0b8cdf517fd05ae0b8816a8e9336bc5fc470d93c61c3238cc1650e311c860938e8084af095c458422d847a08b237ece4117f518ee4738c308bd72a7446345df91da383214bca61052d17565a38bfe8b3f37f45ff457f939a28ca2b8c9b517fd05fe28d817e898b13145e745359b4238e2218c9cf086114366548bfe893310043b340cb8132032a249c9ed151511e65fe8b950e85114e17887dc82e714340b943a1982e2ffa1c2c8bb18cd0e064ee8ae686872e1c6bc430b92121e7215dc9d31a450aae4f587c8854711e47c7423581362baa113c01b002e089a061c31d08c626ca05cc9ed12ad009e3548bfb046a08dc01384a31d3a124c68882e9016604dc60083a109422ffc0338d4b09320a8c03980b90576030c11a83a1004e2fec251849305d202cc09b8c0100ce352c24c85eb1b6a323c717838312c2114c2f783810ae20aaa15dcc030332171428282830576314c2c083310b690aee28e8c010a0e2cb441f88410c8a0ef42ef89fb0f9102e674e8d1105d202cc09b8c010a6a019c6a580b90bd638bc2f785b4817302e4039884b1802019c0598c031d5206642e2827d106a259c4cf8561077e0a2c15d818304d20bfc6298611040a1bf41c18717013e))) (q (q (ReplayFast.packedGroup 6 0x1ad470c824486df15941b742fb85f62fea23dc2ff0e090a6623d883485270a4c14c82149d070c8c33e8e829d5b20e456a8bfa9d172e6465a80ff1d0f13bc6fa4831896620c2733ca010ee530de61b8bf89aef280467c414385d202cc068814296bb0ba45ae4471906a35dc235c83508d611c461c4de397fa21e46f14e5f8132042272ec3f30d46193c62d41f98d4607e2477c8ef04ad396e4978a4712ed385e02c83b2942329b44f28a109beb399467c4d258e5229444b84c6587de2b4448c806d04f9153e2a98c650a9d1efe5fe8e6709de01867378dde80bb018402e429b85361ad470c8dac85fb1efc17e43a98752300232dc8a90cb50d2e755834a97873d445e14d0f9ea2343a3efcf510fbd2ad67a78d0e86ab2ad41aa4d13956a3cea557caaf06a934465578f3a869b3a1c1a640ff9d0e03fa19cc3391cb931d619c8e5e80170ce400542ed85da397255dc2ed1cbd2a26176800a8f2b2aec3ca477f9576396a1a9c3530efd1ed61a987b485370a6c3bf4a0395122fea495cc7512550c5e3778a028027004c18b4caf90aa32ba5a8c83916a1317e0098d1297c71aa4692419197fa300c7078190950713fc62f4945955625121a7c4e7069d071e2f28a8282ef071c0bb48b793ae2e320e1c1c3116d134e2698c02876b0ed45fe4b979c2e2fe2511c3f31be9277e7458bf893872e5c5f1479d95323ab238cc5010f3904ae09587188ffb288c5ff422d81ae08b2380c70117fd09563fe82548fd7314c3f54407880e2922375c9df0dd521ce4e18bfa84cb09945fc4233801e21ca0c9c23303251c8606c8d1082cb0594390484b98a6212a635cc6b073d3ade5388bf1147d3ad6523829d09c93abe41c8b3f1c6934b636a8d2c91b7137457b42fd8f82236c17e4eab85361ed2742c513118d39c65fe8e650d8e39ca6f5cd9514d20d2a6e3c391022936c64818cee9a5f03745134a8989ba18b402c81bb037a2a225f0c0a917c204e25dec2dd0e1d1dd65a98d4681231dd404842c19e563cd41604a2391ca34ba032c15d17f62ff41758199177a01942e2428597f628b472382e917a201646d8422d87fa0a12008c011045924ae4958a22976317141e083628af32fec178819b1bd50d9611b857882370274340823b176102466e38364801b004c006864f0121020e08e811b01060e420c5c18b07650d3e177869f0da20d3a6fbc17d0376326c6fb81e89c7b2b4c2fd8a569c3f24241c848f78cfa3a2447b81d888c7118c5ee4c6f8c120d3a0e2c1c518dd0d161a2861c9c0310144dd454998020f3c2a487068b530c942d4486790ce2fea380c8390ba905de0bb818b0a421c026e7cf7b141d361620283a49a272fe40698e3c99ef33dc38b4cfd97f21ca40d94c3d987a2fe22dec6d50b7932c620286d50cd917ae4f585ea94070c14501405b8082016c23b4ca781522f8452b4c8797f630e40df8bb881e3012c0784c638cfe140411b8e0098b71a0436a85130cdd31360198268984719fc6e24873802621ca57ac23d0c9e21ce18c8d428ebb2ffc41c86268dd721cc3ae452394be30ca148caf5052111fe04a852288f711fc23d8c388d171a2c16d84b10dd52fa61b586d50bb52926009801117d1270e0df8021003a00643028e4e916f14840bd462798462ffa2eec72d0c4d065e0cb826884cb29242ee413d89ba04f212dc3b304fa313422e425584c6096c12a82650c56270a15ac8b7056a2ff25fac3f317e92e76629860509390bee73882fa8d2317943484b59863e09f2083cb59120e041a5c9cbe51b092d1e7ff8e1e95c319fc6f24ac9828e00ec08a4ab1976e373a52ac1bf0bca33f250acaa11649271e0a28c6291b727cc578411991ce046245ccb39124e25ba43dc8b9180519a63348c870ccd20460b2812714a91fae03383c68f9f16442c9839109ba05043f58d12873f21e41cf46918a122b9a2ecc4e914ea2f6a2d8c325168d08d61d9823504f915663488b8b0cd514963b686448a37191459142a38a4a0a8a200c40110f50b2628d88da830308640c082c886ab1f3c7958f38865f1a8c65340bf817e365414d8b9d0ab20cba188cc03128e10c45584247857603aa05fc0bf1b020d4c5ce8559065d02fe11c824717f62ffc481884d180229d4179832f0ab20d4c6bf824717fe240c5fd80bf18060b6433d8b53136e372c2d84247846e2ff2122c35306a902fe75588111ca202fc6008ac8817f204474880ff1d560a6c6ca823717fa0d4c6c08e651ca235fc05f823918023a043dd87b9196208dc5fe82d9047a08ec62d8e7b142a271c5708acd048a091c18880cf17f50c46068826907362e4c25b83110bb132c67428e6f05e63962564ce9101fe0a6c6ca83531b0208dc7328bfd1afe08f411d8c5b017e08e45648e810f761ee41798e591cde3a1473d8a15138e09145c947e98f2629f43f44b93874e2e4c51a897516720c942a6481199623aac14d8d9504723a0475583531b02239c5ff416b91ce1dec5cd816a89f71b2c3688c0c84af26b44d5825709f62042755cb9d0ab20cba752ca511449196e45386190cb5289650a89c7144938262028ba88a7b14dc29e81e8972725c41d38c0086830e441a083310ac128961d3865b9726289226fc3fb09bd02fe32d8639017e3a941798bff065e156414d8d9506a636046bf8bfb019e00d40de851d0ba214046018c011a92) (ReplayFast.packedGroup 6 0xfbc473800b14c612cc11a8491091e12240298067006201b476c8c0080db2a1c60180f50f9a1c4c0ba8eb7107e15c2018c00b0966239c53184b1092212a4245848900a6213c628821b043e019c498845908ba01b406287cd12061c4c5fe80a90e5a02c441a80310652180413440c59806213c244821b043e12c4254893108ba0bfc248848f0916314410c821d05e234a45a589f9106a2ff460080c50192053440b843f04b605846468aad181223dc59e87d3185103d61788b4b13f20504229883517fa00145e080f4829b12a46378e9318fe0eec12f842c81eb0acc13f814d172d01e660189891112221c4528aff0e5501b610c821d0d323272029c00b14c60bc4473806700da03d41d884d7042a314c601819b155a351c244848b0966123c248823500a6300c178806715522c8c0cf83bd147e1f844fc845317fa2ed469a874080a719f402982f100ce27e462e8ce70f9a143c43c81890e25014e5fe8903100634a409b8b4b18022ff433e819b1806239c10b851d087e30bc359844d00f21d0443889890c3209a449e805300621cc41e085b11ae1085e5fe8c03155a05845968d35167a1cf43e986b3185219b20c4c72d006101b61788067037e0ec42e4800b096612c4248848b0912019c17881bf076217e4304876904ca239c53184b3046a1244245848900ce0bc40df84d718060ec462987690336295403685e50916295424884b30912019c1788c01037e0ec462987690336135c53188e70dd2085c76c84910966122403382f109ae300c0cd88e705fe27347208415082e3a742d983950e723b6c39681890df1085e20d871d042e08c44fc89010f9a1f8464b8c610e262da41e7895f15f101b65fe8bb51a6a01b2132cccf17fa240c6948141026e132422885090d2a113403c88711a9a09940e4423583463732073cb491a4901b6229873c80c7144464d400b91ce002c10c84d480171a0418e80e70e521cb448d8261046a039c394852902ea111c26e806705e20c7426b8c0300da314c6a389191fca239c031872d085210f4005876d1b5631c45a0875080173dec25f8f671e2e386400582f318ea1f045008e05120636546d68d53044a1f2c7488af1155e11d43f2901900ce0bc426b88e70526301478f8d1317863e1c7cd835718023fd460186b90ea214dc61d9007208a20243d88f2b20223cd47ff811f1dc10a4e374829315ee09f46728ad68e172304170819c8b67019c3e684dd02ae2d72294c31d01ce1cb4394891b04c2300403382f1063a135c6018bfd01ce1ca439684290ea214a461d8de4888f0c7407387290e5a17943a8406388ce018c217406d863a0bc44738067076201fc26a4063813e0bc403389c100c601b456b87cd088d1356427821d05e2019c1f48a3d0cfa368448c8ad7106a1f340a88063088f137409c431d838215c211ac447043a0864427868d08660c7411a414f8152053c26a813886d30da42ed44cb864619f4219444781ce03d439685f30e521d4207acceb0ae1039e47380e701ea10f652882f100ce19f41f4842b087a111c222884f063615c40e0819f107e085475b81370dde129403c882a87ff070426b41f1846e0ffa07ac8e701ea213c38a89b281eb3b7c2b8883911ce039c528819f03820bc403384d716c2300c0cd867d07d224642158467064a061c4ba896f1be206945a081ff167a0b6475c81b30e261db40ea87cd03e20cb43a3874b099616cc402870b16c624fc2ff86e9120a22ac60740e794a20bc4033809f07721f1c07380f50f9a050276fcedf0ae13b865f28dcf06e53b7e41c81c1064626cc39d82611db91c565288321113628f438a4edd864619f42154d4b8aee15f417d480388a633ba3e9c82100be0a0417884dd1806222c6458bf90e5a294438981b30e2a07543e9876d1a96050413c8bfd10061ffc4a18905181e14fe29f8b0703b11556229805f17f504f632288cf1869029e61485548147031406d80a280eb029c6d98075027925a65288b3912d13b6e52883bd09c9012e5a9804a9db3278c65945d38a3a33ac2e98b229daf2d04593404b90ee300a015c02b009611da76ac9d716f534c636a8d30968f202c7fa8b4689df13bc65a4ed39ca23a2a349c69d0d2630325c9c37306ae2e4a52dc09d14b53b462f289089d9f300c3028a2a9c5f2d4c7174ecd980614042b14ecb907e2c9250dc8e714353b2639e86b30875344678f8d109c73239c71c4c7b8cfa317222ac64f1909028e22a8c7b08b500be051802f04f90d061a08c029b0b17944848da099fb19fc67e4af389ba2bca67ec4c718061b546c2891318062fec36a8a9e9507204c54f44c79506142460089eb098e179468044f399fa13ca75fc0af041d32ce5288ab2950730044a1891492730da454145358bca34021b0c3611ffe14d21fac3f5196502260528088900f249c40342a997fa24e4154413f97f2035475f402f8f0e00bc09f4ec78e7e15e43a04ec5837e17a44574ec38e5a1d425f4c5e917d135be76087de91c7238c6b7447d98723a4c23e842e97872f0c760cf2b1e6909965fc872d14a2099275fc82504d121de6298bfb05d2066402c82fa82e321dc0b84ebd846e331a2d0cbf90966168265cc14719713aee2f285de9d730b7416c8714927f20d413e804b0ea11ad65fe80b3127e316456141b584720bc42cb41af835e06d439e435386a6)) (q (ReplayFast.packedGroup 6 0x36e460188610d4614042b1883509ae0bc46008a4700ce36e441a87fb05c6260448d8d61008a28d4484428f97f217cc021875084a707046188c0083c321844728d2a833f21844728d2a829724743ce4135940a28aa097c6b91b49048678f84f11e2d047611c8d2a821f293c4e140c78ab208dc063410d85e2135a063c10d018e30045a98bf91a8e24743ce410d98022ff406385f50ab22fe40868c010be630940218388821b14dc19340c78ab2031c11b8bfc818f30042ac80c70472234441f80c70e721cdc2788bf9061a12cc2ac87dd1806019c3ed810d0c0a300c629850104722fe448182e31aca043c096812304a6058a087c4d7023a0344087410d97f212cc11c890305c62ce41478993021a0bec316819b08da22a44538989133200140228e5f1c9d047626b821d0432348c0a9812f145904365fc84b3025a048c09a8bd102c60434197809f008a2fc453d898f0c61031e0638bfd17f2019c46d40c79802156411c8c0317f212cc0638e2901a22f440da8b9d00ce0bec0c78a2d1a46096c543410f97f212cc1fd8bef013e043c32e40c7838220fc0cf830d1806156411c8bf900ce078412d8bf109660fec0688ab3131e09e41418bef0f22027c0b1814b023a2fe40b1814b0292300c11c82e105c60bc426b821f1c8e1a4c5ec8c41018e18e42b0411d8cba00d4424810f09ae0bc414482ef02420474388887d072611e433684890cf219cc2fe8dd283c315645fc81c1180608e40338d230966034426e8db91c8e135c17882e317a2393c62986050dbe16c2087cbf902c6052c0a48c03043e08640f08e47021e13143498c410ac10c362ac85b31672291c4978c6712ee25440ba832710c60c3439984ed06263ac45528eb1130a20fc53f43279672319c0ba8a4712a214a419387470c920c344728839177514a659c8c6702ea24bc5238977130a26042948aa509a914a659c8c6702ea24bc52388a10a5116ce2ac8bf9008612dc3a445b1950e300a148cb4d16620a422c7cd8d180115ee4298507164515e630285130ab915665118c030ab2205c60045598b7a14246008bfd1446300c2ac85790bd6366c4f68ea68af31a04335445d97e21172223c4470bea049c5874575833e23722aec1bf17d114de39c8eb08a5325444b7832d1a720c32283c06718a60bea27bc3d709ee08e451144f78786239c38843d798020f5c60183c311ce166c388819f10be332427a86e089ab0a74492448d98a62c5a244c0670336084222ec61304f10f5e1eb8bfd078633ba1ebc3d70786239c20d85bc87af1aa46008c030786239c0338b5308361224054859b0e2233bc0cf886110be332420984f50002250c21f8b2d0312318439b89a912be256422e828b0cfa1aa41f98053004e123c25284971c86246413e8a3b18521d7c1eb8760891319f447383c3083612344308710831306245fe445d91ce384c68344519c42399a226cbfd1782248a223c8170f3a131c322443f8382143221ec8210b7d06261748188839b300c4a38b530e5e073418344298c022c34134441b84721c4220ac4150d8e377a20bcb531862141c47d44159aa61efa1eac85d107e36ea1e1c3950016218442a82390a1223ec5fe43958016218411c8855072a0fcc6228bfc872b002c42a8bfd119e218411c8c0318022d4c591851d11f508c61168a8e83cb12bc118402590de34040f2831b004a3a6215ec2bd07750d9e2bd857505f50ca65a98c8286070c9419189fa8567047c687429990722cfc593429396721784592426586ce223212fc0b51bc5096e5c5870c84871a7427086f481eb3c7c07a4235939e2512118c3230cfa132c30b8298842f0704387414f829e09f209ec67d09ae00b410c8b94814734ec09e407f87de246426e862d00fe028c13e41a18b8a05542ae418989ba2ff411f86ef13f1055e0e081bf1861054e26b821d065d05464eb8b8c829b1a8c280866c81eb344c5e140c99d2213ba062cb6318c9028e6328dfa80f3300c44b889317c631a2036cb5d0d9e1b241f9860308ca118411183b1042a328c0c6815315d5014e5f88cb280a32ff405986a91bf1011e3518e5280170fcc00580470fc21f5c181806c808f300403388e70016292c26e805301920cb435b890d05e201e407a8243018a23fc0238a3111fa0c742bf8995131a299c0288d47155a34ec45b827910b2184c051850f0a221bbc26e8283185215543c68791016a101442a805f14ae04dc1778cef0e222fe416e88e50232052c58884b9123630e410c86951395028e05a8803112a224436085d9094a38c433f81570cda1a8c395858f09ee35c413f80a31ac503d65258a3f13aa2764322857080a3300c26b86a30a020142054cb53155901e605486d50016292c26e806705e234a447e805301920cb435b890d063a239c28485e501ea090c0628c01132a26044c68a67029a172c01384a3102615e4229813713920f5403c8ec8829b292c51c85db18060f0c45b83250b6226940f2880081eb292c51f89d513b219142b840c9833e15c2062cbfd0eb22bdc0ea8e308153002c26e831d0ef60bc44738067006217a44108d291a5a1b541b585bf179a2fac51c85db18060f0c600857f0ae22b3c41f86e1053a249409e8047016a028c41a875080db292c51f89d51c7d014e0d181a11c71011e17880a917b61b040a88e308063010c0238cc08017) (ReplayFast.packedGroup 6 0x40e02c802d0281015e0818bfd0eba015a081cbfd00ae040c6018aa1156e239c4308cef0e1e1d9c0e0828305e221841f986a316ea3a2426e8957197a02d441a8c7909ae0cdc1648e1482072ff402b8c0100fe21840b281031206102c41f8eda8207300c430810302ea1a8c26e83ef051e07040e781d305e233d45918c530a0219f42a68ca50636280a0bac1031806015c1f784dd197a348c41a88e710c2112c17884d700b20cbc12c81b88207015c430831d1806015c1f784dd197a348c41a88e710c2040c280867d08960bc46fe81dd1985040e6008bfd00ae2e2c4308571108220fc37b83bd18220a9452e8ba707b2291468d405797fa05d402b8bfd02ea240c4308103156e35b43228e810f1a2dd45b786f110fa1cfa081c17517fa040c16e85308207040c5fe817517f21f746e581a589660fbc6018da10a0224240d28a168207040c0bacbfd0d8e39946c087b515121f0c5fc8ff718063cac60090191ef636546f58a691cce2aec73881e11e2e1ae43e587d904063d9c25f84750fca1ff47028175140207043bf8e9119ea2bc46028fe519a23c7c09783e71e6a3e1c08f8f9b141e0d5c1b9880917ca3ffc80887a907ca0be430e863714323fa419d87a103a238646e14175840612fc7bd8f2b17fa1b1c7328d810f6a2a243e18bf91bd636547338abb1ce2078478b87cb18021ae43ec8f6708ea1f945348e050efe39bc6ef8cd11b4a3e1c7cd8e91180a3c7c79a811f141e0dcc1b88a011fee300c80c83e7101205d47f28be51ffe40443d483e505f2187431b8a191fd20cec3d081d11c32370a0bacbf901a2137469f83ef18061a8c53782d902e9080e5fc830d01a2137469f8c030d461404101856300b20812186c7fd17fa2fe406884dd1a7e3004601807f13ae1a8c2808563061a171413e85610516242450b82ff1682314c3be82cf0706184c1d3430d81a221846e58cb905ba0bc43884205840a0c32189c67f11750c3650b827c84cf19fc63941e18ffa2b545fc407f90c201fc00588e70e21067e1f784dd193903b6493852480ff30040768aa900fe1ce45a98aad191e058459e80c1884a2aa443083bd09ca290c06041979136246a076c0ed10721752076cc0317f201fc430819f07de0c34600873901da01fc1868c010e72300c3588bf9033e12cc1f78a0500ce21840e081e10a3a0b7c7548283106a135c17882e31b9627f448d85c5037200d44cf8277032d07860e0830d033e2fe416c8c030d622fe425983ef140a019c6e580b70b8a024c0f0826713fa0cc47548cfb0a5a149c32340ed977a03b4189851d05be0a0c588831b004e220a189cc03033215ea076c4b307de2814076851d1d520c9c4fe430d80fe21845fe88d100fe2ff45fc819f09660fbc601806703822104186831305be02dc04f849281db12cc1f78a051806372c2e28b25168224244fe8a851a7a0cc431a809319f6158401a852d107502de6e584b307de2b441f48219030624244c981b909ae03b42f88611016d0c4e601867d03c10c3616e853083c3372c5028463150a20d40c181e113250ad660183310b221602133ca370432060c0f0cdf114f1067e03f89d71a823002081ca771801020e28183b680ff01fc43080830016239c2ba83d50779020e081807f00ce2fe40f088db17fa05441fb8aa91646314c71a8b4110c219f42318cf5033e13740688db9106a34a45ed81411b2e0e440418b1103060c6c2a541e1907e21041de41dd9c9e06966298c0882eb2f4424f8e4e82071374430807f13d627b4322810317f2019c0cf8bdb016a03446818bd111b62ff460183f7197a28bc67a82b50a3a2db416f817504ce17cc5a08a350c2a07740d281e084cf17145fc84b301a235e413383c8856b137428d8507031e36fa0f0c9891d8d067e17885968207002c6dd407f80fe23944308d2a80ff218403f800b11ce112a03fc10300fe2fe2081c1e10206218400588e70895040e60184dd07de32f4189810317f2034426e8c0310c20c32081c2b517f2019c4308c03033e0fbc18984dd197a20d426b82e705de0bc406882e31ac2264c48485fd0206067404e8ac486b7300c4848b411932185450b43138d4629ba186c1c1037a019c4268d0305e22f4409b827d015e063c58885050a0e0c6c24e85c10ad50ad65fc831300ce080c186419f833e218400588e708950a3e0e0859684a739f415a8e7a833f2fe40cf8d5b00fd067e0cf806717f2080c6c08bf90f6a37ac6558e0506b6280403388db1cca2ff43638abb1ce629a46ca877f1cde105480c80c704a62fe4068806709ba36e460186a30a02158c41a828f0619094e26e8bf901a20fbc53284bf1ece019c46d8e651b021ed46f58cab157639cc54487c106be29a46ca8e050efe39bc5008c0307ce3fdc6dc8bfd1ef63f9470c8797178a0d5423a87e5070e3c5c78f80f51f0e3e6c1ab88091d22370c6cf8dcf06e62f947ff90110f520f941a8861d0c6e28647f4833b0f42074203fcaa900ce236c5fe815109662ed433e8de7080a216c26e80d104a6226c244814100fe387c6298d4489132184178871105c621fc6b087431212123424442039806034428086a30ac61314588899f0f9e080c0fd89be898b137406880af1a522bcc1018a16870f17cc02183871212359c1ae8c6d19390c9e4848a1718a63b5a189cad517f10c3603380d109ba))))) (q (q (q (ReplayFast.packedGroup 6 0x39c45788cd11b921f9404188171fca0d5c00d8a0111fa1dec26e88e7080a21548229019063a15c433d80a91c32237c42082f1120a36b426a829d1aa6299c69d80a3180a2c0c13c80b51e3e0a0c79a811f004a061c26e84050972034416c8adf0656052407c838d16a217b44988e6a804b35fc71889a119ca015c7fa88090f6240447ff8be506e612b40e88dc31b4e306c0ac815b005e009424884b1084610442aa8d870bda24c20b5c01b208a406460d87bd1aae015c5a3402f89ba1b4436584a1094a322c01785ed02d500be61481871b0e0f243a88321005d05ae4988d9c804b056c0ac8405004a036461485cd0876342412683890d3e284c2f68d4c804b13742028555094e30a4012843b0bda17c449840578a0232f402b412f8cfa10145fc84b3025e035452d831b02bb193c5fc840501a2022c614826903762fe404e82d902f610bc503818a825f2fe400d80831c0a280408184b305b2027406a8c01102e101482280d114d2022c71d89df1852355c02b8ff5097e3dec60086b91e563a447328bfd0d8e2c4c54487c31e2e0f843ec8d8106a62aec7388af119a237243f288171fca215480c812f1c3236540908dc3156a07447c384ad1f362e4a02bc1870cfa308c02b8aee825f02a40604103880a040c2578edd09962ff4097885504c21cec0e08d6882072ff409788210106300400d832302ba2b54410810282bb350c57a813f81ae3afa097cad517f1046602f8d4a82072d4c54c8b2d166e2cc45cd816b0ef6239c42a8ac1110a02ac454833f04fe33bc0d38a591149030675a884111a102c62f98cd71985020e5fe80831b62006c2028c030a021a8c76684dd10aa0c746be82f10876308c2528249194e040c6c940ab880a100c3278c2281072fe400d8c030d46140426f84130942033c1f8864e80af09240dc40559e56300464f812e8037300400d84bb10c2015418e805680ff020c60040579802006c5298b53155a323c055805511ce2aa4060842500ae2e045b580b10eda0ea202bcc0100360304212805700aa1aa41f98a5316a62ab46478aa90156239c03f8861123e2cf408c8b71027e0bfc49e894314161db450d8c370fe21fbc1388b0711861e642348754827f0e0c4ac895f0e2622d4388411990c22dec1d484eb1435030602b805500362a743548c0116a6323c05588e700fe02cc02080b312b2257c6aa84dd1b661c4c1458ce5076502c648f8b3d186d02ae600801b191e294c5a98aad00aa015c60083ef168224243548edb1375020e3d28e0680ab006c600815700ae1aa4600801b00ae2aa45a98bf907de294c556891f191e2cf461d8909018226ea020c3ab070613a4344401b803620e42ea401b80ae300c358801b002e00740cf401b80ae006c1028a9d10c2239c10b807f02ca300460186b1033209646298041040a006c03f8165180220fc76d404196462ae476d401b980208145fc83ef0966006c53b8a048037015c00d8cf50082300c4308bf9177a12cc16081bd0376015462985d30b8215b413e803b06fe009c1f8405597f2006c4308bbd00ae010416081bb037a12cc60186b10332015428e89bf0b0e22641bf405598022fe400d8861177a015c02082c10376300c5918083027d010660186b103320ad47548c530a3a2c8a00dcbf907de300c02b807f0382006c055846719261d5c17f84db099e212c04c8467003e007400b84b318061ac40cc867d0a0212e435386e512ce078429e401b80ae300c0cc86b103823004102807f0036015c60181990d622fe40e0830d10822184178804118a607dc02a8c471812147416f8ea911660b8c1418dcb13fa246c2e281b90232267c13b88d704d101565fc8c0312123a245fc89fd05ba22ca020c2eb05ca0bc40e08bf90966300c358819910c20ad441a851700aa17c42f68473008214041df405597f2242417189fc80370964629801b181214740ae81c118060664358825918a6300400d8c090a3a3aa441a84d70be217f43088bf909660fbc706805505aa067402080b105fe29d4152415d8b8a0d2417f8a750549006e60181990d6209642fe861118a62fe4600890902ba006c198832706b905765fc89090966300c41a827d13fa135c0f4803b005a015417082d50e1605f462f804102ba09a2193ce41136232ea0aec505133d01062e2815d13220104712430d893e0ad441a830d03d214ac29c430d8a661502160c35b13f90af628289be854b2c7438b40b198061ac422b80b119f5096615a8e4a840b300c02b820511ce218438783ef016613743ab884f0d622ea417481990382135c10980590c2217f42b4855b033e060c0dc82b7033a1a1c2f8849f0aa508165fc805718061ac41f78c431375078641a821b1872264433882bc8287300c17480b31586137425c820303c2017c0a1420381661ac46f183371c11078660186b10332259c75483911cee184450b417597962e045c38861075e3acc68d40579802015c5548b53178e2ff402b81e1180233bc4308aa9120a304403f817517962e1c5c081611d41054e2808cbd0aca330c02c815283c32ff402b815107e62fe460088611876078448187dd05c624242598dcb1b4107865fe805702a230045fc83f310c219f42318c3b096603445028157121227f46d081dd85c60bc465c41219b020d4c1228d53180a04841604175955230c4408883f0779) (q (ReplayFast.packedGroup 6 0x20e43088e708960bc400581bf0c0a1a8c316819e80db2a1c36a40479d2e08c2020cbf90082239c005804717f21d74020404797fa16f411c8d2a8083020c023804117fa002c60084470171011e5fc800b008e20646988bfc808f002c5fc8a5109ba01b46be82f1008e215446f88e70742020c2f483f3037e2c6c59080e500161b52072c4c90172043c0728725126e069c076897881cb30045a98bf90786241469a80fc8173142474d40839802002c5fc80b914ea1b5427b83ab135626b407284c7084a020a072cbf9001620640f88bfc81732fe400588e709ba0394430844b05e2011c07c8bf900161b5427b84c718022d4c1d7886117f2237c5da857111ce112c528802f0686059458d8b210ece0ef40d5817501721364131889109f22c0438d40f980822ff2072c00b0206002c0f8800b0bca19f42848bf91afa24141e1885511be239c1d08c0114a206fc5678b1b03560394087865b01fa002c65840e597f22944600800b11ce0e8458d81ab0bca19f42848f17140235fc3da8e191c4232ac70282451aa63a446028f1f157608945788f2b19a21ae479a811f014639946be82f1208a137425f8f7b15121f041af87d91b921f941f981bf1fca054c1ab8ff501ca23e466540e59ece283c1b98be51ffe203c65886950d3e04142fc80f92022347c8068ffb01ca3fa2082c5e50a121b5466589130bb5040e0f88bfc80831aa45fc8c0109ba02cc63c82ff00161b5427b84c716a60f1c0208a6714e626b4041cbf910c215c4473844b005e0d0c0b28b210c8a0ef450d81d5088101b65fe86a9016631e41f9860305d206fc33e85e519ba333c036805900be0ecc43c80bb0105011e1f98cbd008d03f66008b5317f2294447386b30d4634643bb81b3172e072c3fb84430e5a1f143a88ea1079e088414840e586761e8407281d081f32fe43128c15043a06cc396875081cb36546e1868b1aa1028e7bd87b700ae3e1a03acf7b097e1f9202bcec11a1d009e00f801d002e2fe40688d04804b36a43ff8da680471b2c33b814c803719fc16c818713ee34bc680400b80160094600801b10722394081401b804a300c00d83f3046e3112005c05707e6300401286a9004e2d4c0058db114ea36d407c83d7078d002e7958c0100161ae47488f171c0a2c4c5448d9505362aec3e083e10fb2015c012802716a601d41eb801b0d520fcc6da8383135e02cc26e85ef078e3fd40728d7f05d2205c7f288e70cfa12fc500904520323dec5288a310206070470c80a31b5a3c7c6a98f35044a047c5788cd11b92343c3f28f871f360d5c07e8db309ba02cc17486a908221bb420f841d19ca1b9401186fc81fb283c1b98be51ffe203c3d89011095618946728b9680f302cc26e8bbe804f015c473801b0cfa0fcc60080250d52300c03c8501150e31144f482391a4e106c10b883f0786009c53a8a51091e125c2528eb101fa009400d8c030a0201e46d8814281fb0fc446a8e43126a293443c89a904fe28ec1458e9e80af300407e8bf9004a006c02b40fd80360fcc0128c6318050306060883f11a103e635482e91c12046410140e589ba02cc17486a91c022b7c07e80f90306086448d883b03823b5a051ce051c320ba45008e91017e0d1c6f4874e80eb1aa420280b309ba17bc70482e90c020664711857715961bbc42a8e9d00ea393c0e08d6880f31aa460185010332259c76684050c020ba405984dd1b66388c3778e9d00ea295c373827d01ca0e7c43c81b90da21d3415b867080af2d4c20286a915c208dc412846f030e0b646148c091ba100be42e883f0ae1002e02b812f004a00bc6008b5300f2028c19184af11ce17cc082828106da00e41d189b118c2250c6d58cc914361c4400587d10755041603c812f004a00bc6008b530146015c00d867d11ce180408283d70292009460080a911ce1dec605817902050526576809f14ea0eac4b183b8820b0c8c2028501188a090424d4057825e00940178c0116a601e405183230cfa239c20285f3004e35ec4f489b118c2250c6648217020a015a051c3230cfa10142f986010d520ba405984dd1b662084719820307ae020c4dd837507661bbc672800102ca286c6d5408381660ba435486dd1c1e060c1208c290aad01e6012812f1b66213c1918c01005e0ba442a8b530be618046be8571063a225c4498083014601e474d412f95aa2fe2082cc0114ea04bc4208739020a0bda097c0a91d6904164b183aa80af0c8c2f9804308c6015a081cd27082d028e5a985f30a3a143c38e89430c8a0a0c13480390ea1020e427867d0a022d5470b84d680af130c082402f8036300c280802507e62b82012cbfd004a239442a8d2a804b30040418103102e006c8228e05140212fc5fe812f1b62365401281871ef61ae47958e911cca1b1c5898a890f863c5c1f087d905362aec7388af119a237243f28fe51ece36947c38f9b06ae137433e840510aa406418e8e191b5a354c6028f1f1e6a047c507837317ca150c0b58fe906761e840e88dc31afe12cc16c846314b6065c44d83251be21772012c1031e2e3cac7488e0516262ff40978db11b2a0a6c55d8e7115e2334460086b9097e28047bd80251f363e1c55a811f1e6a3c7c6028d531c3236b2012c4bf1ef6300408186b91e563a447328bfd0d8e38145898a890f863c5c1f087d9025e36c46ca829b1576) (ReplayFast.packedGroup 6 0x33ac465891b08f201141998973104e26bc1d386b708ba0cb40d3405d804e03445e883fb0966395458881d70126017452441a79282069a138cc01001629b43878711107e210467582f109ae019c02c827d1c9e0a2c6298703079611741d340998b8a026474783e8823b1ff408e425f84be287c3d4824904e20be208ec11d054e337411c82a4854f2ff442a82a591ca34aa148c24905f104766ad83f318060a4462288e502390a464728bfd10aa34aa0aeca0102b909de7f48276850b026424283e88093098402442779fca097c50f87a904920d44138c3e5101a09841f38ff484cb3cac60086b90fb1098e7cc833a84c32f94405425f97ca400212dcf891f3909667c387f484a32a243e0424da08a1eaa124d0450f59076e04f86f0832b076c5fc40158a2624aa009c0150025006e357801a80f306545fd400f801e01e2121c6d1048508864828b90842f179476b417182e22ffa0bdc17b17fd00be0178bfe842b276461a4205979e2ff2101c8e317fd05de11d817683ef179c34541c38476070a0f8c3530efd04d625983ef026906ee2598ceb03762ef41bf41e980162ebc5d28c0114fa2184428870f0db623a43ad83cf08f50546481815083c3051c02c814081c33abc48d81e319d62fb202dc499018e19f43008e8901c2016a0eece9117fa399470c8dc2828b179440988c680d703440a2809914ae01ac5624105818e215447b8daf1c8e387c02c81048197300453e8c9517fa21545e080ca816f21845de800b180229f460181990d4a031c280867d1ae21a9c1a4831b0db60bfc14187eb1622027405b41db80ca162a0d2c0c707f6002c0d581c11806140433e8191163a06920d5c4b3140906466008a7d136e2d94661828b1682302449d8781103504c660186a5018e180474485010cfa12cc06880270932038409880c7001621544818793032104c672382e9180606640d58131145a0a146298059157a135c0eac31b1621072e60186011d1212e4280867d0966034424c805b01c3391c17481c109ae06ac02c8a2c80b712643008e890a0219f40d58a2d050a21dc6c48bd11dae016c07082d511a506ae0c18c570b2639fc134419198063a24280867d177a2f445168d790b8a063c0dc8b41115a18541c9858682fb3fa48088a190891033e2f284b3004e0e446fb8c5f1025018e600867d07f617cc741832300c629b46b589b1132d031e06380cf102e30020aec34b0ee5052e1418601081a09a2067c0cf001615fc600413185f623c402c8131032228b2067cc03019e066400580c70d4a300417484990356052c0ae8821109205f465f8aa3039608e442f82a71b2219146ea861510ee23c44628586839700bc473800b0ae21c444208b1d072a2fc40e5417d8016031c0678c0303320ba460081ab02961264410884902f903b600580ed02e9072e600800b14da0fec1e587170c8a0bfc4ab826504bd06ae06380cf09320ba460181990d4a009c59c81ab0a3a2a845fb41ab98062c9453c81c105f6386c02f884882fb300459c8ddd02fa3b2c2838169180229b40a1896312ba28fc4f28bf10c8a0bda067cbfd019e05760058ae910aa30041fd84b30ae200bc42085e119a60c9452d40cf97fa002c42a825b0cfa0fec2598c03150e12840678a5b063605720becb391d9605f45924195837606545dc40e59e2e0392063c9d1018d069e6e08c00832f38bc60040c78daa002c0cb80c71802251c5368b53078d065e0cb83fb096623d20cbc37b06fa2ff40058c0310aa096c22a418b97fa2f042268964818f13dc063417d90822fc44c7827882f7241c286417996a61c5a0baccb3005e2fc20a4cdb117fa14242f286d502923a141bd837d18d505ae02c82148013241400441539802002c60183d71c5d054639b87ed0fd101865fe8e650d8e01820a5cb3914a232cc4f089e50c8a375421b82928287050c60041498016300c1eb8dee828726e438282ff10cd04be0b284f482330fec63d410f98361ef45ca40ed91ce21040b283950b35032e48182d68083067425e84ca80370bac4da400b80361c0400d886101960104005810f07e612cc076891d1779043e53b8c008197032c3fe801a8197010400581bf1da2032c02086a91c01032e00d87fd0195040e78b8c011e561ae420c40cb8206348c005810f037e144c302804117ea0b641288249019620d46a78e4e821f002c36a410591d62d82081c10517fa006c430810312061d8c005891d0081041600d8bfd02a2300a081c01b0ffa0fcc081801b10c20104005867d08c606fc76884dd01a212cc6b081dd1b09040e5fe801b02a2300a07ecc01075a1b8a07cc6bd1aed006e00580f9003623942de82391a5503e65fe88550036239469540e59e3e097200dc01b01ca2a1a076c1bf1b963612072c00b0082175c067801b07e23972060c4e70de9006e060800b0082006c072800b0da903961f98ccf17fa1424499891d11a1033642a890305c5030600580c117fa3af436a40c18036300442a80c081730fcc26440839cca1e6a00dc00b0082300c00d8c01037e3b442f2850901a2137469f86d5080a052c2598a650cfa37dc6d08813028e0164066401b8016010452380d109ba34fc0df85e500362ce44978d5f1ce9006e52385e50a12076c00d86911abd01b66f986b48083002c0208c030c0a13fc50b8bf9010601040058c0300d9))) (q (q (ReplayFast.packedGroup 6 0xae41b041298d1a223a090c5670ae6154a07ec79f1ca21894255822701f9032e7288d7f048a33e40658bf8823b0a743b241198d5208dc33f83f30cd1044e6ef8e870699042664084270d75041e15786fa804b009473c4105856209ba065cd1d02da032a07eccf91162336a077c6290f2903b61f38c2681bf0ff423f40cf8f7a1cd2066c3251865032e7288cdb1cf20242063c26907ea33ca05bcc03057a09a200ac01517fd02c626e8d3e814f3f947b78f831b46016c66f8263101a1e84126879f06a2336c1248cf90f52089c3c24099952e19545b340939fca1f9c6d18357009101f680c87a880d70fac03e40658cfa3362031c6b91569018635c8dc880bb0c9452d405b9fca09da02acfe504bd005600a800b0afe3002024cfe518063fdc1f38048805b17cc1b7402785e21bca00ac0150a12009c24c800b005a005461482810a3a30042c78a6d015238ac5f88959147d009e5fe8015001600b4280851d178230042c78947015238ac0e68811074e2554666845c802b00b40058c01128e29b45a98707002a009c083805513c621845d98aa909ca08045bd81ef10a21a1202ac02d0016009c4a98c01128e29b45a98707032e019c032802d16a6002c6988119155a128475b888b12b238ac63884f51992052c53d4027802a054c016800b032e019c6008b53128e047402a8c3b1552055c18484b301a20d8c0cd8027020a236c5fe4055805a002c600894714da2d4c383819700ce031c02a867d09660fec25c80d10232128424b86d11362222c23b8d8908520c6c6b885a702be03bc2a64055818e19f400a8153005a002c600894714da2d4c383811d07f6009c0688055037e17947688ca91362362413e884306422f7406f80a680ab00b46008b532032002c4a38a6d0e0e01740688f67023a3814589801502a636041a98abb14d236540f8822504a201841af826508ea031c7fa8cf714023f9474881dd180a386402a81211ede078431282a30fce36641ab8809049a0be412487a92022337c6d187a300c6074200ac02d001630044a38a6d16a61c1c02d810700d6278c4308bb318762aa40ab84e516f607bc0328b8717020054647885103fe303a035c05b00ca1804352867d005a002c0cb806702321d34250824111160fc41344065805a002c6008b530195016e016800b1802251c5368b530e0e065c03380c700b630ec068856d1d120e440a082e900b9016e02d800b005a065c035405b80ca3004259811901a212e436880ed00b501ae08e80c7019e1b5427b4065805a002c600894714da2d4c383819700ce017406883fb0966031c33e802d06ce137c24b80ed136201ac09d8d89021204f202ecbfd10aa00b400582f1031500b6601850100ba300c08e809310c200b430281bf0bca019401d821d019a2d7c5fe88b313b90196601802d0c0a02c40cc8134802b19f41fd86d5002a28e2016c00b1802024c76c800b0126278c02e8c0109ca29c4259886118060474063867d07f6019410e80cd17fa06643008851005a128c069887100020c6c5278a4305fe35c42158bd30b2a156c04f894b0c8a05ec2cc820d00ce050c0fa80fd03d20f3c3428a210e4d00b65fe86a50332087401d84b90cfa00b40e081bd03762ef418d81951ae100b66e582dd177a22cc5b08841042600b40338c5302c60f7404f8ded14f101961fd84b90cfa12cc60180b10d4a180408980990b8a019467086168133024c02e800b13c630040588113013220fc4308c03018e214435283fb0cfa139425986a71ae21584629832505fe318415589ab135a293c6c18191079a1e3c1428a108133017460186a503320fec2598861023a166404c80b6819b03343ee8dca80cb17140328e4482270174049800b13c6218408e81a511a102c61fd80c70cfa024c430800b00ba300c5fe8bb712061e4c39f81ab115a06e45b2409398020174049814901d9024e60180b100ba024c600821d001629c4094812d1b12135c4d887dd087e2ff43f18142812702c402e84b3043a00640638c031d1219f41c8805917a2058c066809317fa073c17484d6816302c4601811d018e033a058c0d118063004063867d0162314c02e84b31d12002c5388a2d1af20a2c0dc8b41042e26dc41f884112763adc5f887890f0223245278131059e2ff44a0885512060c2c630873f135a2eac46f8548816312cc60180c701a2042408880b080bb300c280805c8223007467141099af2311c0e981d713be04242e280931cfe2c42058cb650042393a02ec00b016212cc4308c03023a031c744805d0c0a06fc2f28e1f0306034410e805911d62d6a02ec00b180202c425981a701a2051c4758059043a00ec063867d10c2300c02e8c4f1db2044c0888093039e2d8202ec0b10966069c068814711d6016410e886104e202c406388611806090c0e5805c84e30c745ad41cf9622074c0e78e56834f002c0588c011db2300c00580c70162060c3088861039601720c1cc0101a2300c74484b3142e3b6451640b1980602c411c885517fa0fcc62240b19802031c08e80b11806002c0ba80cf946617940df8e890cfa1b540678a3882eb15c442081748163300406380ed00ba046436881ca80bb2ff408e8027018e300c74480d10966391c600800b0cfa09c416e8bd104fa35e405885c5051606e40c18b411ae222b473f832500ba314c30a883f1082) (ReplayFast.packedGroup 6 0x2ccc5738d1b198a0a720aacdbd060102565fc8c01151a01c6004867f17f60fec0388de50c0208b40a14071812a3dec7b38d7f0f6a39440a98f1700122fec74883e105da30045ff802518062d4c03883df1c0a0d4c4f98af1155e11d425f87e50d961b4450090190cfe36547fa8fe517fa39940028e191e3e03d4065899b0c7a0d5c2478f6f182e3e0c6d18cdf00aa20347f4824d04c60be43d082490f52404480390090c1a31542d58d511162001a0a1c00f185102565fd8c0117fe00946018b5300e22fe405483fb030e19fc24b84a5091e014c140884102ca181c0c2821700ce0c8418d88350852193c5fe83a1183204c404a826c80e33f940388f7b097e3d9c6bf87b51ca2054c78b800917f63a441f083fb122e39940678af1155e11d43f28025180630045a981430a3a2cb459f8e05000a03d44cd83571e3e2ff450090191b2a3864065863d1ede3e0c6d1805b04c61e840e840118a22143c3278c29015e00420a1c00910de0fec0388f7b097e3d9c6bf87b51ca2054c78b8bfb1d220f8448b8e65019e2bc455784750fca2ff4500802520322ffc6ca8c031fca356c70c8e05017e032c78f80f50c7a266c7b783571f06368c02d82630f420742038cc01004a300c5a98bff17f201c40548d211082014a083cc0316a62fe439488ed167e30ac1928d711a6e13ca038c00910de0fec21d8c01004a2ffc33f8c0317f2113c22280710152014c245828108660c6c327407190e2193c14080a900a5009600485090daa2fec5fc8ccb07f6244c21d8187037e17940fb8e970a6a176c07981a5064a29446158c89194613440a1400980e230046018b5317f62aa40048bff0532055c6048024820b1a340c382e918062aa45d9830706c6066c11b8105020e312410e816a820f061c10c810680573a4c0eb402581661374116818705d208dc30086a9020a003c6f4802b1b0d00266018071155230045a98bf917fa2ed40048a5f17fe294c596886d123e02a45718b3d1daa2dfc6088d1a801301c46008c0316a62ffc5fe8aa9165a2cf448f886d14a62ed45fc8c1102d23f947b38f171afe1ed4728815317f6399406787cb00e230046018b5317fe0a647028025155e11d45008bfd155238640aa800900ea3c7c6ca8e91019618f468980a306ae3fd425f8f6f1ef63e0c6d18cdf101a2fe44368c11165a2cf480c81d10f42098c7f48a1f1ff61ea41f28a51075e27b451f82f914ce188c581900c82d336ac4a1872f14a227ac6db822f1a3500260388c0118062d4c5fd8bf910da30440c38aa9165a2cf405481571812247c529894706c600245eb822f0c560f3c6078aa714d62e7c5d089a709da18cc36c832d02da30cc0d18255066a00a40b481b680e32fec023807082bb07cc5f0404782e6003c023407197f607fc0df8c03180230ec0c381f509ba2ffc5fc867f0a123354202854d01ba057416e813d144e1934038415d97f22fec0ae8c0118060e045fe81f503fe2ffc26e81bf0a121a4466a840516a6148c3b38201980630ec0c3867f0a9a275c43687650c16107405a81870cfe153406e8c0310da2ed422d845905fe193469b813d04fe243c58588910e6107fe5ff8c0116f2300a0facbf91db230020aece9717f605740b9800f046105767f28f6718021ae47958f171afe1ed4728815317f6399406787cb0fb211d40fa8e05004a040c0ff8f7b04b212fc4cd835717fe2ff44368c03176a06fc50081871b2a3fd45fc850919aa33f45a985351d2230441928321000a03947b78f831b46337c4068aa90c1e134c70c8629019607443d082631fd2287c6de82b90b0a18fc52883af07ca057417c89ab074e0d1458184d911e61d9a0ffcc011db22fe20facc0117fe2de460141559afe091472883531cb239bc0aa415d8f9227ec58d8c18819f36546bf87b51ca20bb45fc89f31ce6033c0ae825307a507c633f83f31b8907be394898283ab075464041e98bda234a0f0cbfd05b6092c44e88a283a72ffc55f882310da240c4268c0681fb37644a782dd03a501c6726807080073fd46018fe51ede3e0c6d18cdf00aa20347f4824d04c60be43d082490f5240446ab800301f907760c3868d0a9a0c84411853103d6289c04d847d059638420ebc3ef0d1a39b46f3827c83a7027c4f741cf85b617c42588c7683971a3404d846707de10b20ddca5f14c6305a0dcc3f30136119c21640cf8f6a394417689f31ce6033c0ae41ab860212fc131415599f205520d3c8ed10720e82077c5f3030e00fc40e883d03823062012ce511b2a0a6c72c8e651cde2ff46bf87b505da27cc5fc8ddf069a00943ca40059ca2365414d8e591cde35fc0778cb501fe001439a87bd0f29069606b80d90c9e363a04ac095162106561e089e682273944089401186f200446c741139732044a077c29b1cb235fc5fc8e6f196a03fc12980ee832308e4297402b86420c6c41a827d0dde00ac3a8418b880209a209cc5fb15a604e20c2c61701360c6c1f4864f0bed060e0988b5a82f72d640b1c1850dae153a0afc3f31b89041e2d7810682ab36546bf8bf9178a009419e40df864612bc74d80df0a15054e176825080e301c431d413185ba23b40f540fd982603f202bcf171e3e015c78b8f1f1e6a04c20a5c4af01bd0526192809f13fe10b20a1c4a9094d04f60c38afc826b234c2a981550b8904c608f8c12825b)) (q (ReplayFast.packedGroup 6 0x3cac0898e8b1e4218f40e887d9020633446b780a31ede1e8c3d08d590fce0d5c131826119be05f2060cbf917fe0144600804f07e6000c3518d2317f612fc7b3806d1ef640641f38f171fca35fc3da8e5102a61c645118e651d22069c70c80cf07c22bc470280bf010a2abc78f80f50c7a11d43f3899b1ede0d5c7c18da304c21374719883501821a340c38c3b0242055c02d8611177103067fb8cdf202227d450c8fe904c61e840e8409197f2297c39488ed107220b4048864a814f10dc59340958e3e23fc32c886d14be025416f8c1902122d0421b8216812b19640c3891f1daa2c945c28b7f168227dc60782d30212163414682d109f5024614c8b3f086d02163468bfb140236547288d7f019602447328c43021d016e280868d030e323c61d812102ae27dc1338c890abe39245dc821d03ad01465fc8ed91801013e0018bfb09fe19fc0bf86d5080a0e9411e8144804b332c36a8913153d00462c6868d191239240ce8e8d018a075c02784fc8013181436986ab0181001e0548eb0800b27b46a4400397f630040038bff0cfe300c26e840516a600445fc800518022fec0038bff180627a400480a91d6a000a008cbfd00a208fc6f282e9023208dc05986a917c61e0c158850f053e1d4c60486ef033610e40c385d3002217fc1e08a8b1cc2152a008c0591ab9000e5fd8c01000a001c5ff8c03001202a40018c01000a2fe44f480528007300c202805b00062fec6008005000e2ffc26e8b53120600240c38bf90022147460485d3165a2cf40b086410ca200944f4867f1c66294424780fd123220d43a88df102621cb448787130366307452089430a7d016e5fd8c01000a001c5ff8c0300122fe405489e900a610140038ae117f630040028bff09ba300c5a9890300122fe400880030d961b44012818713d219fc02d8025120627a45a98c09042e2aac27a8c1d0f1a3a04487876b11e6095c5a0830314a2123c51a89b30e5a2d4202dc55300e208e460e886b0826250c55583290d662cb40b0872f0382233459e8b090b4a322461b8931033a016a038c1870cfe154c68080dd121e213409e8a270c8638ca02dc09f095210ba001cc01180600145fd800717fe00245fc89e9000602a475a402596a62a041104003800e35fc3da8e5102a63c5c5fd8c01000a2ffc0048e9107c20bb45fc80111c0a0d4c4f98af1155e39645008f67097e11d470c82451d1603d43f38c0317fe02a425f8f670cfe10141fc8e651d2240647fa86b91e2e3f94728800313d2014a001cf7b13360d5c79580e500062b340e581bb019a029a008c90311da20e42cd400992062fe436a85090fe63a0416e88ed037e179475d872d0012165a003c005180630045fd8bf9080a2ffc2128025000e2fe40028bfb1802300c5ff8405176a240c4368b53155209d461d81571046061c644804d03d620ec4408597043e1cb4004801103ae016c08b86d10ca6077202dc187080a137433f81d7039e0ecc25489311c662f54624872e804b2ff411b89d10d522f8c58a846f03362d4c596871d167a2dcc5d18203079e3182008c3810dd6256a004c1870cfe142466a8b1b0a6a0c9406e896f0376289a003c405180630045fd8947176600245fd8c0117fe00140038bf880132ff411b86a908de2d4c4a4400790da0544481879318062ecc33f8aa904ea0d8c61d81571046061c082804d11023a0439f83851c223122002cbfb18022ffc012800518062d4c0038d21108202a432086510a1e14443778071030e19fc5fc84dd1c7a00240078bfd004a300c6008b5317f62ffc002851d165a2cfc0038bf900e202a469088410012061c28785110dde19fc32884dd1c7a174c32086cb18fa1b445998b3d1682297c6ed86e109aa307413c8a6714e6304461a876f181e02d4014829514ae11642f78d4d083a24fc0748084801f0ba4059800f1bd20dd2004c511048e03ac5fe82830285001e0048bfb004a300c6008b5317fe001428e8b2d0cfe10141fc8bfd09ba2ccc59e8b410a1e14443778bf900e2297c0c381cf00220a040de805f1bb61b845058a3f183a1dbc61a8a6714e6304401480b508a6303c52b81370e220a540ad82ef187204c2002c0711afe1ed472881531e2e00245fd8e9107c22804600802518062d4c80c8bff1b2a3fd435c8fe517f202542028ae117fa39940678af1155e016c05483df1c0a386400280cb1e3e18f46898d6f014601d41ab81690d961b442028ae11cca13747bd8e91030e19fc6ca8e51020e35640038da91b4e306c3de815b02b205ac6a88ca1033a24c46b883bb1d460b1a083ce190d961b442028ae11cca2ff47bd8e91140236547f28e5119be01544068fe9049a0be412487a92022401c804860d0b5a16ac5858d511b7a001c7b88f8303563caa02dc009080a2b845fe8071180200945ff867f08761acc02d8bf914be300c5a9872911da20e459f810703de151c594897d025d016e7028095097e00240e7840508761a7c6848d7f0f6a39440a98f1717f63a441f08ae11cca033c5788aaf17fa3dec5008025203230046ca8ff518061ae47f280051e3e344c6b787e51c32032c31e80a306ae3cac0e88f711ab23e0c66f805b101a098c126835104921ea48089007201218342d68b0b1aa205520b5c5ed0a9a154c06e85a304f905a652f8e7b1cfa094c36188b1117a33a41d38b41167a) (ReplayFast.packedGroup 6 0x9e2023cc0316a619fc3328c2f0a122c8a015c02b17fa300c0078c0116a60fcc66e8783178d00ae5fc81a717fd006e304801a804b137418c831f0dde0c5c35f400f97f22fec6008003001e32dc2f981870d1a0c8c094854b1806055c5ff8b790be6061c40e83230d1a1a3c5768697109e1184232873b0b46074c0f040118646052a007c00317f630045ff800f002204a4601401197f2004452f88210be60e04647815712b625b414185470bbe0e746c340118be6061c5fc868d095e195c094851d180620b46478157103a25b40eb8aed0432027c09883b8801f000c094850917f606fc00185f3030e003c40e8c011042037c601838106d62ffc5fc8b53002213740128bf917f630040018bff1042037c0df85f3030e003c40e8c0316a6004426e876f008e19fc5fe89c50a9a0e7420282011d761c941dc40258c8a2b1c0128bfd03260c1401585c90d9a01244108bfd03260c1405984dd070208e41ed890b106e0594033813707621bbc34d83191922053a024cbfd0166061c354870f152217bc10281311102057413e402b86d62cec18c8399105d00962f9818710da19fc2c18af5063e2a4409e401198062aa41c08bb3039a0d8c184867f0022066c4e285cf0c8a16b45d8860f0b5e193c563828704fe0aa409583108023061c14182bb0d1a2ff42e788be801f30046018b7917fd000e6008bf90006003c008867f17fe01245fe890313d200941f98dc50472165c41f8eb0804b2fe40078c0117f6000c0088bff00922ff44f481871206140478b8d7f0f6a39440a982ed1ece3a441f081a71c0a0d4c4f98af1155e11d40129019009e3dec68a81f90da208e405f890f109a3c7c07a805500a22d046f8856d05a601340154055897e266c7b380931f063dbc12e405196a62cb456d8add055a13d2027c01117f23004001800f17fe01245fe89e9120614040fc82390b2e20fc029404987e6318a008c00f180229dc0018bfb00da000c0278bfb18862fe4600800f17fe00440248187120621b4411828f1656015470681d7084232045a0805080ab09ec144822a809f000c2808bfb1802003c5fc800317fe2ff44368903051e208c0088049030e1a3402a8b4113ee2204026859103ae12c402740559802003c5fc8bff002201464f480051db62a54765404993d220e40b88ad880232ffc5fd800f17f2000c0c3868d09fe18140df85e503ee2714519862f00923224027801b1d1a133c008404f830e0b4c3468bfd120621b44118a2703d6026c1358069059a01dc02783ef08fa136c3ab404f95622ff2024c1bf0c0a09d441c8bfd0e8a28340cc819103be09ca007cbfb0006003c50085010cfe013c5ff8d951e2e30047f28d7f0f6a39440a98bf900da1a8c1f9866718c63a4473283e11c32033c5788aaf010a381405f80cb1e3e18f46898d6f00aa012402a8c01151a2fe2024c07501460d5c35182c90cfe14041f9866700e2008c02884dd1e2e02fc78f863d047a08e421d806d203212842528049012a2d044fb82670b2217140d0805b00b202440a0409596a602a471b8c7103822104322829d0eca30d467480b505160e2c2f78e6880933dec0248d5903a10246178884c80bf10c43228e3480ab3004007867f009e000c28083f30d46199c04280bf1d222fec6318e65019e2bc478b8f1f1a263864500806d1b2a3814065863d00c635fc3da8e5102a60f845578d6f20323f947b384bf1ede1f9c6cc835700aa003c33f80030a022fe45ff8c0107e61a8c5fd86671d1210ec33f823d07e62944250848f15660fc473689e113ca2c4432788350c8a017c0da84d680ab3dec7c18da300aa3fa413187a103a102160018bf917f61d74036407189ba329c40a83370ddd016e0c3883504fa289c02c810d121d0146308834e801f01446008bff00b6137400183ef197a1a34027809117f601b443685011a4620d4053865900e230045fc8bff00b62fec027800300da029c34685010ff629cc4eb8b41012a3f945fd8c010006013c5ff868d0a0201445fc805b09ba0fbc65e8d23106a01b4060901907ce3fdc78b8e91140239446bf80911c0a0d4c72c8e19048a3a2c0428f210c7a3dec3da82ed13e62bc468980a310da029c32c81d11ab2337c80887a9097e054c3e58aaf1ade1f941ab880907ca0be43118a191fd20b243518f711f0612940078e651e56275c0624095819a2adc5b78645012901c6084807119862a44178805907fd029e5fd800317fe1a34280805117f2016c26e83ef197a348c41a806d0d4621b40c38a23047a03a40278bff17f2300402d87fb13ae297c5a080a71fca2fec6008003009e2ffc346850100a22fe402d84dd07de32f4691883500da03041f384bf1ef63c5c6bf87b51ca2054c17680911c0a0d4c4f987cb1d222bc45578a011cb238641228e8b010a3c846898d6f0fca18f405183571fee202480c81d11ab2337c80889f514323fa47b88f831e561c6473289d710da0312074c30f0792330c20e831b00b21d54588855b0305029e0668ab705be191405340cd96822cb40e3898b137903166ca86b902ce1d940b48ce903560a2c08740c1830e323c61d812102ae27dc2af8bb880b7014425f8f6717fe2fec001806d1ef62804027901907ce300435c8f171fca35fc3da8e5102a60bb45fc80c10da23a440d3805b07c238641798e051fee09140428e5913e6)))) (q (q (ReplayFast.packedGroup 6 0x2944001823901ce167c3d380090036211c422881f15f628fc37f897f12f622246344025800a298200dcbf9001e2ffc0018239078a00940d68832800b30045fd8bf914a2000c007823917fe00bc00286df0eea33d459c8aa1007e2d3c5ab8c03107e0ef451f806d14ce304460783d91c3900265fc8a5100061ca44768b4909e500165ff8bfb180200ac001800f17f22ce45508005003600a45fc800318022ce400d800f00562fec11c84dd07de32f430281bf03ee00b40048cbd10e6181414186a3033e11c4390807904d2204c18d8514805b21cc29d84808053300c5da8ea7005200b200dca5113d624544938049147d001626e81bf07de2ff40368c59032202cc1748c030bd63a9c00286a903ee006c5a182a10bde38cc111818d04fa398c31685b70ea101264bd89fa808f09343d48290807303b4808402b97f22ffc001800f005630045fc800317fe32cc4f089e500722fe476c8a60805708dc5fe802b180100e63228b3914a2375421b8292805f2e0c5a28e2c804b2d244938620801f00945ff8c01001e2fe45fd8039005e014a01cc8e7108205941e1859a80632a94765402597fe003c0058bfa80233dec25f84e2801f000c018803907e612fc7bd8b39001e35fc3da8e5102a60bb478b8bf90daa2ffc748901907c200fc0088d9509ba30047958bfb0d72205c3508ddd123e2c9450087d91d9638646018ff71c0a0bcc6298b5719d61a8c5378cbd00da091472c89f3008e393c0898e8b0f7a012c66880e500c2015c6868e6500ea07440128f67125e27ec4bf84d48023003c0018b39006200e436a8bff0d961b446008bfb102e1a846ee8b251806314c67586a305920fcc53784dd197a20d472780590c5a0b9c09181331b3a1d5c008838b024a00cc0718750808f39ec73e86c3144a22f4315403f90822c9201cc51d15422a640fc8c028063000c59c800f0daa2ffc0188c010006205c601851d154207e2018cb251d9630045ff8bf91082014a007c00f0062101438c403198021ae478b8bfd1afe1ed472882ed0006003c6428aa117fe00c435082f313e6054c3e58bfb1402396470c8e05048a2e643ea8f2b022633446e48ddd16ae2ce450a8ceb1d96205c7fb891f093e40644368bf9052e0fec3408e651d223b4c072806300723dec69180750d462fd425f84dd1c66393c41a87bd0c5a2ee4178819b0ade31e46ba80b51b2a11b46e1825703a227ec497892d1ece36f40124039908221b414b8aa11672201c5eb83d10c8a2df460887910c5613341e78c0f0de20afc53587af029228743844031801e144c5fa400f880a2ffc5fd80031806300440b8bf90062245c00784c7000a3a9a018cbf900062ffc6008031129a0fb43598c0315322ff401488170a3e16e429085c30ba21a7c202867503ee2fec0df8b531672382c528875d165e25a42548e9303ce2104643875103361cb40d788b90772307446581b080632fe40018c0117fa2ffc6018817098e3a9c54c8bb5005200b626c89688057300c54c879d01422104029402998062bec67f40259ede3e0c12d8da306e21e84131812c8023035c107400f845a02cc26e83e301b21b9a001cbf917f6000c2f98233004a2ffc0078239046e08f457a8bfd162200e42ef8e80801f2fec001800f00562fe46008025006231f436880110daa00b40278c0316a62ffc5fe867f00523792018c02d001e339c5fe402d80562fe45fd8c010006003c012803117fe07c41f986d101de00b46018b530daa00a4008402d98062d4c4818233030e19fc3a6854f005a30644878841183a2aac4a18b0503b2066c1e088d910420c5a018cbf917f63004001800f005600945ff81f118062d4c1f9867f198e19ac331869f002200a66ed8c0a802312d411985f3002202140f28b110c3500960018bfb00a200ac007800304662fec6008bf917fe009425a8821080a137404280ab180600a436a86d1007e1474288864118520c5c20380af013e11642f7846b0062070460f403f8006003c0158d33063e19fc0c3854f00522fec0128405009a208404284dd0be62fe42528a4b1c7a03bc41a802d04fa306405281c11d8630fa018c5f30cfe1d4404680308053003c5fd80031802009401588210156300c5a98405009a021426e8bff046617cc0c3867f17f2015433181a5185e173402388110506101c057883f0382292c14e8645013e295c024894300521fe43ff8d17160900b60c3867f00de05ec699402597f6000c01582330be6061c33f84b51042016c63e86d1004a14041648b1f0a9e09a4377808f005a20d401f8059107a0b444c8813500d500965fc8bfb000600ac60081871042016c36a8c7d046617cc6018b5301222ff430082e904d21bbc04780ad076a0e3c3c1802505ea066c0ca85508123300c5a9894717fe208404282330be6061c15d80910a3a144461481d90dde023c59185d30c8a22bc2d4823481230aec60181870cfe34cc192831f046a19140778c1902c6375a042c5f300220c8c6c3405b97f6000c0078bf9180220841fd8d8f151a004202ac821096a08cc2f981870cfe3b142848583037e15743a68665063e32242fc860901e6103c1cd8c0d038a05dc2688207041204e413e402b97f200ac5ff88ed047234aa028c82115e9013e33f815e8057003c33f802b07e63712026cbfd0cfe1aa46f285bb0a1e01640c440499242) (q (ReplayFast.packedGroup 6 0x198432f800f013a19fc259806307d2016c3278be700ea009404e8089007230044fb8c8f1806161c30a803516a101d61c88035022901ae00a805712c20092031c057004a102418d8a5a80c300ec73a400f80ae01d45fe8bff17f600940078ad51072189c25b806b05b2018c60185010d46158c1c8809901a1003e02b807517fa2ffc4368bfb004a0b644eb800f1802018c601850100c219fc523892501a213a469f86a30ac601e41458a170b2631cc5d68c5313ee30240d4861f0eca206a03cc02504fa32e41788b770b2e33ac4fe40759802018c6018061002a19fc02b802506ca1a942bf8e0117f501b600682c904d101ae0318c030a022ffc4eb80150cfe015c01283650626003c5fe406380ae2aa45ff80251ab60b645fd80631b9600ec67581c71ce9018e00a8bff00ae356c0c3802517f6275c49284e900c2034433f8063046e197c330865917fa003c0358b4113ee39d468080dd006a193c05e84a7020203dc052889f14ad01ae02b8c8f1801018e00a8057004a0b6404e89ee80c329dc600405b80b610ba02ec9bf0b1207ec0fe8bc880a300bc0bf800d1505005600a8050807b051c01e40578daa0fbc01780050966046c045881311e9001636a8004801f2e24007805680b7036c52d4043808a010c633405790da297202acadd15ca2cb201cc07b005e0204346826a805f00540284029863620c200ec3410025003e5da801301a2003c00e8055037e2fea00ecbb500262edc16c800f180600a45fd8bb5002602745db83f305b2003c5b78c0309662ce453c801d17fe00bc6008bb5002632b42988c110f721eec24186ad00ba25e200ec0b11a460072014cd2317a212cc0148039145901566758cf48073393c439849e803b2b24727400f97fe2dbc5db8bb50026300c359805507e619f45fd801d0ea6316c007817f047a00e400984b28073296c6d0831b007101565fd8bb500262dbc33e8bb707e6300c5ff8c010d6600743a98a7709ba32f45bb8bde803b300c28085630026005404e811b05b2061c006801d04d6119c58c8069018e12cc01a8114803b389c0c3801305b2300c41a801d168207546f8401d8026300c5928a790382285c4fe400d8cfe0032005cceb1b962fea001c051000500165fd800b004a15e4002400b97f630045fc800b151a0074600800b1db22fe200ecbff07f60014257805517fa208460080510d02009400980031532002c685819b038600743ce40558d020fec02b8c5c80a3009436a8bfb00aa3004009800b0e460144030805a80ab2fec5ff805517fa215403080130016065a030cbf917fe239c1e1871080b730040058a6d0026251c0bc4057804a0014116843c80ab00941f98cce809b010c06884b705b234cc33f89c7187a078c18f87870aa5005600a8bfa8083171474a4039989a072200ccf2b193e00e2005c0250daa3004009801917f62ffc0058c250005006600280250bc61424009818717f606fc5a98c8900aa08f411d823712720da45ff8bfd0bf2182400c83f300062a6402b804d0b3a067402081d90d2a2f5202acbfb030e001401285e3037e3224284801316a619fc66380571d360fcc191804d0b3a288c4148a9b145206e4359869f0e3601040cd805480af00945fd81bf000a14245fc805706462cea02bc025000a0daa02ac025037e00145dc8c87106a12f40614053983a047413c4041804a17e40028041194501460128013098e219201fc4ef007d013e74880c9007f37d407f4025980200940098775000500965ff803f009e2fe45fd80131802065c1e18024809f00fc5ff8bfd17f6004c5fc88e7032e013c1e188610895013e0098bf911ce065c1f983c307ae106c622403f97fe002c5fd403998021ae401c403180621b1401f404d89820b6c616404b97f63aac2284049a02201f2023d019049900fe3ef8258807337243f240318fbe1f9a016c11f1ee100ae4b58bfe8053005c088401b8c22090a009c01b000a300c01583f317f60b2441080130a32197c01440138d461a04009866e805712846018bfb0592006c32c8653000a2cd4014c821027e09a200dc01b150e300a00ec841107e001400e85e104f2334c000832503150076141879113ca21ac13481db1221006e0028c0317f6208400d8651027e212200dc1f90027004c327401980162fea007c01d0032300c0c78ece800b3004007801b17fe001411c817517f1009665789e11965006e5ff800500162fea004cf7b097e266a002c00f04722fe4001802b14a208dc5fe8bff001224bc0028b390062082c72d8c11053a13542748c01102e26b44bf8c03171e359410a876f016a0d62002cc0117f20024001800f000a2ffc53086d5080a08dc5fe8239180608a452881e7125e2ce44d188e10f3a2d4c4ed820b107e27643b284d512f621ea004c02b097e3dec007800517f22ffc004823717fa069c05f8f171ece35fc3da8e5105da0bcc4f9837701ea266c0a98e9107c22abc23a82591c3238141228e6517f6280467c800318023c5c5ff823717fa069c05f8f1f1672406425f8f671d223dec40b8ea51fee336c31e8f6f00223e0c1b8801b04c61e840e8401b90ae203401c804680132fec6008025001e06fc0048005047a08ec40981f70daa0fcc28480b90bca061c684869f0bb632242fc8ca3033a12a470589b3017621c2004cc0317f2003c5ff823717fa) (ReplayFast.packedGroup 5 0x21c002800d05b2061c0158c01000600bc56a80890436026401d8a5f0a0219fc00b8087000a2ff40068bff05b2061c00f883b03da01445888217000210dc60e887501a2165c17886a30f9e267a015cc01003e20ec02085ed01122ff415d8a5f0cfe061c00180010c8a085c024843710d200ac068859705e2015400d80930a02000c02c8d89028e04ec4d884d112ee0c946b9405580f609f2020cb1100c627f201eca5f19d230cc4b7816f0ef21e2c3d9839680771404001867f002e021c04c8a47003e03442d0401f800600ec0208d5e802f00bc00182d9030e19fc04b826b00d201dc00982c901321a8c202808f002e034c24a833708bd005e0018d8b0161004e017867f00060b640c386a3080a023c0098097163209ac03b80691c9a115c24a8487066e045401a803c8027000c01780050d460034202808b0472140433f806b00c602245fe8bff05b2021c4fe81c11622034430a83370026240c2cb40058112024c00182c90a0219fc04c8bff00ce00bc0448bfd0cfe02645ff800305b2061c5e08431000a005c00f8097163201bc1358683047233b4161806901a2015432280790161015603a8002800b0264280867f17fe021c002802f01122ff404d8bc10126140433f800305b2061c71a805500be002c4e982bb0f2205ac3a0801b03b60b1413540678d46101404580730472019c04385010592000c35184050cfe024c0448073011608e40338c0116a6001416c81871c6a002c2e28d71064a11c40708a471abd019e5fe802f05b2061c00b801f012e01c413586831206300403b80691c9a2d4c22b807f099e15dc2be806718722134108409b90d6017a04cc0050051021e0018b4113ee01842e2408396a60f7a023cff5008d01b672887350b6a020a02ec11b001a267202dc025168239d2028cceb107207b201cc817180100a61fd802509662fec017811b001a027416c805b005209a401a80d5007201440de8de080b7027434083fb0966016a028c681010e1d746ff401380ba004a002c0050daa0142005c839001500f6017806c804700f45fc400f880a003c01140738d3e003c039409389720016002802480930aec52f843704f1011e66f8809008e012404982f8812b38640178e510671024e0078248808f003c0234091801e02aa047c00f029902360078ae08117003c6114089801e2fca042c00f1a290206007874c80fb003c333404d97f217cc0c3804c80f70c542e3407997fa240c3c6873e80eb12e4068892914ae138426881e9181901ae16c8c030b262eb410c8561017601b458889f080c7300c3518ecc80732f9c6e3400f97fe015c035801517f6009416c823b0c9a))) (q (q (ReplayFast.packedGroup 4 0x1c600400597f63f940028046803f2d0459c89f71a5e361a00dc01b002d007615980308037006c0418c0080370a0c5fd8025080a02343c18c29006a300473a8b531811005e5fd802f0c8a38d459f80251672016c01a8b41001a01746c34015804a2d0459f8060801f00946258c29006a016a001cc01002a061c01282d90cfe00a42808003012e09ac351857f080a021424b8e4c8007000c01282d901122ff433f8bff0a02002c35180810472234406881b519722fea001c029001e061c01282d90cfe14042e289f717f6000c40b80431076151407d86a30ac2161c0c7833104f9003e0448bfd0cfe2ffc012850110721d7400b84b718022fec00f80d10046006c351800f012202c404080370b8a30f400e883918310076085824f0a9e30945ce8a170039007e5ff89031c061a8c040401797fe20e459f8b2718a6356c0148a4701122ff43ae867f004a1404351808500e6003c0408017092e12942478239047a08ec6008b5717f602c42b18a17003a295c13e8a97016a00cc0788045016e0bc40138971033623bc2364017880a234411c807c8027027433f82d9030e09ac748806c800702245fe85010cfe02640018ad50026005c043803b003e0a2c0c78593175a0604192803d1801007e04c802f00262ffc01d800315aa297c280867f002e) (ReplayFast.packedGroup 3 0xbc7288e19004a24a46ca804b130e001c07f803f001203e2003c02917fa3a4404a8bfb005e394470c8d95009627cc57882fd05060d540038f7b057630047958b53102e1ae43b8800f193e0134549801c801336b46c0852f1c09001e0178e511d22025470c8d9500960bf44f98af106aa12fc00c4005804a034400b802900362ff474881271cca059c5fd802f1ca2025470c80251ab6014c70282f315aa0b6450089f3130e3c5c57880071b2a36b40278d110016300479588170d7215fc5048fe501620acc62a800906ae0014008802d03a20274259801300420c84032400b97f6009400580151c69001e00b81270052)) (q (ReplayFast.packedGroup 2 0x30a400f4005804a0b640058005002e00a400d8bfd1d2200bc33f82831ca202540128187080a001c41c8ead05e63c5c4f982fd15e22abc004802f004a02fc4b0400980123dec15d809d12c212cc01c80d504d6193c614805d1cfe33c421a4009897e0062003cbfb1402001400b801b17fa3a440938c1d1cca) (ReplayFast.packedGroup 1 0x5ff80570006300c0028aab00022fec017802518022d4c5968b3f00b619fc01a8c21030e0034327806f1622))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800240000004000040000000008002008a040000420200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800240000004000040000000008002008a040000420200080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800240000004000040000000008002008a040000420200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 58, 78, 85, 87, 91, 101, 115, 154, 174, 202, 205, 219, 235, 250] 0x40008000800240000004000040000000008002008a040000420200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
