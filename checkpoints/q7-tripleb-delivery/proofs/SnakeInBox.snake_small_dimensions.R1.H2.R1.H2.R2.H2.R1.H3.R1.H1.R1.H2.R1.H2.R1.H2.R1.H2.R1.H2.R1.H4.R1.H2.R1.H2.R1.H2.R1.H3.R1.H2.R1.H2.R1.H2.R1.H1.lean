import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1e61d439863) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd4da2246)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x620bc1682b)) (.fork (leaf 0x17627c4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10760740c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xeddd4254)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xb5563234)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x11fe38270)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1021e43a839) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe0dba372)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x111e1c436)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2744c895) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfc5f13e0)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11f88e)) (leaf 0x1622b45282d)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x12fe5827a)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21dc39857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdbdb035e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xba16c2a853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x153876))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10d613266)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14224447889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11d80a)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13b846)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14624c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe6dc6250)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3cc5a8b3)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x117e2826c)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x13a2540e815)) (.fork (leaf 0x13225c4a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd260)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x136e6627e)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf21d439855) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd85a9248)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e88d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x10a60d418)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19e27c4888f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf15db256)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb956b236)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13a844)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc037e)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394568a5)) (.fork (leaf 0x1822844f891) (leaf 0x2b7))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x114e22442)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x15222414809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xff5f725e)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x120890)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x133e6027c)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 25 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x114a27)) (.fork (leaf 0xfe1dc33837) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xdedb624c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023c440871)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x15587a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10fe18268)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5b036)) (.fork (leaf 0x1a625449883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf95eb25a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x11e88c)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13c8c8)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe9dcc252)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb155b2b4)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11be3026e)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x131832)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xd159b244)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x140850)) (leaf 0x1f63b4758cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd65a5348)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10960b414)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2744888d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12b826)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11b806)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x121e3c272)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1f63cc59873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe2dbe37a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c22844f89d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x113e2043e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x14620c11803)) (.fork (leaf 0x16a2744a815) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12f8ae)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc758730c)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13e8cc)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 25 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc758af)) (.fork (leaf 0xee1cc33857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdcdb2362)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x20238440861)) (.fork (leaf 0x17e2844f88f) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10e615266)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7)) (.fork (leaf 0x1a224446889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf75e725a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc05792f0)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12964b276)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15224444809) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe7dc838e)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de3ac678cb)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1378be)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422644a889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1035ff260)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcf597242)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x137e6827e)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 23 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf21d432855) (leaf 0x142854))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12581a)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xde19c27847)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1338b6)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12c8a8)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xbc5712e0)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x125643484)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x2022043c841) (leaf 0x1458da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1288a0)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x14227448821) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1368bc)) (leaf 0x3a43686b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4b817) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1005f93f0)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x134e6227c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ee1dc33837) (leaf 0x145683504))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdfdb836e)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x185703604))) (.fork (.fork (leaf 0xe619431843) (leaf 0x110e1a432)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x2102202402803004)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xfb5ef25c)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc3d802fe)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12d653278)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19623445883) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12a824)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb355f2bc)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11de34270)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x15a29416825)) (.fork (leaf 0x17627c4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x105e04406)) (leaf 0x1181c7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xd2d9e33a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13a66d4d8)) (leaf 0x1da3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 27 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 31 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 24 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61dc39833) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd5da4246)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17627c4d81b) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x108e0a264)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1161f7)) (.fork (leaf 0x15a2744688b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee5d53a8)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xb6565234)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x1398c2)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1021e434839) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c4e891) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11361f26a)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfcdf23e2)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc6d8623e)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x130e5a27a)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 1 6 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 6 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 36 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23bc678af)) (.fork (leaf 0xf21dc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdc5b1360)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b23542c855)) (.fork (leaf 0x14227c4b88f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10de14266)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x5)) (.fork (leaf 0x14224446889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xbf57723a)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x128649276)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18628c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe75c738c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xce595242)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13766727e)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfa1d439855) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd95ab248)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xda19426845)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10ae0e41a)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15e27c4788b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf25dd256)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba56d236)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x124e42274)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3783f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c1380)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1422744c821) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x115623444)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xffdf825e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13466127c)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023c4768b1)) (.fork (leaf 0xee19c2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdf5b736c)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd619431843) (leaf 0x110619430)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x72064)) (.fork (leaf 0x1a625c49883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x12e8ac)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc357f23c)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12c651278)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3545a875)) (.fork (leaf 0x13623445883) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xeadce252)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb255d2b8)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x138840)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x13e2744d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x105603262)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd1d9c336)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x139e6c280)) (leaf 0x1da3ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13de74282))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x124898)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2844e895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x109e0c416)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023e4748d9)) (.fork (leaf 0x19e2444788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf05d9256)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb8569236)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x122e3e272)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021f43a83d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe35bf37c)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822844f899) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x114621440)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4c897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfedf625e)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc8589310)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13365f27c)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fe3bc678af)) (.fork (leaf 0xee1cc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xdd5b3364)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x134838)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5602c)) (.fork (leaf 0x1a228448889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xf85e925a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc157b2f4)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12a64d276)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15226444809) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1298a2)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b8d3)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11ae2e26e)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722844c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x103e00260)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x122894)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13866927e)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdb5af24a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10ce12266)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19e27c4780f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf45e1258)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbd5732e4)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x126645274)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14622c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5250)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63ac5d8ab)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x11762726c)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x114197) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1308b0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13f84e)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021e43a869) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe05b9370)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11161b434)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfbdf025c)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc4d82302)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13d84a)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15623c45883) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xecdd2254)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb4561234)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x11ee36270)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xde19c17827)) (.fork (leaf 0x1762744d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x106e06262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x123896)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13ae6e4da)) (leaf 0x1de3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1e61d439833) (leaf 0x13be70280))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd55a3246)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17627c4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x132834)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x10d1f7)) (.fork (leaf 0x13a2444688b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee5d5254)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb5d64234)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x139842)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021e434859) (leaf 0x144858))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12781e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4e899) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1358ba)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2744c895) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfcdf225c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc658523e)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13065927a)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 6 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 36 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc758af)) (.fork (leaf 0xf21dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b124a)) (leaf 0x16a2cc51833))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe16c2b853)) (.fork (leaf 0x14227c4d897) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10d613424)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a224447889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x11d88a)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13b8c6)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18624c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe75c7250)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3cc5b8b3)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11862926c)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422644b889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xcdd94242)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x136e664ca)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xfa1d439865) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd8daa248)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xba15426845)) (.fork (leaf 0x1ba2f45089d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10ae0e264)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xf1ddc256)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb9d6c236)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13a8c4)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3785f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe45c124e)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1c22844f891) (leaf 0x2b9))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x11562326a)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x19222424809)) (.fork (leaf 0x16e27c4b893) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xff5f73ec)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc9d8c240)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x133e604be)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdf5b724c)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023e440879)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1558fa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619268)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x6a054)) (.fork (leaf 0x16625c49883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12e82c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc2d7e23c)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12be50278)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3945a875)) (.fork (leaf 0x11e23445883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb1d5c2b6)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11c63126e)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1422741081d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1318b2)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xd1d9c244)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1408d0)) (leaf 0x1f63b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61cc29833) (leaf 0x13d673282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x124818)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x109e0c264)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2744680d) (leaf 0x148860))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12b8a6)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb7d68236)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12263d272)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1e634c59873)) (.fork (leaf 0x1021f43a86d) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe35bf24e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x14227c4e89b)) (.fork (leaf 0x14227c4e821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea19431825) (leaf 0x11462126a)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x18620c21803)) (.fork (leaf 0x13e2644b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfe5f525e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc7d8830e)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x132e5e27c)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1de3ac678af)) (.fork (leaf 0xee1cc33837) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdd5b324a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd219c32863)) (.fork (leaf 0x1be2844f88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10e615428)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x87)) (.fork (leaf 0x16228448889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf7de825a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc0d7a2f2)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x129e4c276)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x129822)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1035ff3fc)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x122814)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x10716f) (leaf 0x137e684ce)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 26 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1d432855) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12589a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x10c611266)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x2023f4768dd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf3de0258)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xbcd722e2)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x125e44274)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe5dc4250)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3ac578ab)) (.fork (leaf 0x14e29451883) (leaf 0x63e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x116e2626c)) (leaf 0x1141d3)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xda1341680d)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x130830)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcbd9031e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x134e624c2)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe05b924c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15687c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x11161b268)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xfb5ef3dc)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc4581300)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12de54278)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13623c45883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12a8a4)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x11a804)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11e635270)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e2744d81b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x106605262)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x123816)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x13ae6e280)) (leaf 0x1f63bc7586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 31 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x141852))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1622b41882d)) (.fork (leaf 0x1422744d895) (leaf 0x1508f0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10960b264)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x13a2344580d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeedd63aa)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb6d66234)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12163b272)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1021e42c839) (leaf 0x147e88288))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe2dbe24e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1822844f89d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x113e2026a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12620c09803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12f82e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc758723e)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13165b27a)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 36 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb224a)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235c2c857)) (.fork (leaf 0x17e2844f897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10de14426)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x85)) (.fork (leaf 0x16224446889) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x12d8aa)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbfd782ee)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x128e4a276)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13224444809) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe7dc8250)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be35c678c7)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13783e)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xee15c1b817)) (.fork (leaf 0x1b22644b889) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x102dfe3fa)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xced96242)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1376674cc)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 4 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xea1cc32855) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd9dac248)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xea1942a845)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x133836)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x19e27c4788b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12c828)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbbd702de)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x125643274)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x128820)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1622bc568ab)) (.fork (leaf 0x1c22844e891) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x13683c)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xffdf83ee)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdfdb824c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd619431823) (leaf 0x110e1a268)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x73066)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xfadee25c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc357f2fc)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12ce52278)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15623445883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb2d5e2ba)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1388c0)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xda19416825)) (.fork (leaf 0x13e2744d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04262)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd259d338)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13a66d280)) (leaf 0x1da3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439865) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd7da8248)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x17a2844e88d) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10a60d264)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023e4748b9)) (.fork (leaf 0x15e27c4888f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf0dda256)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb8d6a236)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12363f272)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f42e83d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe3dc024e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1c22844f899) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x114e2226a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfedf63ea)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x120810)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13365f4bc)) (leaf 0x1da394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de33c5786f)) (.fork (leaf 0xfe1dc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12681c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xde1ac33863)) (.fork (leaf 0x13e26c4b88f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1348b8)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5702e)) (.fork (leaf 0x1a22c448889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf8dea25a)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11e80c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x13c848)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19226444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe95cb252)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb0d5a2b2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11b62f26e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x103e003fe)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xd0d9a244)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x10a16f) (leaf 0x1386694d0)) (leaf 0x1de3b47586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 16 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 38 7 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb024a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb215c2a853)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10ce12422)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x12223c46889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf4de2258)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbdd742e6)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x126e46274)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x18622c41803) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5388)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1722dc5a8b3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11762744c)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xde13c1780f)) (.fork (leaf 0x117197) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x101dfc260)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x121892)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13666527e)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1021e43a859) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe0dba24c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1de33c5788f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x111e1c268)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfbdf03de)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11f80e)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12f65727a)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615429843) (leaf 0xed5d3254)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb4d62234)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11f637270)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xee19c1b827)) (.fork (leaf 0x1762744d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x107607262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xd45a1246)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x13b66f280)) (leaf 0x1f63ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [125, 101, 85] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c767618a8c9d833b0453b4f1b9d8229d278ccec114e53c5e7608a709e2b3b045374f139dc6299a788cecf14293c3e7678a129e1b3b3c5084f0b9d9e283a784cedb13e53b5676a89e29e0f3b544f04ed79dae2752765ced713a5384e4e28e131d9626da782ce1313653c0e45586f29e0322ac2c14eff9156136a77ec8a900913bee10086e711693be643384c70c913bde3a9831505d53bd617d82ec9de70a1474e4ef18be615b42ee4eef8aa2154c4614eed97063aac5c24eeb94f215d453d4ee9828622ba6c0c2351b0208f2773c8ad0bba24e42ed4e1593d613244f64ec789b201dc4584ec194d63aa45364ec395122a2c768ced10b0222c406a88b69da322bc06988b69d9b29e447c8a7a9d932a945538ec581f6041c45685a3115d3b4e54b8eb115313b8652c8a5711e628ba772c09d14853b8e7718a5314863b647718edd1d9e294c7728a05142a289c7718ecf1db6294c7728a55147628f45178a2314263b845014ed9943223c450d4ee5948627ec47289fc9dc73b8c7728ecf142e3b745048ed913f23b544f48ed31d8a3b247668ed11d863b046ac8d5712f13b0676089869d873b0c4ca4ed19da2267a766cecd13593b2676489bc9d8b3b144e64ed39da6276a772cecf1dba3b6c76a8ed7145628b450d8a15140a281c4fe89f513c627547728ecb1d8e26d44db89b1134a38544d14ee5938a14bc4e04ee39d9e3b7476d8a3f148228bc76f8a27142a281c770c9f313d623844f64edf945e28644768a1a9c27384c4d08ea51345384e76389a49d9f282c7578a0c9dbb3b6c76c89f69db73b6c76e8ecf1d963b1c4e389c9138226d44db89b1134a384c4d14edd9dae275a76dced513c93b6676c8ed71da6276276cced513cd3b5e4e78ead13a13b564ee8ea713bd3b4e7628ecf13953b167648ec513753b267668ec913553b367688ecd13393b467688ed31aae35544bb4ed39d822612768cec313253b3e7628ecb13713b167648ec513513b267668ec913353b367668ecf1aaa354c4ba4ecf9d82260a766cec313213b2e7628ec7134d3b167648ec513313b267648ecb1aa635444b94ecb9d822602764cec3131d3b1e76289971d8e3b246a78d4d12dd3b26760897c9d8f3b0c4c54ec59d8a3b1c6a88d4f12e13b1e760897e9d8b2634761c8a913113b06452897a9d7f002449b800a9d7b002449a800a9d770024499800a9d730024498800a9d6f0024494800a9d6b0024488800a9d67001446980069d63001446880069d5f001446780069d5b001446680069d57000446580029d53000446480029d4f000446380029d4b000446280029d4722ac45388be9d4322a445288bc9d3f229c45588ba9d3b229445488b89d3722840054e99913e002a74bc89b00153a56447800a9d2722340054e919116002a747c88900153a36443800a9d1720e40054e89906e002a743c83500153a16419800a9d071f140054e818e16001a73fc709000d39f638380069cf71c140034e798e06001a73bc701000d39d637f80069ce71bf40034e718df6001a737c6db000539b636c80029cd71b5c0014e698daa000a733c6d300153996368800a9cc716640034e618b2e001a72fc595000d39762c980069cb716440034e598b1e001a72bc58d000d39562c580069ca716240034e518b0e001a727c55d000539362ad80029c9713c40034e4989de001a723c4ed000d391627580069c8713a40034e4189ce001a71fc4e5000d38f627180069c7713840034e39896e000a71bc4b5000538d625980029c6712c40014e31895e001a717c4ad000d38b625580069c5712a40034e29894e001a713c4a5000d389625180069c4712840034e21893e001a70fc47f0005387623e80029c3711ec0014e1988f2000a70bc4770005385623a80029c2711cc0014e11800e11c40024e0f800e11bc0024e0d800e11b40024e0b800e11ac0024e09800e11a40024e07800e119c0024e05800611940004e038006118c0004e01800611840004dff8006117c0004dfd800611740004dfb8006116c0004df9801211640054df788aa00226fac453001137ce22780089be311340044def889600226f6c447001137ae22280089bd3110c0044de7888200226f2c43f0011378e21e80089bc30fec0044ddf87f200226eec3f70011376e1fa80089bb30fcc0044dd787e200226eac3290011374e19380089ba30c940044dcf864600226e6c2270009372e11280049b93088c0024dc7844200126e2c21f0009370e10e80049b83086c0024dbf843200126dec217000936ee10a80049b7307ac0004db783ce00226dac1e5001136ce0f180089b6307840044daf81ca00126d6c0e3000936ae07080049b53037c0024da781ba00126d2c0db0009368e06c80049b43035c0024d9f815e00026cec0ad0001366e05580009b3302a40004d97810200126cac07f0009364e03e80049b2301ec0024d8f80f200126c6c0610001362e02f80009b1301740004d8780b600026c2c0590001360e02b80049b0301540024d7f80a600126bec051000935ee02780049af301340024d77804e00026bac025000135ce0028023000d35c60028021000d35be002801f000d35b6002801d000d35ae002801b000d35a60028019000d359e00080170005359600080150005358e00080130005358600080110005357e000800f00053576000800d0005) (ReplayFast.packedGroup 6 0x9b417d82a4a13b09f4178509b812206f284cc14b115d425e430885d1185425613682f0a12720ac848cff3100d423e3c9878f1185423645a81f907320d92845c8b503fa105c1b05089886a41b2843c3dd01de0eca842c5a50b523a7a841c1d10d9222c2840c1c10369384e0e081b51e2705fc0be8e9c9dcb135c29a4edf85c61e5c4594ecf8b6e16e474f4edd916a0ccc1db83609db70e2c45b4ee387c64032787cea509013c462d985ad1d3d3b0632389530c853b0e4328ed38ad618fa766c2d1059a230283ed07d1d9a3b4c7618f1b150e3b047888f0f1dc63b6c76e8ecf14ce295c5348a191dbe3b9450d8a590a0e27b2772c9f3140e3b9450d8a590a4627f2772ca151406284c5148a3b1dca293a787cf0f14463c4c7708a369e233c4c7708f11147629447718a689d9b3b24558507d958a2b0c83e8ab31d9a2ad283ecf1b15063c8c7958ed79d922aba78dcf1b1dae3b54528907d1e2228f276bca651daa292c5218a6314b223d452b4ed5a0fa28e451b8edf20ff3c3450f507d9e1a3c3c5124f0d9e1a41f483f8ed51dae41ec709507f9c2a27c283ed063140141ee4df849d138141e65ba8eb516ed41de5d78eb3176141ce63e87c118fd41d683a9073116a33c440f8cf2a0eb22b467883c919e541ce67883c519e53e5e7cb8d1b10e634627cbcf9711693c2669d8ebd1a7941c66a18ebf1a893c467878a291e22418c76e8a049e1f3c3c8388e151e1141c68318a02a0df2e8c45b8213174141b60c688b0a0d72194834c5730c7d419e0638151029541964578155007a3d32831c9fb1d8e27f2830ca5714b215642aa8ea2a0bf2fac5ff8c0117e22fcc5f2891d17b94176751905b9d5e3a8282cc8650c2e214a82bc4890bbd4136755904ca0ab1cd43978e7709223a8a829c73920894146449881b1011413e4108815101541360f981eca09720344b48808a093130432450478ae619127e2c30305f63f1428e50458e7e3a8a821c8191015410618082eca07f22d47408e790fb540f627b8485090140ee3a884bd097140e6293851ca06f22d437287e11cee3a0439650358f861bda819ced11d8e19940c65031a00a40be27a84f71d3d40b62618ea70ea2132c7cf502b90ce1902814cccf07423342813ce751ce2408a72cce311d46396472f8640a04b22bc2f68e531c623a8a811c8b3203e25ac3b65021916a1f744b287de9c9339047248536a03f1d944594e53915e3f6472985eca03b09ac1318ea0a03722bc363857f1fb14066018826b046d405e5968695165d40566218c451f661eac4594f01915e3f642f68ed11ca63c0274bc6b51d2e3dba809c84d12d6214a779c2811de540460cb88b0a01f20244ad880e9b7f0afc6df82c4a01b08441c3500b915a03e41de8124a01317644565007915e394472c85eaa00b14e471e90038a8a3a8a800c09106320bba7ffc23d1b0222d41b483611b9636a47504ffd81220bba7fdc86311693fe618083030a3d3fde0b9810b039a06ca7fac0cf03193fce386870f1d3d3fc61cc839b1d413fbe1a483471d393fb64318fe49fd73acc6f68deb04513fa6459876b12ca1db271ec5391c7a14d27f3c1b5037a243c3524fe58ece22ca7f1c417066610327f0c7d911693f7e3d38fdd8f5a3a8a7edc7a70f461eb4751860311853f662f488ae9faf22d41cd80bd06c93f562e185c50a2d3f4e45b820907323f461c888fd07153f3e45880c9033a063a7e6c20905b60b027e5cb2d03422cba7cbcd191a363e5c43488b29f830f547e04fc98f3e1e6c7514fc791f605227e2c4c311653f0e5708af69f83084412a4fbf927a14fa7dec76f11653e0e43c8f829f7722bc7bb88fd1e993ee66828eb91a0d3ede48581b49f6b072c7be4fb398860b546224fb185de24841754faf982a30aa7d6cc8b1d6e32327d4cd251f513eae14182ea9f233e446974fa99f2234b27cecf9d11653e9e36386c30d9a3df44584fa58a7624ec29e4fa38b4e225c4064fa18f82126c7c34f9f89ea12e27cec2a1122e0a8a7cdc5f50bf2230a7cccccf073a33427cbcd19083a346a7cac735127e1cca7c9c79d11853e466948ebb1a553e3e24d8f849f1b18c43178e9e9ef31d5c7bc4f8b8a16144c29d4f89912a228a7c3c535129614da7c2c6c309f214d27c1c87d11853e06316862b1d3d3dfe49182ec9efb05dc0d94f7b8b4220427bcc7551d3d3dde0a688ae9eeb22c433a89630cd93dce7238e5b1d453dc62f489570bd53dbe28c894b0a2d3db643b887b11853dae1b2891706cd3da6596819b165d3d1e7a388b29ecf0e3448d838e9ecb39bc74f4f639d7611227b0c8b506c20da46d483991d413d7e45780d107ae3ba27aec3d707b217a27adc8b110fe19aa7accea90c42159c2af4f5781a20e1a7aac62110ce213a7a9cea90ace16942af4f5185a60b3c7504f4f82ae05c42f54f4d828e22ba7a5c32d08193d163c88f449e930a341478e9c9e8f39ec3b58f458f2a3a8a7a1c06f03193d06458842d00e6063279fc7490e9a3a7a79ec28b05123a7279dc8b1032e23fc0c94e7b91661d9c73d876a9e7309ec13b8e9c9e6f095c12e8ea09e6b352c6ad4eed9dda2e3a799ceed17193cc67768b8a9e5f3bb45c44f2d9dda2e1a769ced315453cae7698aa09e533b4c54f4f279da62a72792ced315353b0e7618a949e473b0c5494f219d862a4278fcec3151d)) (q (ReplayFast.packedGroup 6 0x333466f51e79996337a8f2cca51975478e6528cb8a3c331a476551df9882315a8eecc3f18ad476e6208c54a3b330fc62a51d7982a30b28eacc171855474e5f68c02a3a32fbc60151cf97da30128e6cbef1809472e78b8bd89ddb2d4c77651c996aa3bb28e3cb2b167d47165948b3ea3872cac5a051c195fe2c4a8dfcb01162941f683e8aeea37b41f45764f0d948e3c9278dcf1b1e1a288278dca1d14693cd66998f349e3334c479a4f239a6634da795cd311a6d46ee8dd8ad69daf46ec56a507da37641f456c4f279e4e2af28ddd1bb1dae3cac7918f191e362a128ddcf27158146e67938abe9e6b34d479a4f919a4e3e427cbcd171f2d46de68a8f96a1b3344c86c51b59a2243627dcccef1f7146ce6768fb8a0f733ac83d51b199d241ea782cce71e0946be6728f04a35b32ac839d1ab19353b2e63d8eca9e0f31e47834fad98ee3eb48398c849f5b3eb464951aba35246ac6389073190146ae7d68c8ea353316c8d3cc47234b30c48d1cc1d2343302c8cfcbf5233b2f7c837d0bb17953c5e5cf8f169e3f2e7478f4f2197363c8283bcb971e5142ee79690bb20ee2e548378ba4a0ef41dc5d950bb977a2efa776cb651dd93cce5b18f329e632d84798507996ba3cba796d19b1e5a41e45ad90bb16d541e683c8b78a3372d148cccb31232f2c6c8cacb0523272bd48c8cadf1e2b2b2c78ecec9156d3c9652e90629d9341d47648f251e3a29f452d8f149d933b245545075948a3c2650e8a309e1726c47855071935e3c2a79acf3520e23c246a05071a0e2352279acf3520ea3c2469f5075a0e2351a7dccfb91a0641d467c4fb99f72343283dd07b1a0241d467b507b9f72342a782cf0519fe41d467a4f059f723422765cecb20e63222765cfad192d3c1e7839073190d3c1e7d68c949c2b38548398c829c2b3eb46484f179e2e38548378bac9c2b41dc5dd4f17977a2f1a78fcf1f1e2e41bc5d54f17a0ee2ee278fcbbd17893c867908f1f20de2ea278fd077176d3c865de8bc29e533ca4790906f174d3c8683b8bb49e532ef45e04eed9dda3ca485d8b729e5341e45c04f339e663ca485d8b709e5341e45bf4f319e623ca485d8b6e9e5341e45be4f2f9e5e3ca485d8b6c9e5341e45bd4f279e4e3ca478c8a811e413c9e7648aaca0c7418c7938f1f1e2e29fa831cec915553c2e78590631c2a3c1c7658f0520f5463e2b5862122154636637830318d9462e386902f1fe63a9c25e8751207212e281ed0851fe63a7c24b903c9fb71eac7ed51899d52040406580b0a16f310c6229015216d461e45984c30f421daa8c2c287062a0baa84ac2fb212942be45b8429215d460e3e082f0a3033aa419880b70161415e45685f720ad40ee753903aa2ff3a9c27a903aa2fb3a9481e4ffb83e222cc77d81f31ff61da28bdcea700e6018a8bcceab03e60cbc0f64f899d5203fc06680b09d7f3afc7c451778f823eaa8bacea71f3d3bc677888aca2e7420c0ee517194b2152c52b516f858a246c163516d8592238c161516b8a36250c2905169836a24140dc51678c8e25143224ebd85fe3af41dd8450a2cb3ac41cd80c702a202f40735163898a3abc34887a909e545863658ebf105a1efc4514f6b9ed622d28afc5ed115d45761c388b6a2b719cc45851598cde22c28abc671116145562f788aea2a7177c4565151853e22ca8a7ceab0db945363ed88b4a2973aec44851499d7a11428a3ceaf09e545163b688b2a2871da445951419d5607b277fcec71dfd44fe3b588b2a27b3adc3e3513b86c222d289ccea9016144de14e88b2a26b0a844595133854a22ca898c2a3116544be7538062a25b3a94014512b829222ba894c3691169449e1af88b4a24b0d9445a512386c622d2890c389116d447e1c888b6a23b0e3c45b511b871a22da88cceb907f9445e0a288aea22b04ac4565113824a22b2888c1211159443e09388aca21b04a4456510b9d52157a884c1911161441e0c988b0a20b063c45851039d6a07a2880c195116143fe3ee88b4a1fb1f7c45a50fb8baa22b287cc5dd115943de2eb88aca1eb1f8445a50f39d7a227283fc7d7116943c675384b89db33afc22b4ed5916219ec7ba50d79d52188c0bb855f0afe22c278ccf1921ae298452b854b14b1435e86b8ed514863b6476a8a4321ae43c483f8a35143a3c2c8318e151e0e3b2c83d8f05135e23644d84ed9945e28cc76c907ea1e328640428a1a9f93310c7e48c44a1df131c43385750c7d43b609188aca1d722dc21a88b701a23b8a874c08f01163a72873c6ab098e1472872c60f1e89438e45780c502a23dda870cadb0bf62b7286fc3371d39437675f8456a1b71e843d488c2a0f741ec4e14ed59daa292a7cbcf971a3d43667cb8d1ca1af3b545264e159c2a27ba831d06313fd43560ac860b115d434e458807503ae41b2868c4c52199433e2f588aea19b19f432150cb9026205c7c150c997e2097c5f950c79d5e13143d684f2a18b2cb43408b2ea18719ec2b68646a183310c3cb8c449b8708d46e18236a17f18240b78ea3217b3acc75050bb96d2420c5b350b996762cf45968b2f1642243458c50b78f46230a85ac66b116142ce17588eb05e942c61ec88b6a15f08441c850ad81a20e3a855c23d11ae08e2854cf490819429e458843500da41b2852c8b1032a41b41c78d911fe1428e40c904aa14322cc7a8909f9166) (q (ReplayFast.packedGroup 6 0x10d498c535190f64c229a7c5f31d454d362fa915ea6973b1c83653499cfe41129a3c2ab05523f4271dc6df229d4c6610993189c87390c71d8536a68b331466b534395b6057c56e5341965a1a0c597533fa1c22b248d6533d8cfa1314770533b9846418e61b8c4c9dc319044a786429e373c6c7709062a673019c910533789a645fa99acbd117c94cce56d860d15b94cc62b6932f8d663be2996c803109d4cae66787ed19a14ca6459806705a63e72993cadb02b22b72992cc4305c23112991c8ad1d4248840179270a64310d410882bf124e0b2a98fc8b71db6246488e531d915a15b430690f8a63732c46625319a56e3b6a98bc8b31c96131481553159e563c62989cadb0c122b72988c4370852214276aced511614bc684292f0a61f246c88d530d965a1a145974e459da2084c9814fdf98863f7c6224e419c8238ec89f4e4b9c96391489f530ba2ae395485a5309904e3afa983c20f22b93b562be8ed4a60b0f944575303916e10941cb8edaa60305cc0ba8e9ca5ff07240db52fd8e5e259c39852fb838203ac0db52f995b6180456e52f7916e32f47cc91e7198e336c95c52f5887222da95bc397256d4bce596868f165d4bc62b0910aa583477c90591e118ca478c78392c0a5df3b1c15f52d98cf24b62972d2e5116d4bb63e0849b0e5d4bae724913ea5d322bc2f9882b219d4b9e8858e9ea5cb083c7e852e39cba1912970c1d507c23b6296fce9f0ac6442a96ecea31e8a4b6e377878ca5b319fc46152d798763142712ce0b1c0e389481252d597224a0c5c952d3820a06ca968c08906020bb2967c1cd1ef94b366ec88c0a5973a7c24c915ea5930bf417652c7a1ee38a487c52c5902a206c46152c3a10a2022960d1e719464ae495fccb5257b331c66d4edf9dbe3a8295dccfb07ca33f295cd1ef23623e448da8f2b1f523c6295bc39511814ad633e8ea2a5673b448ae52b18cfa451a950d2a1116d4abe0ea88c0a55b166c2cf8e9ea5572c2c59052a9892620ac39852a7892620ac39752a58cfa455a951c56d0c7d4a861ca83d122394a763dd929ca53f3aac74f529d89ae126c29a529b897643c294ccfe11cba43d294bc1b3120606e294ac8b10afa19ec8ad52938a7e252429c52918a86133c29d528f8a8a3dca946c4c70d661462945c5a10b6a420445652738d5a49ca869c8b1086a0344869521790ea485c45952898c7e391432252878e8a1d044615285916a0ef44568573103e43f27e2c3010a863f12941cefb03fe22ca822d0450d1e1a4c94150458d161a4c34a868f208a230a941c7431d454a064108813101d49fe1de8033046949f688488fb220d49ee2148437109949e60bb9218a4ef084c3c482bea4eb1aa4939c59d0d493a3674688c2a477105c91d5271915a444c47b9114a4df22cc0fd82cf226549b64568dc32442444a935d0b107aa1caa934c10b021a3bca81cc4bd207245d2933c4cd0a861502932c5af0b563a7a931c0f51d39498676380750a69497e37086ed229d497645788250bf2457a92dc72b0e5e39cc812525986620cbc74e52578b6220ac4035255916e034421a90eb0e661cbc10983e522b9494e11b8915047549460369108a49f130c2a1851c9cfb43f473e8fe0a49b15c4320524b8d5249262d386a4a48f22cc26286431c9644fa90cc08924314916216843b1099490e0b99188a4830cac19e88b5247f2194427523d916622d40fe913b225236a485050119162440447390109f8f22bc7e38f4ca477485c42750df866a437a91cc429116d48de880906d1b223a8291acec709aa0b0a919c1f1228148c61079140a45f02f4886522d8d4a05dc36088b0a43b00b490e522b83ea4502914c15102aa3d42913c1f31d3a02dc19d817b244b032c89c5223868a0d0c74e5111a2222404876522182a20554750521f81220c5417b521d83fa0f0c11a521b882e103290cc1cb038203ac0de4fd19fa222da90bc873083a22d290ac8ad0062055488750a38b4e428a909c863109d48461a09206a41f1404878520d8de2453a905cc5118a63ecc61b92099832308a903c8b7086a033c8ae520599a63c12901ccad1981385664e8c731c2948066248c5ca3ff467c61c51fd983e30e28fdcc1f186547e65fb8c0ca3ef42ec5f05193979a2f8283bcbcd17cd3cbe7979076a0f341e483b519b96662d1a796cb3316993ca68c88b1ca3432c1c58e51a9960e2c8a78acf1515ed3b267648ad2a3572ae456951a79d922b328d6cab9159941ce8398cd5235a32fa839d073235a330a839d073234e46ac64f5073a0e632ba8d3d1a71c2a46a463a51a7a34a469c62f51a5a346469462551a3a33e468c61a519fa33e4684610519fa33a467c607519da0de46745fc506fa17641bc5f150bba1763cbc7948f2d173142ee85d8bce9e5f4664797919b16bd46668cb91991691465e8ca9197166946568c89195163d46468c891931611464678a919115f13c5678e8f1515c53c767648f1d159d3b267928ec9157547d6752804300514176135873d0e8e098c82e50bf8c02059c85f4f9f8eae12ec753862509aa3e7a8f9c6cf09bd47c641886f49f2f20c43754f0991321a6283ac32100953c361f683ea9e373c6c78650639e36291c831907514bd3c9678d8f251e1229227dccfb91f2d46ce8d98f96a36f3ee48db51efa36646da8f6cccd19c147ae6658ce0a3d3) (ReplayFast.packedGroup 6 0x52662cf917ca92f22c421a8ff4a92b2cb49fd8b2ea92722b40e09112a92308e44898236a91f0b7c7b1548d82d205b44605453a8a615d4456548b98a2336c6328cc728465226a0f8cb4a90f0f747745485a75a22dca41c0cf263d52062618ea2a8ff22dc1eb915ca8fb22dc1eb911ca8f70e9445b54798c5251de43f8856a8eb02dc05c914c9d6f3adc4615473a75a3ab475054718c3e219c42b546f9d5a0b6c750546d819a4572a35c0bb016e22b4354861f28d3219c31f54679d5a3a8aa32ce5522a93ffe45a81fd1ffd518e4328856a8c322bc89588dd2131517e06688b6a2b7420c8ad545d83ae3ba2a2dc0b9016e18fc43288b4a8b322b4a29910ea8af030c07a9138a8ab02f41cd836aa8a702fc2bb88b4a8a32f745fe8bc92325513e30c817911614d3645786bf2699513656d8add02ce05bc750544b863a512603a82bea007150c801544783fa0edc11a5445a1da369488954438a72251c29e544183ee08f2a1fced11db550f624d8538a877030c89c543984de083c91954379b9a3a82a1ac8ad0ae6206487b52758d8649d2a19c4fb0a3950c601680f721d944de4599137123e4542758ceb11d453c1e9588ea2a5ef22cc4338efaa3c722cc7de9142a5734aec66491ed279e4ae28f0d2bb231a32645f591cd1f5e47648f091e325ee32d46518f0718ca314461d8c2720be304a9acd2bb231a32646008c1317f64d62793d37d159222bc4568ab5264e3c9c5688ae4a5834aec8c68c99258150be95d92f6a85b4aec95c51b3a57646caa15d18d23c1385664c918d1c29481695d9204a35f4aec8d74fada31a3eb28dcd37d237141e696a9078a1774df496a93bd21762f9a790d2d51e41465e9be93bd232e2d3278fd2d51e3d472e96a91ca9daf4df476b5429a6fa3c9a764d3bd26fa3b228ddd37d2375467e9de92d526fa467c619506fa6fa4b549de906e9e5f4ef496a937d1e5d47de9de937d25aa47da794d37d277a3ca28cad37d277a46528d1d3bd25aa4df48d1519da77a4df496a919d1819469e9de937d234d46669be93bd2331509e9de937d232e2d1a78ad37d277a3c5278ed37d277a3c72792d37d277a3c9278dd37d277a3c6a8c8d37d277a464459151c1a37a47028dfd1bd237d47fe9be92d5277a47fa8f7d2bb23dd3ee695d8fb8a36f4aec8db507ba57641ea8d8d2bb2361479664c91e4a84b32648f15423a31a3c1a765d18d18d63b2aa10cc991941507e64c8ca2a83b13f427f8e9ea837033c89c54199d3a3bcca0bc20f057d4fce35593f2a82b43b46bf910ca82703fc0818e9ca82322cc0fe82fb04da4542a07c8b7281b0344880540b89ee16cc78754098216043474e54078b6a424aa02c61f0c2e22c40e581baa80722b41e190ed006600d47b753f5890a121c45683b927e9500685c8b0316154ffe409881711854ff6705848f20094fae4569057091217dc9f553fb8d261a3c75153f986220baa9fbc67d1d814fd607c90eca7e71b0c2d886a4a7e3084c45b53ef8e9e1d4474f53ed87ae033477453eb92a240229f4c8b304da3d447ce53e797e241745f953e585ae0b7446053e38c5221fc426527ba4f610d49f0c6291161495e44b9256a7bf0aac156906ca7bb29642a58a56a7b7286427d8a1aa7b322cc60d8fb326754f5e458843501a244129eace9f0dc61f8a9e9d3b91d3d4f460e581baa79f337465e8cc4a79b22b424286b321ed4f2e66793ad19a14f269de937d1e3a3f0c78a90e115914f1e12c825b11814f1645781cb2787034484c53c180660f0c09653bf9f2246d47d493baa0e30e9c45b4fdb9d163f6a83ec3011eff3dfc17753b9916a218c785c6e31fc146f69be91bd1e162b1c77593b920f93c2e76b907c9dd74c9c559537d94f24df453c8a7b1dd602fc456537d916a15dc53d52bb916e33f495d937ca77b4ef4785848b20e14ef64569071006a3c2a9ddcd391e694ee679391baa76f020c0e992faa76b03e49d9c3d507654ec68708ab49c6f22dc10883d522b94b2604492c89c7338e471b8534a75f00ec015912c9dc73b8c45b53ad8fda1fac75153ab820a041c404522f82a248ba6e7cdd31b9e0b129d4cec709ae0b0a9d3c3e507ae203a9d2c209059e45b286bce9f0ad63c4486b8e9ea747084418882c8a74314ec7118534a73f21fc428539d8992131c898539b916a15c43208e6322994e662a28e2b0a3d4a9645884cd25494a6e269929aa72f151c2a488c2a72b150c266853e9df722cc77d84c71fc93ef64a18fbca72713242638f9ca72339fc73c9142a71f4dec4a0924ca71b3a8c2489004a71722bc415849b1e22496a9c4c543099a14ea9c3c02b007244b29c2c3d707654e0e09e813b22394e062699174a61321f4984537f862220ac976537d905622ba926c67b24994dee33d85710c894de60fa936ea6ef20ac24d872aa6eb03dc4565373915e011445783e301a2040c77452df9d3e3c442bc92dea6e31adc35981b701d622b272dc63f1cb6190a951c6b325454dbe1069140a6db0c243d988b2a6d712449b25369805a44b29b3ce2f1c56145a9b2c4d71f0d3dc67b888aea6c73954867536188424d7e207840ca6bb153c2a688c2a5d7390c97550b3862242ca9add15d223a08246d68ea0a6b33044960cc2918764b02858d0b10e5d4d5e215840ca5a7072c969535581120c0417653539c7e391c29b5319916e)))) (q (q (ReplayFast.packedGroup 6 0x159ca2c55dd89f21aac3524e019c0a3804457849b2ad9576e6118c3d23be50ac8f391ef1f224eec7d491b52362336c66394892a22314490590c1185d57668628b3aa2b706dc7db915aabaf4c947ef8ead1fe15756a3d90711d4153b6457849329d9574e56d860f15b95746457849b0d86394aae7cbf10e8e2fcaae6cb3916064682ae5cca7196151ce8389472a99b4b1ca6690f8a53b1b1c94e55c989261d1c39655c7a8a644eaae2c4bf0c4a18faae1c4930bee457aa40d481116557067598ea2a4eb187c93a5473a8f651caadfcda3223d56f626a8534ab77420c0dd5481a9023d1aadcc6b70c7d557645987912ab94b9e6fe8e010b3615a42bf92e6ab6f22dc068947eab6b041c7da55b390ce215cad8c6210c4a3a7aad6d5ad116d56bead083a9101956b61f19590ab57485c20b8852ab530f141e488b5103222b2ad3c8af039604147af5553aaa624e492751bb96b21adc5ab51e5a3ca46ecad28ad0a37746ec57455a595b62b745648909158d568e6048287180d568698288b6ab3f219431f559d8c3e219c26394530d5618faacdd21707fe214aacccd792229565e24b8e9eab2b08148a05593a7e208343955591916e10ac7ab558f8a02140c74f558d82ae054c46050f1897a43c2ac5c8c30cfe21ac32155899ac6357c45b92230856033c76d5587901e2564403558590ce185c7705583916e3b8c1f182112b0324ac890557f85f607f46c0551d90ce1acc310951caafb173c2e8863ea9cf3c4ca739138aaf72cec59790c50c6622c45798afb280155e613683112ab155de55a91ab115a2b945739327158e46b2abac08903823edaab9c8af2106126c8af4fb79f6e06daab8c303227d55be72d8ea2aadb22bc7888fd8aad71b0427c853aa493225c36084f9249155a644b8ecf0d8213e43525567989a313c8608c2f23f555964158f7a9f271e647c95563915a17cc2b790f8aac300d4787555f8d7a151c29f555d8dca478a8becdff22f94c367f9930caab70bfc460555985f60bd2aabd3ef29895556044907caaa7130c2a1851eaaa30cfc1a094f8aa9f1eec9b2517da10a45f2aa6cbfb219251428e1c8632a954b0e40c92c2a38f471c8e18b2d165e2c9458c890d162d3a3645a88651fc13a6e74d8e8caa97213c4b18854aa93290c9ed8f1a9e430a049fc541f916a449488690ed1afe3fc2852d0a5116d3b2e765941ea84b3b2ca124f319e623c8276bced715d147968dd8aeaa83f507c8f24f17a83e32da7d6cfad1892318a78fcf1f25aa3c5c5ed55479e3e2f5aa10cf1f17a93eb67d69420a847319ca1154f9812653e2aa2cfb311663f7c3038603216d550e45b9305905e4c12aa0ce6924194f5643193d4a6b74d6c45b55079aca541a9c1ce051fe64a0c8a74fdb9cc23f6a9f9c4f927e5503e458843500da3cec6cb82c2a6f309dc9bc54778e9651daa55c8292955515e0599456a5eb21fc45892f5281d48be91788aca7fb38249fe53ed82024fb2987c8b7027604f49879382a6e31aac9b853758d561adc3599375036d4bb618892eca51716c4945553f89f21aec2a38538a4ef10dc93b553d876e0f0c1e288ad0b4e412a942c3b7250954ee3aa920caa73187425f920eaa6f0cbc107922aa15b22dc21590aca9470d0ca515535867e50e2a4cc4952931372e39e901d0e8e3ac2a4dcccf19a240a4a4d517b82ea024c142917aa6a31ee49a84fbd9cf222cc73f8fbd272141361978281041e41326dec8b71b7a372c1c45533a506229c37451aba37246aaa98c26d06220844163552f84da4e8aa96c1cd116154ae04882f0aa5322d44318e7caa4f376c4605525867e0d0474e55238c3e213aa90c1c31181547e7f79140aa3b159c31f551b867a22daa8cc4c72a2f1acc835551585da02549805513867e4dbaa88cc652845543e24d8fd8aa1b040c022912caa170f1c8a455099d3e3c442bf861329e5541e911936eaa0b22d41e083952251540e4318854aa031d2c43394ff8c2e4e7aa7ec57f29e553ee3a59476a9f3025474e54f7891608d2a7ac8ad090a50d2a79c56b221553c6a0584870469502e24a940aa9df22bca779376a2eb12f48ba54ef8de24e2aa76c5f722a943ce43790f2a9d7420c94b54e982ee4d5aa3bc8670c2e51daa73c33906763a72a5ad4b50c7d52dea5b88b4a25f024c89754e59d3e420c0e681cb115e12547888e53206150aea159424a9c72f245e854e1a3f2537ea6194c71181537678e8f151f864c9c56354db989a5366a108c611f59535e3f28cd0a9ab0ad4617527da4fa22c2a69c51d1272147a9a7c5f7269d534636086a4a1cb2b6c56e933321c9533e3b087631fc153367308ea2a997329c6588cc923da47bc7c893bb1f5246d49e7d3cf2361532643690f2a98f2fc41348bf2a98b1b8c8a754c397e6099c5f854c197e224745f95201a4023852a5fc49b0e5d521e4578105290d52f6456911511b64432a5dc0f301ee3a72a5ccf11100d52de2b988191fc152d64af863ca96722c458b90c529632c8459b54af916e0f5c88d891b28f94afea0f92bea0cf419c45754ad916a219487a54ab8d963afaa54cfcb1ed22302a53d15d1b824472a52c6b32185528e13f81f126dd42e659e90b9162e2c827f1c271085a3f8aa50c1bb11d206caa4fc36f06e20afaa4ec33f24614c3624c859f090a3c3a9a0d341261a3a8aa4dc3a31181) (q (ReplayFast.packedGroup 6 0xbb476781ab0d4a55a4361928f035e22bc759812f245e3a84b439010a7770ec41d4959d0d5643b4116802d221a187c4338897075e4eec1d783a9076216c44579385116d4eee35293bb07b6215c42792390c960a0c45882f5248605dc18590a926be4f6a9ddd3f3115d47de18a8ffca7b7104cac6567dacfa4f6c5178a4327ba47dab47d68f2775568ead1968f23a9576eb4795daa5735a3c78b92b9285e572aa6ed67d27b653728ddd5a327b659f48dd8e1525aa4ef49be91a518b9532eb4794caa0e75a3ca17518dad1e4ae29acd5a32d1e4d628f0d5a32d1e47829e4d67d27b64f22960d68f258150b6b47942ca577568cb3e93db23764aec9be8c99231a4b549de90731e0947e6ad191f8a17759f49ed91bb2175465e9ed967d232d475ead191d69f5f568c7d74ec9a7b63b228cfd5a327b659f48dd919e9e5f59f49ed8f2e9e534f6cb3e8f28a32b4f6cb3e9194a347568cb3e93db2376468a8ced3db2b4659f48ce51a7a7b6469a8ccd3db2cfa4662a13d3db2cfa509a78ad3db2cfa3c5278ed3db1e393c6e9ed8f1a9f8759f47e15191acfa4f6c8c851c1acfa47028ded67d237a2bfc58a51ffab4659f49ed91bb23fd3e46b478f909f535a3c7d456f1ab463042b77d67d15f95bb6b3e8afaadd7568c60956e9aab6230418582f4adcf59b42e990ecadcb2304aad830b046a00b477982f4ada75b4c11e56e39fe65312b35c23d26da49fcb358238a4ab5b3436185290a5a5b844578e7324a95b2e35590e72d9645aab70c5290a5a1caab6fcfbf0a755b763dd84970e55571e76095c6a28b4d9c7a28ea31cf24512b6dc03722595b6672d8f46a5534d9c95456d7a42e18fab6ac2ed11de0bd2b69d36d2cd53dce73d8f72ada30c6404882eaa56b19ec95a56cf805a47d2b66c4c70d5613e4801852121ce5b2eb3696c9a6da08d2b63c0b722715b16016808f23e9571e3219167242e571ab61c02d2be95b067de8e7b25da4db417a56bfa8a618fab5ec7bb26ed5aee0609138ad730c547d5529189f21eec948938ca59b449496696b7a276378c892527f860249fa837d67d2b464f6c83791f92d2246729dfd68f236e4efab5ad5d51d5e4eb2b59d45322995ac6aea9120ab6f10d4adb56af8ad63a32b56c49b1c7a496ab55d67d27b6469c7e18eeb1e295aa6457849b1056457ab53d1a12d4b3cb479856a39da23f62b50c8652a455a7e1e190ecad3b083c1614daf9b5e3a82b4dc6c12d331844925569786363b62b4ac8b101a240426d4cdad1b524452b49c0c3016644e29f0c43527c15a46a608bdcad1f22dc69084371a4546feb3e8afd237d5a3659390b8ad17499436186a4a5c7398c97156899d8e01ac29f56878d02067c4584f738c72439c28c8e271ee55a162da80f1115d5a0e31f8f730c855a06726863eacff02dc912567d95e2513c579540191622c645929400acf7022418082ecacf32fc412f8bf2ac9f22cc17a83032c9d58966628c4d2c4959de122823caceb52246635673acda08d276ec8b503fa3b72931c0fd24c559c68c9966fa33641e2b36c48b006a22b2b35c0350a3159a60fe823caccf47ec9005665858e239c1645251885a4942b31cb2d033a2cbab30c19f16062cbc58594b0acbf07340489296acbb02f4887565b9fe64bf2b2cc29105d5595e9ed8a4327ba3c72792d3db1e4959565868b212b99594e24d87bb0e6d5946a108be8ac9f131c80f564d9d3a592e03982beac93186c30e8e9e9e4b4f7479256479d4e3a7ab22d4f90622578ab21cf811f1a57dc458546d916e488c108946cac83488c7c4563f806235ec887563d8d2658ee260863cac7316dc8854d7d9afa35e411c54d38a3e1474a6980350d6e43b2aadc2f92ab558de433861726213ac616d87a71d61512621a9448a897084421a944aac6b0b4c035916eac672fc480e8bf2ac632ffc82f8bf117e6573c5e8873d292a58be7988b37169558b65f894e19b962fca9ddd5a317fa3044611920b186e5444a448cc719b646c47dc8f9127763ea486c91af19ae331465894d9189a313c62191fb05be5382b15c26f1d3958a66d58ea0ac4f36748365625a9b232c2b07d60f1099588e9ec94d8a11722d4196908aa74b3d449d282c500d63a82b10c24b0471587e83b954cac3b2fc41358bf2aadf4334ab7561b816e44eab0cd1511b2a44cab0bc8b3098e584ab0ac0cf23013cc68dd8f30a0f346ec83c4f33a3763cca8e4d1bb23913bb68dd8eeca0df46ec83751f7a37647da8ced1bb2339584e45988671fc9584636388b0ac1f258442a560d90b24e5ab05c8b31d423d440fb9130ac13525c0b988b09ed722d474e80b71ed5581e21a806d05853ac67588ea09ed722d492c8ff11ed542c61ea90b0ac0b58149fd867b2021581675193fb0cfa4042b01c203228158064158f11102157fe04b82ecabfb224c44a9396abf7131ca8e55f984f20bec17655f7839606caafac08f008244b294ec09109f64a7299cd133226a07dc99c55f388221054ac655f1916e08448578da322b957be20a9148a97320aca5c55ed9cfa398c7514d899b0a362483655eb81a20e4a6c5cd851b160afaaf4c2c91b260afaaf3c429086e214aaf2cef324623a72af1c2fb04da0bdaaf0d44f0c3e185c96988b0a57f219c3a58850a3ab2f445f5905f239a304c8ea8c2723b230eca158c5123ce544495f942cabbf) (ReplayFast.packedGroup 6 0x5c66b7d8e750ee15c0643393f5289e5c04428932d2dca131cb0893bb07520ec4ad09719115e126c45b83d31d7a1adc3598fb7036e4f0445886412dea406ca298ff321da443401a8db328165c5c74f4ebd916e0f4c1e596e52e3222bc24d886727ea513cb808851265a131cb0893bb075e0ea41d895a12b8e18fca2993c1038606fc75e84f509ee213c40097171d3e3b0cb5b955b249608f275ed3bb2b420ec4b08886727ea513cb80932d10a25c64b7288af09360ea41d784c72b8e4f040df81c30c7e514c45b83d324fe59acb8885450a865a0ca4792552d6e0e5c90987d506d6200420c96fb1cea478ab8bc4c7075e0ea4b8b53c19f6e06dc45890830ca23f62b8cc3af07520ec49c288b6adcb0ebc1d483b1276622da9fad3f5277658441d881b503864a5c6d88df721065c04b7284f509ee5c64ad093bb2c224a5c84183b1036a1adc43384c72bc24fd4457849b200e5b9427a86211fe613dc9f795b11b6237dc1d783a91ba25bec9e080bd02323af2b8cc3b1036a1adc43384c70c7e514c1d783a92e320a1c9f782ed1d865c6ab8cd453098e219c1d783a92b424cb4b8c884f115e200424d8fd91c9a5c5c74f4e45a6da47dab8dc2f925995c5e9e08dd19cd23c04b09936d1efd3c061368ef4a00f401c9b1863ca7834ddca6287c1224a5adc1778dd92ab55b96b0883b1277606d435b8867098e5b9431f94531cb60ea41d795c727ea070c94b8db11bee4204b8095a1278259acb8885470a8a150cb41948f1e020a1c3a88dd105da3bd4b5b936d204e3b0cb8b4f01876206d443381c3252e36c46fb90832b424cb44288e912e3222bc24d8fd91c9a19444588f010b0a3c2434b81a124955c5e7f996faae330ebc1d483b1270a22dab72d3f5277658441d881b5098e219c35b9297210642041d495a10c4257843128ff3115e126cb729453017a046431e96c926c6400cb35823526da0bec82e9718adcb4eecb0883b1036a18949fa86211fe6578426386b7252e420c84083a92e22150cb7282870e9e5c5c17556e587524eecb0883b1210206d435b84c72e22150c9e0929721064fd4af086250c423fcc30b88b110ce070c6d88df7075e568445b96152dca5adcb8d88af0936131c92f94c5200639142b89713219d5c6e9c595b10f823a94b8a5719a04e5bea9b1ce5f26c55c5e3e0938aae2b3bcc17557139cbe18f2b88d16b2cda5b22b87c8af09361eec71e94eead935b2428e53f587620ebc1d493b3116d4fe614393f8ac2322dcb08874b0e9e1d441438095012613ec1d783a907620f5c1e995e5115e3aa405b8f1127de3fcc9fa91d529e2070c0df81a32a4e0b9c17c92b7230210941b583851bca0b22b86c6b1118558462638867012213ecb8083a907625684b08944f0346214499688b707aa0f5c457849b2e1a2004449970b02e622c436393951eba496c8af86510cc61edc770955f1f06435405b910cae1b219cb809611289e213ab85c09501260ebcaf257099cf6392c751548f9cb659ac82e8d6f1b955846433809501265c041d788b72bca0f5c45783af076202dca0d9611291d5c1e04a8093075e57928d2d55b05be44fa9fac49727ea3c3aa47c3d7115e126c1d783b1291e4604a0d8ed111623d74401954aa91f025404983af2bc95c1617d8e7aacef59dc17a4ebda0ba08e2b80d701116d50be211935eae034eecb80944f081605f40bb88b1285e100c0bf840507ae22bc1ea83d3075e0ea41d895a124fe3af4af28ea5005a4da411a849d05f65c14a4787510e9e4fbc788901aa91f08d49b684c710ce22bcb0b948f037e4bfc8d281b709ea420c8bb937725d639a49c556db80565b6ab82c8af0762568440282eb2d723e9c80d8fa12e07134c7f9570187a60f2c9dd83af07520ec475e9701252e06d46d882831ba2107c9af570185060f5c457849b012a024c75e83d307960ebc1d483b12b4210a4af2935f016e4604a0d8ed106f222c489286170d8e5464867969b037e05ac88656ff837e07140dd56fda8a64432b7dc731127a1cd2b7cc871271d50bea1794f8adef06fc0e381baadeb18549c0548f846a08e46ea948f2a4d5bce39e8ea29e0b06fc0e381b6a91f4adc894836b10e23fa4a29948f0d0219026e8d55b118208f46e882f69d7b070c75e52ff837e4bfa8d2c1bf036e420c6d99113251a171c2dd96a8a6fb00b4896824904714ef690091bb25ab3ecc60c4e158cfa19ec96c873b1d45572e7c88fa9262950be1d79231116d475624c95609d7b104c75e53db986e5444626948929b2331c6588cdb198a46dc66b8f9120f64c54921d1b51f5148e60df81baad37462caad823ca317376c8c55527846a08e46ea9526a783131c6ee8ddb047a59ac9b686b727824434096848b251949566ed924aa317556c4608dd105e9492eaad88c11ba20bbab65c40f082623029ddc4f9098e1aac30f8867112e56741d783a92b424eecb35927f2d96571c72d863f24960a1c3a8874f1d9e1a940d381c3037e0bb4175936d05f237d412286c1259a22c4761918b24a9492e1d486ab098e219ca8e936d034e0bbc49182ecaa3b49fc28c8f732cda0bec11a53bb898e1aac30f8867112e0ebc1d495a12b8e396c31f966b24fe5b2c9dd951d24961b0cb4d8527115e22c481d83dd1fe649529ddc6ab0c3e225cace83a9076244348769415045a4eec14387510e9e))) (q (ReplayFast.packedGroup 6 0x218cad08549251e1b9445b83d707960f4c457849b2cd656843fb961122ee40dab35d66b291e492c85887311d761efc73b93ff29595cee1d783a907624ecc45b55e1ae66131cb8088b50c421894af0902f09ee1d3c7f98dd12aad5786b9b9733289e4a5c84183b111623edcaf088af0c4a188426386b72aea5c0445a886307525684b8885430a8a5cec1d483b1075e4ecc45b573b9fe6126c8038ea30dca5cec92d87c11f620baca7882871cf55cde27c9737112e5c0445a88632e66568430f9213050e1d443a78ef727f20bac76787c12a3a0ebc1d483b1270a22daa8ec8af2ba21b0c24d8e3d200a4e2c3fb9036ae6f13e4141861f2e6e5c0445a88632e660ebc1d495a11b7e131c3558ec32b3e571c72d951d27f259649f787c1092e1cac397927f1ce65b32a8ec6ab098e5c0445a886307525472b9cd3771ce64012b9bc2832b425c0445a87f7100a218cb9983af07520ec4b9b82eb0f8213e4b5c9739270a22dab9cc8af2ba23e9c24d903720093a2e2638ec2ae6f5ccc18882eaae6b131c769c8711da53df673693769e0f3d1478352cf9f6a4b3c7be8fb7115e420c35b91770936396c8024dbfa6da0bb294dc5ad0afe53ca6ccc02d26d204d4887573d8f820c54b95572da34e5cb2b85c4991e1d53c69b682eea41b1b8c90655e58dc64832b94d07b277d5cceb9982e92e5213ecb8088b507520ec4431828701220254af288af2a320a0c909932d2c22214444b88930fe653c445b970b1d52359c24d973d03464c046cc88b1221a1b1c9ca929b1b7e5aa2b9ec8af09363aa427d83af07625cf4ad083b1116a22bc1ea849b2b76131c04884fb075e5cd4a0d97370d6e1ac4b9390210376400c84195730a723a2cb905735875e0ec4acf94532e695cf645886c725363d74b9e93d29b7f3a7c92f971eae7b3b44a299138ae431edc74d55e5875e0ea41d89385116d5cfe35b945aa41f12f426a920eae672c0c8e09701116a5ca4a8c8ab528524794b778b0f238e21c426384fb194e0ebc1d483b12b424f74b9988af116e32f41ea8bdd093602240488093012a28bc521954929ba55dcb768b0b2d1a4724b9f81af03462d0c5a78f331e3e5794a4e9300abcb22c458b94b30d8e4314926929d272a46845a5919b185e3cc483c92312bca551c5e98f131d5236645f4905f1a1e5c84a0a910d239a5bac62c8e0b0dca475c9e58fdf2e7647647ec96a9285618140b390d5217e479c9ed8c191ea25cf42638871075e0ea42a48dbf0cfe1944afe90129b7f571c35a8f832026214417d880129e24fbab9ed4432d125cf2b9fc4fb2e525ccc45780950126024404488b707aa126cb8088b510e2131c1d783b12b4256ecb9f95a107625c0445a97292e6622bc45b83d5093656ec27d8095012602440448871075e0ea46df86e52e6e39f481f914d0fee5ce26dfc4c720065c4435b86ab0376420c802853f0f821eec76384352bca36fc06796932836514c8158e3f0cae3a8c8848ead26c55cfe45886c72bca5c84372973b1fb23b4489c94532e4e1fdc73e573d8f8245bab9dc8050ff243d47409738ae4322bc24d939507520ec4ad090032e563a8c29f87c109a60bd49b68e2d29a6514cb9057399cee1cc2b9bc3af0762514cb9ad41b2e0d4d8eb438ea0ab7721c426385711cb640ac35b86ab2b764d8ab99c3af07520ec49c288b6ab973ee486c95caae634c94750972f98860b6c622572d9f864ec4a6e572ba7124e32b39ce0b27194f6e5ee8bd320be2f94b759451184e4f6aa37cc43188a4c94a378fdea8cb12f49c05729ae5222daaa0c6b703755b86aae94809c6b1b8c7f25729ae0222d4431944f09f60ebc1d483b12b420f541eb83cb07a622bc30f80890122024c04a849b2e520f541eb88af0c3e024424d80892e0222d4431944f09f60ebc1d483b12b421d2c94e88b11c6a420c0dd86b7098e188431297112e0e3fccb70941b0dde5504a2990031e225192b94d5e51d52131c31286171fe622c4b7f8435019e506ca2997212e465c9c80197110d6e06ec84190050a7e3b1cb9487c122120a1c9f782c5281637b4b395729812213ec24d83b1289e0ea4263808920065c4435b81bb210640143db86b10d6a1894a298ff30c2e22d4431972905d20a0ca7893d32b621fcc40986e310aa3a6cb595729a0065c4435b81bb2106401429f87c11d8e0bd488482c51bda556ab93d453116a218c372903f2d665c9673b96faae4738247088e53210606ecb0286b70c795c863fc93b91e215c7e30086091d45519631e8e5f9cbe519271ace351c9e3802b8ec6e323c554ee371953aae2710ec2158854ae371b0c94856b79c1e3834801853f127a4e22b8bd00327fa123c927c9490a7d4f6e61d96f118a2308c9ed4e358f7622bc24d85351c6a5c3e7f9970eace7556cb3952cd965a2cda716ce230a3e3884714915e9c47388c716915ea8073fcc8ea53f59fe6496a75ed4d31cf6400a9ddceaf1d455846400884eae035c04b08828705d61f04176936d1dee1d3c3a896e5098e4eec1d895a11e023af4457849b1e224fd435b8fb7036e22c4841901b1ca640c47f993c0a7eb3af445797012c220a1c17682ff24fe0bac1858df526da1d3c3a884c710ce4fd4a2783af07520ec4ad0863f1ede514c2e69403037e4b347618ff3205e4bb4927948ea783409c3954ebd875e0ea41d89385116d) (q (ReplayFast.packedGroup 6 0x59c6b3891f8aecf2ad44568c43188a4c94b9787ad289a39a48cd90792ecb464cbb1d62d23f15d865e98be49d631eb4758575f84da0bd2baed6a322115d565ee8be9185e2ad44568bc917a2417c5f296eb23ae4b049ac96f117e22fcca2882630e7a5d44baa575ba34259baba9d1d1185e2ad44568bc9240a0bec5e88c1917d6568c7d7935920ee310c622972f20f21e9cba89752aeb32fecb788c22aeaf150c720853eaeab5d4c83c4db39bee37746d9955aaea739a48cd575195b62b74a268eaf2e3d5d3e6178b252bb22d3c799942116422cdc8e88be916962ffc79896eb17a2475c5f29358ae9b2c34a59548ba91650b2a18d43111595d2e6589749986e536a7eecb192caa3f0c26392f926263fa473d8fdcae8f218c42b574596963cc2a1bc2c92bd250daba1c03104ba08e2734ca2f14864f7479453c19876477c905942b2e0b5444b2cd1e72912331c66d93bfa3624efa8a0c20b228137a62108de905913f8eaad93c70475481611e88db0475559e55a88ad189a559c992972f23f251348c99707a33241e295ed2bd285946d666796b519a1570eae188aea5ab309461b956725aa3132722d58f1d3e125c78756fd8c86190435b96fca2cf15b48b355bd90de21ac461570f915e5c3c24d87bb2b7947de8c991f8a4eb184c30a8e9e9ba30c0411a552390ce548a9edc2ef1f6255c2ba0cf450dbe478a834c87120d15a1e5969687165d36c60d98db103695cceb9988ad116e0f5c45785a107aa219c35984c72bf65d0427d95a109ea13dc817849b1fe64fbc9ed973b1ede3c046e88e7b2df64ddc29890252d52392c2de863caa5b513c30b952d036553de35992a3248e3a8a9edc3a927b55d06b9988ad2bf61acc45b83d7115e4c349f7974107524db4a7b89432b4255548b59275115e126c2d088670d6657eca5a95850d8e5bd433f96a924ba3fcc2df95fd1ef549d6b9988ad0d6622dc1eb88af24ea2d0c1d4974107aa57ec986936d29ee1684a1a915323ee55548b59003047a1cf465e8bf3291e3f7c7228a43145e30bc9ee88b51f3232a49f790e1158e2f744338b0318b22f2455988b1236a513c0bb81732c225c1c9bf94f0a4eb225c93a51b5a8524794b778b0f15a22b94b768b0b2d1a46448ca8b3916a23ccca108be917fe5bac5a58f3117a22f945fd96f1185230ec62895112912331c66d91bf238e47248e591d323ae4764a1591e711622c64a139079232647e46128c37189a53646588cc519ae41ec7dc8f91262a3ea48da90d91a1e48147f192031832599ab66c70d2b614e067c09380ae7736fc49194f0a37746ec8d18c2f21824802ba0d733115a1acc43384c72e8218fcb9d9733115a16841d496cd2cb25c143f983a92b423dec9ed85cb0a315c164568867098e4a8c8049704ad9b5ccc45695fb2e764fbcb2c9498ae835ccc456973b2bf64c349f788670b420ebc1d483b12e821fccb669385116d5b36b9988ad2bf61894b66973b261a4fbcad88ff3098e16841d495a11ef64f6c28c93c129ee4ddc17d8e692c2d5d0645690091de25c12b66c3b1075e0ea49d988b6acb3219c2639733115a57ecb9d85a107521fdc8048ef127b65c1428c848527dd54769bf8e7326ed52b642d8850a4972fc49438bf2a91f12242a2916aa7831464b8885c50a5a14ac8af5705898e4f6caa9928d1d465c14a7b573b915e0ea41d783b1270a22da82dd05b1d3d49263149248a0b73a9481e53dba0fa0c0404c82349ebb100c89d510b8afe442ab35c8ad0b422064ab151f79f3e126c3dd8e9f1fe61bc4935539fa252449490b96beadcb0244b5c530d9bf64c3297fc68b1185454e45685f30ada454aaf0c5732969402645685f709124022b80c6e321e95cde01a9526ae5b2b1cb9688aeae670ebc1d483b12b425cccb9b9701050e1d443a78ef727f20bac86a9385116d43563e088af1e22126c3638fa1203613347f9938aae030ec4b9997370c2e5c0445a8863194e0ebc1d490d52bc22d0c97f96e517ba2c0c9c79519098e43148e08ab528524794b778b0f238e3bb49cf97332d7243529cfcd0f10a24cb49cf8c59116e32f461783d707960f4c21b83151c8a47dc4578ac71f62399c94d8c191cf63fa43718bc924fe59ac17f955b239628bca4d82df1e4a310cabb91ad2dda2c2cb468b4f1e6650845f491cd1f5e4764a1591e71eba1adc7db81b7162e52cc5a58f3127b641e48cd91a11f862b6c56e80a1205e3af40b78da52e3e3f3482d4f5d87ae22bcae3956f0c9619442498f5c9c4f389c28e55e1912e5ae490950d587625cccb9b86172e0222d443183af07525684b729519098e435426396f5116a45dc45b83d7115e1b1c24d929b1f0e3fcc26693771ba24e2a86ad54b10a24cb444a889310f222dc1eb88af0d8e126cb548fd90cc619447c3902b2b8e1edca2986b70d62230c86a910cae6f5cccb8088b5076222c4b9b8fb70d6e5784745973b27821d3c817566b861e0be417753c1ae765cdcb9983b111623edc26386b72e0222d4af08e8b09ea40bc27b8ff31ba2555a733d4f11f62585ab9dc3a9075e5cdcb9983b111623edc26386b72bc2571cb8088b52b3e3a2caba95a12e225cec73382870ea24fbc6df82ed05d63fcc24b82fb0f824f049474e67ae025ccc45897372bc20ec47db84c70d6e22d4acf83a9075e571caba97112e76399c72381bf0386) (ReplayFast.packedGroup 6 0x131c457831108520a0c10895e92746486c18897d0a43748c490d88b10d8e131c141842904220c4415f8ec72bd24e8c438955905d60bd4bdf83032ae205f407996931cf60b6c3d68ea11daa519a90dc8b524360f0c7eb97431e6e3a847b0920505b6485cab85129ad9644a2b30cfc31d665984a26582997922f445f297872856333c668932b074e5d2abfbcac72fa64beaaa6cbfb2a9a4f9c83c92f92fed609e7dc91af1f2243647918fa91e695cfe0bb8fb503965efc0dd973f2271609614a8297082210541649205231737d48c55123a8a643f290dd21b05f648747895129a25222d2ba5cc2f28de4f9c6288bfb2a225bc4a448c232e964632bfad11328b25fd2894d12911ee448ab67c08d2d9d608e5e493dd233959fe074967eb043134ca9c581f924a1dc2c0ed0f11d3d606e44b9522a2b7456c35b8642b033431458c5817afee41e2a50d4a1036e021c789529fa53e53e2c0ac6b72b3d3ac6188824f04965884abc9743240a59b401683032ae23dbc35b981305d6599427d82e11d61604e142828105d24c04c08d4bb0369603e5969045165d603672c90ceb00f2cb45979363833a4d8ab0ec311049e5884abc82eb2e8659dc16495e92cda13ecab88eb19d623fe2af1c8b116862f2455a942923ca46fcb778b0f238e3bb48e58b19145e3c94abb96ed16162c84a008b4f1e66508462c8867115a600c5ee8be9239a602cbf196c5062a597c048977102ea05ccaf18e67050252ecb0e8c190dca2b1cbc391ad1e625fb45a556c5945e2ad44568a4327ba5372c01c8b116862f2455a942923ca46fcb778b0f238e3bb48e58a2f1e4a55dcb769401169e3ccca1084c7115a4324125957923a248141818e7b3006597c048977102ea05cc79094bb2d8a3bcac01c8b117922ad4a1491e52dde2c3c58c8a2f1e4a55dcb768b0b164250045a78f33284222b452193dd300653745a591a11e62601c5e88bea9d631514758580ba3425734c03cbc9169658c479896eb17a2475cc035809afde4d6279ec0f301ee3cf4a5d5807985e316496096f12c3e41e48cd8b2d165e4bcc0ce93e729164d6460c8be52af22f72c02d6f126774ceca6c57ed96322cdcae697ed2929600e58c8ab5115a2cdcae692f320c25372c00cb2d165e52540cf819d21795ffe5968b2f033e067479b5797af2e2032bfecf17198d524e044803325f604cca4957fb97e21d045f957f9a5824d64b788bf117e6587c39e826320f25d44bfbd77523355fd635b94b4a24f44944969126afe74be49f357f1956a22b4b0f9079233646849ee94dcafdf2fc45f995cf2de53cf679e9140afdb4c4c7e1561f9792587abf5c4912885389e7138518afd35e9475057e7915e2b249939194afcb131c2a386b12e215f8e55a88ad115e2b249939794ae6f5cecb9b8f6ea8a322b40e0969ea9835bc4a609450afc3022484051e198b24782befcbe52f395f762bf8e00af1f0c54bc757db98863114becc2d905be2302bebc26d1d9a45bab4fc8ad00665a7abeac57d219d5f4e564813f158d5c967409724afa30d141a194f91f555f3e628942b2a22522483957cd86ee0dd41cd9436a86322b41e19430af9703dc0798ef3246252eabe4cc511846544461b8ecb29b64ae2be0c8af09361f0436397c11f42133492d57c7969e3ccabe2d61529f15f0e32e866910a15d4e18a80911de60baabaacbc9156a50a48f291bf238a3bb48e58bd117d6473462c836d199e32f4baa90c904965d4abe0c8af0e1a1c3c24d8f81203651947f957bf812a3bccbd755d5999e575466857bd81ee03ccb2657bb85c23ac27dfd72b20063efabdcc0331ba15ede767880ca82f10a474e8f3d282d5ed657296eca0eb56a44064ddb999e40a4a4d83771d9a0c2c1644efdab4202549be802d225a08e46be8efd1bb641d41f783e8af670bacbd8c31121a95ebe91894f8abb72f245e88be520be5bac6138beb239a475c65395db2f0e5bc46678cd126562fec1d393e6af5b1c3438792311f0253e4a328ea91fe55eae0799614ac9b3bccb26544184ae5102bd4d46f2401576e6538c2f1876477ca1588b51846482c61b9511194e576ca448ccf19a24caca6583a72f4f51bca6d57a580d60b8416057a3aa223134a4494d929955e8604a937caf3f42fc56e564b8516592aa83cf3d2a0e3a72bcecbfb2de15e6e4338625109d5e660199492af2f56a46e850ab849642aabcad1ad1f855e4e6118c36af23310c622973105be0b64a46578f80e20afabc6cf3117a15e2e405895d101d5876b618ef2aacf0c5487482eaa3332f745e48c2f156a466483c94512de2308c9058c372a2252246638cdb23623ee47c893151f5243648d78cd7198a32c4a6c8c4d2ace5874b98578997ba2f24617919b20f25144b788c23241630dca889489198e336c8d88fb91f224c547d490d9235e335c6628cb129b23134bb392d4af0f2fa48e68faf179230bc5e895a317ca310c62293590f5a53845f8578597e24d62bc1d6a52b4553865f491cd1f5e2f246178bd12b462f9499294e126b1522e61793e728de2ffc8ec96eb2856309c8f38c3b29155e067e18b0caeff556c902577d94864f748c8577b8fa21f347f25779ae8a568abbbc6c32a1d5dd67e191a0aee7310c62293251d615dc618a809105d55ade26696b6aedf4c54bb6d1af2ed743647d45769a0f253648c991f925a9))))) (q (q (q (ReplayFast.packedGroup 6 0x553417392ed240a4074b038d9724a1553655a942923ca46fcb778b0f238e3bb4aa495772dda2c2cb468b4f1e663c7c5e4942117ba2fa48e68b212c625bac8eb8ac7235a22bc24d8c2f057e0b24a1b8ec7052a3ab460c9495184e553461d96f123be482ca1595112912331c8f6978926564f2c801853f2c0a431a92ad29705d6420c6fb81c50f823e1c76382c3052a379417682ff2ab655c492a8dd71bb20b6c17082391db600c48ad4fdd996246c46628fb919ae5dbe7c8976e9b6709841328ea0a5e74bcc9f3515b81923a82b02d0832c0939c6b2f88af0936131cb7a97dd0d8e3fcc8b682951ce2469417587c122b63e828d2c617098e13ec04997af2f96506cb0a9453116a40ac9c786571f7d3cf614194e902ee10a410883cf07be0c449d195e92c9637949188f3d2dfe4694aad96931e6e48126f6cf0d02ee22b445b8345068653e494b81cb115e597caa48ab52fa646b40e28df721060cb445a8871194e0db4667837f06fa2d0cabb96ed14860a0c65e84292b42131c8d28bdd05d61f047d08ec70586456c8848ded18b22ad4a1491e5237e5bbc5818b0f238e3bb4585968d169e3ccc78f8bc928422fa48e68b19164258c4b7591d727ba131cbe98df710e20a0c61788ad19c64104afc82ed2e7628bc60c82ff2ab655c46d98fdd184e3ae46eb87a30f562b6c5a58c3b2e6e509c79891df0d6a1ac483c8bd12856230c8c98be523ce2254b475789ad8a4684bc4528baa9255dcb768b0b16422ad4a1491e5237e5bbc58791c71dda5a345a78f331e3e2f24a1091cd19c64104b62980aa2b722bc24d96f52fba133432e86570cca19a47f9925b2d0a456a8d2d4f9079e0c449d196452e76469417b57dd915e1b1cbee521b8d8e3e82786cf0d156a50a48f291bf2dde2c0c58791c716863bb445890c5162e2c9459d8b4f1e663c7c5e49421115a22dc90d8bdd17d247341418cbd185e568467184c727ba5bd4945944f02fa05fcbd797cb246245dc7899369093a435c9f883770e56333c38690412bf23fcc62c977105d628bcb628c191486552486a82a923423ebcabb9327028204f462196ed15924dd48ec8b0b2e9a41bc5908b4b2c623cc4b758bd1184e2f94bf88c3b2de2482c96a94231d96479cbc48ec31951435e45b828302fa5ebc0bf88ad2f9648c47899369005a3a94a2784c72dea10a486b83d107c23c1409e81351fa206dc9ba81c31bd20c2c95b88c1116a0e8c43894b51d86516474f95a92e0137a614182f71bd2556a86bc28302fa5ebc0bf97cb24623c4c9b4849d005a3a94b9d8429115e1b1c8b690d7116a0f0c7eb82391afa372475095e91bea0c5477e528b9e1a2ad4a1491e5237e5bbc5818b0f238e2d0c77688b1218a2c5c5928b3b169e3ccc78f8bc9284222b445b921b17ba2fa48e68283197a10a461795a119c6103462c977114865524abb96ed161652cc5908b4b2c623cc4b758bd123ae2f9494583d111fa0f8407596f72fc228bcb6297f123425bc46148c3b23be482ca888ecb2a424fc41bb8ccf23ce5f5407582832ee2185c43384c72f7e13ec04980952f5a59048c096fb28a65c9ca2d88b520561adc35a938f0cfa4ad40dd900320a612443a190830a721efc96c57d5a52e0bac8b497d30616070cb6588c1194e104460c9788a5170a0c45688b724363c34bb888671162131cb7a95a1115e4a2c9f883852faa22bc24d88b10d8e185c26397bf09f65eb4079918122724e54b7d94532e4e39648158ed50c9e433abeac2eb0f8243543869376a51722b445b921b115e126c45886c7158e2f745e48b4316060a0c2148f0d2ee25524abb96ed161652cc5a58f3117a22f9455a942923ca46fcb778b0f238e3bb48628b17164a2cec5a78f331e3e50845f491cd164258c4b7591d718b2219c20684c7197a30bcad08ce322da0a5460c8c271876477c94588b1115e126c363916d0c2e131c27d97ad272a39c476a8ec7057e4bb4b9e8e592fa94a2e94b82eb1bee0c2cbe09685251645cc0da8db12d8a32a40e1949b234250ac8f39788a1af131cb7a887121ad548607596f708520a0c2068fd11bc6548407584290506185c43384c72f7e13ec04980952f5a5a4cb20918128a65c9ca2d88b520561adc9c792b503763ab4841973d286d548617591690616548276ac8b10d8e3b547df4e719f7a1e9cb7d8e7123c53c3645b88ad243632f419688b510e20d0c1a294f906fa22c41418429115a568426396f51e1a513c0bf8f1329763a94b9d917726d2127486b88af027a4dd497d94b50ad63fcc74f872f24be4d9cab74f0da7ba131c19688b510e20d0c1a294f9194e0db4667837d156a50a48f291bf2dde2c0c58791c716863bb445890c5162e2c9459d8b4f1e663c7c5e4942117ba2fa48e68283085230bc4568ce3252e37dcbe98f0d148655248b99577235a0f4499380eb22d25bdcb768fc32fc21adc0e18b0b2e9a46a48d08a2f169658c47978f312dd62f4cb0f907723ae5bc46148c3b23be482ca1291e70c2e100462c82eb1d825e24185868118323d8c46050d78d8e435c8b686e3303e3f927b1cecd1ec53c3618a80a1057d45ce457849b115a4a5c6fb908311625bd4ad082eb0f823e8486a84cd0e1a497c976925b2d0a06d46d886b722e6401c0ef8ea31e1a38c41f490cf1bae3774327865b2df945b68b682c927521f047c3521b87c6) (ReplayFast.packedGroup 6 0x466e801902f0a3d5d3e7888ff3101558762638b03116e2d0c78688b1218a2ad4a1491e52dde2c3c58b8b2516762d3c7998bc9237e471c7768f1f10ce185c428887d10f232f4b1b8d0f115a338cb0e84c7160622dc5a18f0d1bda22c48628ab528524794b778b0f162e2c9459d8b4f1e662f24a1091bf238e3bb478f88670c2e214443e88792c6e343c61788ad19c6470c9c7889318b25dc4aa495772dda2c2ca598b4b1e622f4482f8beb2dd647348eb974f194e466c1e183112ab242ccb3b82eb0606024cbdf84fb2f9602dc75e519b97ba3cf45f28bfb2de230a461d91df24165444765919aae9f2ad4a1491e5237e5bbc5818b0f238e2d0c77688b1218a2c5c5928b3b169e3ccc78f8bc928425dc4aa495772dda2c2ca598b4b1e622f445f591cd20be5bac8eb946518b2131c65e8c2f19c63cf4b608bdd17ca5d3c5fd8ccf19a25bc41d38c2928de30ec8ed920b285654448cd561d916a32a47cc83c318b25dc4aa495772dda2c2cb0e8bdd2e9e2fc45f995cf1e7a1cf492a519ba572536496a91f9232641e48cd91a126aa5b12b60d5a104220f8c1889559057e22bcbee82eb1d8e1b1c7f984fb2d823efabe7d1d918765f3a92ac6b52add522e26990d4a76f552479293b7145d37b678688b10c2e219c427889310a221f443c8cbd1a1e22dc6718ded04da3064140828512462d0c45890c5156a50a48f296ef16062c3c58b8b2516762d3c7998bc92842185c62c836d199e46fc8e38eed1e3e219c61788ad098e522c14088ad050a52ec1368c19168622c48628ab528524794b778b03161e2c5c5928b3b169e3ccc5e4942106da333c8df91c71dda3c7c1e783df24aa329c1258253240a0ba4180957126d228bc7798f251b3e55dc6d896ed2ab62c2c16f94b318865de2a45cbdd1e7a2fa48e98bff1f5e5bac6138c3b23be522c26388ad29762f2430b8c59156a50a48f291bf2dde2c0c58791c71dda43145928b3b169e3ccc78f833107864964a7c97b9005a399c5178f252aee5bb4585974f19520d343ea9814a91722d4653938f3052522c7988d6f1ae62d2ca2694b316165bb4abb8ae52a923c9456880912fee28ba6f6cb431162431455a942923ca5bbc5818b0f162e2c9459d8b4f1e662f24a108f0d0c2e219c4278c59112622dc1b68ccf237e471c7768f1f10a221f443c8cbd1a1e30bc45695a119c65dc4aa495772dda2c2ca598b4b1e622f4482f8beb2dd647348eb8ded17ba2f948b997f901d63cf4aa495772dda2c2c5e48ab5285247948df96ef161e471c7768b2516762d3c7998f1f197a30bcba78bfb194e32a4b78834d1852514461d96c523be482c8d0951123363b2cbb492b8aff3367c5ee8be5156a50a48f291bf2dde2c0c58791c71dda43145928b3b169e3ccc78f8bc928422fac8e691d72ee2552462c88ad19c622bc56391ad2ff2329c654832f29f26034175517397922d0c5818f0d11625dc4aa495772dda2c2ca598b4b1e622f4467188b71a1e2c5c8628ab528524794b778b0f164a2cec5a78f33284237b45ee91bf238e3bb478f8beb239a417cb7591d7148631641b68ccf197a30bc4569173264e03acbf08a2f27ba5fc4b788c29258230ec65391df24160cbc198951129f23b2c95c929729b25f4c8ce92d4a2e72f245a18b031e1a22c443397712a9255dcb768b0b29662d2c7988bd119c622dc6878b17218a2ad4a1491e52dde2c3c5928b3b169e3ccca108ded17ba2f948df91c71dda3c7c5f591cd20be5bac8eb8c5906da333c65e8c2f115a22bc56391ad2ff2329c654832f066253e42639172b02b60548765255a9760cc41e1925929f24df279ec4c717e22fccae792870e7a1ac4ab7580d915e126c36397dd098e51947d08ff321aa133433192ed24be60326f6d77107c60c444578ac705d642cc049809524b2329cbaa4f0d85063c3445b8ded29d205dc45684c71e7a0f4447e83e101d6072cb9f96f71f6a06ec30b97af03865a5485396932836379c08c811b2ab623046d982329e7b22b478681772cbe0a0c6f688b70852219c2638f3d197a30bcad088af093649549f8838506ee08246678e41158e22bc55a942923ca46fcb778b03161e471c5a18eed115a597caa495772dda2c2cb468b4f1e663c7c5e4942117ba2fa48e68c5927ba290c671808901265ebc51796c52f965a4ca0d91a92c2a58c465396eb23ae4c54b0a88b52836514cb498ea9115e126c263870f0e1a5eb47f995b12b8a45d481695bb20561ad43588ec72212067c7508ead1d4640fc37295290e5a51d440987f10f6e3a6c42b5315ae4e5d448ca8b3916963cc45e893150d8e469298acb19284e41e48c9961f2de230a461d91df241650aca8891e72912331c66d91b11f723e4498a8fa921b246bc66b8cc51962536496a91f925e6608a720d29705d6420c3e08f8726ee1cb4387870d2bf25cecad88fbd1c824094b4285ad205e4b3a92ac8ad116e3c346f681770852219c263965f115e126c14194e924aa568445688b708520a0c78681771bda53a443384c71e7a39c458c88af2cbe31645ee8bc92a9255dcb768cbd16862c0c671808909f6024cbd796c52f963aa4067969328365854ac496552dfe514c45a8ca716963cc45e88be52a9a22bc24d84c72b421c3c3868ff3304a56c481d902d2b8a56ec76382bf20da1f048418539271a144c73d554dae4e)) (q (ReplayFast.packedGroup 6 0x5f4c1f080eb2a4d501e5e48b43163228bc79295772dda513cb2f96c52caa2d2c7988bd127ba290c55a942923ca46fcb778b0f238e3bb48e59401169e3ccca10980317ba2fa48e68b0b164258c4b7591d718b230bcad0940711262254b0f8bdd17922d0c58c8a2f1e4a55dcb7688ad2cbe5b14b2a8b4b1e622f445f28ab5285247948df96ef161e471c77691cb28022d3c799942117d247345858b212c625bac8eb84351bb65d2aa03cb432f862c646f68a2f1e4a55dcb7688ad116e3c34653978d289e597cb62965516963cc431086251fe6338c5818d0f1e422f2455a942923ca5bbc5879401169e3ccca10980317ba31648df91c71dda472cad0880f2972501cad486e3298a3ad49f88cbd1b023dfcaed95e32f7e3064aea969304da3d44b035637915e0f8407581cb2a4f5a54a0296f72bee1adc0e197bf244a514c08d81190c7a0684a93578d99c62c0c45b8f0d1a1e22b46f697c31e42600c26388672b4221449098e9911265e340ba81732f965efc7bf8fb71d6a1adcacf87cb19a232f4af1578d956a50a48f291bf2dde2c0c58791c716863bb45e491cb145e3c94abb96ed28022d3c799942117ba2fa48e68b1916162c84b1896eb23ae316461788ad2cbe5e3455a942923ca46fcb778b03161e471c5a18eed1792472c5178f252aee5bb4a008b4f1e6650845ee8be9239a2c645858b212c625bac8eb8c59098e10d44338c2f115a597c52196c527ba59545a58f3117a22f94b1b8bc916862c645178f252aee5bb4456965f2d8a59545a58f3117a22f949ee8a43156a50a48f291bf2dde2c0c58791c71dda472ca008b4f1e6650845f491cd16162c84b1896eb23ae31642638c2f1bae0f1c6ed961f158e5f4c47e83e101d65a54b7b81bb214e1adc76081a1033a556c4608db3240958deba5961f158e5f4c1e888fd07c203acb4a96f702724a5c0dd90a72dfa13ec35b81c303420674a9388c1006258dcb69578d94865b144578ac927ba59549938b4b2f1a587a790c36d199e32f4af1574b893631646178adb15ba4be4aa2816f02ce47649f3942b17f65bc46148c3b2e96306413682fb1ea2481411a82f52bfe417408781130f821cb40dd93f121064984161563784c23a826edc8ad078e316421a8c2f15b62b7497c8115022255140b58167037647649f38df728562fecb788c2918765d2c60c826d1bb632f4af1561f9792509c83c91932c3e5bc46148c3b23be482ca1595112912463465894d925aa47e48378bf117e62cb4597873d20895e864578ac9264e41ba75ac30305f6585a784c26d1d630bec1795803915a22dc6f684c710ce56841f1824b115e481418182fb0602585c37198030c4a1884ba795a91d61600e78688ad116e37b4125920505f60c0cb0b980307864134bde9621005a4c02c01cca7098e219cab8830105f20bfc1ef97c3086a343c5818ce310a2484c74c8e8f197a2204c0188831e12219c668932b29361f2c75a902b262e066c34b57bd8622084421a83c3209a5ef4b0a97a12c995f0e78688ad116e37b426388672b425f0c30b954b10a24e3c43c86610cb240ac760856b0d6e58dc21a821104963c849028091012a13ecc09903b2d8158deb1b809109f63efc81d86e51fe6497c74f84970a7e57f4289873b2e3158de7db80eb01e603dc4578ef32ea6486c17557879cea5bea790c3111f6e3c84bde561d9d964ae26f6cb03116e2d0c7868ded1162431455a942923ca5bbc5878b17164a2cec5a78f33179250848df91c71dda3c7c65e8d0f115a338cb0e826d18325e1c45688b716062d0c7868ded2c3a0a14be5826d1832131c45890c5156a50a48f296ef161e2c5c5928b3b169e3ccc5e49421237e471c7768f1f10ce185c428887d10f258dc6878c2f2b42338c8e1938f11263164c148f3d23a23ebcbb388ad0786185c433938f04da131c1f1824b2156588445792052cda4a6c18196171cf61b8c8cd576797ba2fa45ff96eb184e30ec8ef9767012242cc5178f25287e55dc0e996ed26e22c2c76094b30d022d2c8b28f3128de2f44c02543f915e2ad4a1491e5237e5bbc58791c71dda22c48628b17164a2cec5a78f331e3e2f24a1091d11f5e2fa45ff96eb184e30ec8ef8f252aee5bb458594b316963cc45e88be517f65bc4611920b186e544476592b929b2313462195d71fbe5514153943f09261b1c8675767956a50a48f291bf2dde2c3c8e38eed1162431458b8b2516762d3c7998f1f284247447d78be917fe5bac6138c3b23be22b4aa495772dda2c2ca598b4b1e622f445f28bfb2de2308c9058c372a223b2c95c94d9189a4b5462195d728de0a9c7e880bd158e5144bb3582991623c3462c91c3112622dc5818b432c3a09b460c8923218a2ad4a1491e52dde2c3c58b8b2516762d3c7998bc9284246fc8e38eed1e3e219c30b885110fa21e465e8d0f185e338c6538f3d23a23ebcc1488b710ce22c430b961d04da4e3c45684c72b420f8c12588af240a4a6c18183012c2e39ec37197432b525d3c6fd9380ae875884b36919ab0532f745f48bff2dd6309c61d91df30523cc45a594b316165bb4abb95491e4a0244517830105dd5e1e45a8ca91f320f0c8598fd7145e3c94abb96ed161652cc5a58f3117a25e1c1e1826d183230bcba1973123c15e1e5ee8c592f0d60166288be52a222fec7659805257142ce45683c32f71) (q (ReplayFast.packedGroup 6 0x4794b774f3396a23ccab76cae72dd95bf621b88b6a9ef39eca7b5145a28a22cab1ec7c90f9658f4a394ee19dc25bf2b21d44f2c854b7ead892deaa5b187ca9655e58e925792986cdfd261958feb1f88acab6f56dc45b56e787925b9a928d251116145f66fd917caf87072cab953839c064e0aa02d44f2809374619580ef07724e12879c6b521e54a6e309929aadeb12ecb7a50799aea1f047d855afab5256ba9bcc32f26f13d9e7b388b6a8af0d04a2b53eda7da22baa9bc26f2a6d4b5696a93d8ad9f03dcb6754e1a9c241e2893d12711695e0ea1091a12f0553263d894c8a84f509c83c5107916210b488357a398a230dcbd156c381da5b0ab82d42b18a25c12879c7b121e5366612f9204a517423c3d78770af8341b46c89100ada75b4c11c580b966e5a92b5fd6bf2ca95c5e715916a9c17382cb8b554984f23bd2be2c7af11853cc6438955ca32f465c798518ba40a462c17a513b8e1e1c347cf95b11d863fca7a0d08f0f1959262679146a5ff13548ba524fa006493c8025017965a2cbc80b92fea57b479c95e4f2d9f8646a2a70cb03284d571e8019146a45b09e4aac54c5ab624afa8dfc4fb252d5ee666b95cba36246bcae55199a91232c46638cc519b6335c8d89826aaf705dcb2f5063a0c6508a887d10d11aa443a793cf272dd94c861889320aaef55dcb7656f197fa5bc283fc57120fe398c3204ded9bda225c6f6981b2af6466445688b507865ee28ccc8ad2af622d41e188b71bda4df48cc91bf298a187c91651bf97922ad4a1491e5237e5bbc5818b0f238e28bc79295772dda2c2cb4691c9239637b435584c7116e55ec45688b507864df47eb8f99195230bc4588b17296643143088b51273e571c7998cbd06ee19f433d942128de538445797e307c646845ee8f2d2fde2fa479891d317fe2f44b758be523ae2fec8ec96f1185230ec905942523ce03acb24522d8d56131c45688b507864e7c1bc84f92bba4fcc9169083115e3d04be5913aa9c318449f951999bda22b4abd88b5078622dc9be85b12d0a22bc47e9199298a44ea8ccc8b71bda16c445783e317ba22b49938a2f1e4a5f8c564968517922ad4a1491e5237e5bbc5818b0f238e55dcb768b0b2d1a47248e586ab098e55ec45a83c326fa3f5c7cc8ca9050610a46178ce311622c5ca5990c50c2246845a8939f2b8e3cb47998cbd06ee19f433d8f3128425fbca378bd117d2474c5ff8be52dd62fec8eb96f123b230a461d920b284a479c62c959d2116485460c9437062a4f745219198a2771aac26388ad116a0f0c30f959d273e072c90a913b1fe2100c85354c58d56131c45a937d0c22571c32c9470ac9330bc6148c3b116a22b44579327159228bc1e18fd71f3232a4141842919c64f7462c959d2116485460c943723320c54521537b83963b0488281a103362302abdc8b71bda55ec214937b2c915b8eb718eceaa731f4cbc5564989f21aac2638871085256840bb98032c9213e435584c710e216c42db86a10d4622bc7608e5b11fa072c83696951d8e1a4ca9c8ecf1fe6497c8018ea3092214fab24c8070e1e1c34b24863f27e61a942b588af21063fcc47e934b22e94dee35584c710e218449bd94b50ad65312abdc6ab098e21c421488b10c224deca5a856b2989600e1419770a98b184414186c1304213e4aee8ecf1fe65dc4a62925f27e25cf49778fbea2534adc894537d865a606abdecb0323f241bc5f88bf32b9e1cf4a4a4f0d82ea5062b5fd819166d587690595112c393c8635f90da9bdb131c6f68867116e22b479088b507864134b5f88b7115a3c346f68f21116a41341e18f991952316455a942923ca46fcb778b03161e471c5a18eed1792472c26388671a1e338cbde944f121605d40b99301297653e4bdc8f7f2e7600b49be936926ea28bc17d8e7b04722f740a098031cb6491c31f8f2518322b1c58c8ea32aee46b459293132dda55ec7e18b4f2caa3ccc5a594211e6232f4a7057bd916e22b47868ded1e4222d48268f9919522ad4a1491e52dde2c0c5878b431792343cad097bd2cbe5f145ee95492aee5bb4585968d169e3ccca108be930165a1407980f729f23bcc17597c1163232f4945580b956a50a48f291bf2dde2c0c58791c716863bb45e491cb115a37b445b8f0d2cbe5524abb96ed16165a345a78f3328423c8445a97bd17ba2fa48e6904d1f3232a426388671a1e338caba96152d8a53e48d48fb70d6e600c58c8cbd30155afe45780eb03965f14a278173260253e49ba96bf1b31600e30b88510cb2190a790c8ad116e37b479083c3209a600c263944f121605cc98094f91efe4dd475a87d52b3d600ebe288af300600cc6e85803916e22b46f68f21209a5f144568ded116e597c24d8f21209a600cbe195a11bee5a1407980f7297653e47798ea7252e0bac84187c11f42131c4338f7f2e760bec75a8e7b25d61b8c77f902509ba1cb48f88f029bef37b445688b72cbe126c790904d0786131c43395a12c2a53e494b8fb7210637dc35b90071dfa3a747798ea705d61f04841849b098e219c7bf973b05f63ad47b78e7b25d61b8c7518f111c5255cabe2c0eb2f8a57da781d3f11e053c86790808920f93c8665397c3115a22dc7868ded098e219c6878b0319c63c84bc6944f2c6e22b445b8f0d10ce37b426397c319c62c0c6878ca71e425e34a03944f158e) (ReplayFast.packedGroup 6 0x22c445683c32ee25ec417580932f5e5f2c05b912506f25f348c081a328295586b63930511625584197833129f25f22ab0d6c70e9e0a1c3a89305115e3c4445888ad253654241e19771209a1b1c81784952ada3b44bd882eb01265ebca5d80b72302068c8768ff32ac15f263a8874f050e5ecebb897b2a37f2f94bce8c2f1162431458b8ab5285247945818b0f164a2cecbe3942117d22ffc6fb8c3b241646f48e291d723a65bac8ee95111d964ae4a6c92d523f2464cbad8fc3237e4c4c60c8fdf2f91399e37896bcad8f5b1c4578e671162600c6ed4e67ad8e540445856b99e725ae2addcf450c0e423ab63d7331bd9568e66795a2aeb72c5cbad88b0a37f09b445888ad1f865b1456d8add062a58d40b3816f217e1b1c9d2843725493cd6038916e9e473c8c79a52a7915e4a9c24991be9ebb22d405b8f5d2d8d3ad63408ee09f1719ec30985630c8148b69929200a2af1824867548582f658528cbc4d30a696066b529819232d51deb9994769eb71aac7604e0b9c12382aaa1d4f91f6955d607c9574aaaf551c5f45541989e508aa72c4c70d56396a8dfce3122a9462e26386ab29695cfe8d496be9c9f184495a86489e573cac78c54efa8b218fa798d3e702a23b82966d4f922ed592e216964aafdb5fb49664e239c463a8a9c0d4b32e8948362fe85ff1185451e26284d1228d5cd630d86ab2e69375e78d91aca8ef51dc18080891efd4bfe5ff96eead730becb6a5477a8ee513c45b8ded115a05dc0bf817d1162131cb5c8ddb25fe22bc0758dd70686488ca7c8ea526d204f49b8920c9baf22b46f6947702ee22c445b96b91bb622bc075944f25fe05f42058dd72f7e3c1e9188f131d4a4da474f813d26e23a2a906ced31fe6483474f56b981225ae2a3bd477112e131c43888b71e0e22c46f6938130061eeca3b95a1115a3cc41a1832d068a53e494b9083039622bc24d8f8709aa133ca7787f10ffe57e47f990371ca63f642b5924f204a393c31f872d0a161dec7f44f319e0e131c45b88b128ee22b44248f3111fa03acb9f4f31a8ee37b445b938130063c1c45888492b4222b4798827905f653a420a829b082245ecbe596ff23153cc67cf88af1bae3c4426387bb115a3cc414191bf29ca5efa8dfc8af09361eec94b82eb21063e84267878b237d539675480f328365394aa0945aa37f40943965811851a0a3ca7c98109e0f37b4c019477112e22b443884d70f762124420938f1e0e1bbc3c8878c9e0f131c26b90031e0e1eec9b58491210646fca214e2da3f64804a93ccb3198a33748d88fb91e56549c78c5381a8ee225c4569381300622dc1f194772b4237b4716936f10922104aab886326de0f8c45786c72a8613ec04994f929764e3c2638e0b1e8a3d6c215941b2c2a514c320867d256a521437287da9eb7131c26b88631eb6455c76892b522721b94aae945b0ee248b43e08f8aaa870f8c45786c72a92550aaabc8b12aae13ec04994f92976506ca2984c72b3e3ad443188af2aba126cadd924eaaaf22c4215884925fe218c1f188af079e0f7cad092972aae552484181c52aba399c3718f112db21adc0da80f301ee3d2485482ed05d6556c3e08de329ca410498f56d9898e218c74596d91cb640bc7054eb58d6e3ad29c0d22d05f64e02820ced1231d3bf6457870d1fe61c8477e53d181d64f42be4cbe917fe5bac8ec97c8a8ef22b4a3b80332b4237b4820887128f222c4bcb85b124f222ba820c8ad28ee00cc6f6830101120704820828d051e0bbca5d8e13294255d4896908311621274051954ea8ef56846f694771bae1aac263861f28e2567c7458ec1283a39949078ece9ccb21ec431880d0d4a205c40987cf1cca4a2c7b64eb5a10606eaae6d0532b9951de45b8ded115a51dc6f688ad10c63e7c45b84c72b420f8c1258251115e48149168eb52ae21b8c3c794b91e221c3c89d880d2b661ad435888131ed951de6eb9477116205dc7cf842b098e56846d996851e2222bc47e8fb5039613ec0dd910120da1adc6c8913b2502203c1e48817098e5c44b6997e50a8615246e58f6d25fa3874ad94db38f76131c403880d0e1a1c3c89d8817102656cc358887710f63db484793970f5e3fa489e82fb250e48126ebc70d2a75578e31385650af658e2aedc6112bb93606bce96f12b9e464cba5d4952cdd376e24d86c72a9d5f265f296ef2f3a30ecbe4575b96064314bad561f9966331466e91b11f723c8c79a9527aed646bc66b8cd91f325f4e6539202a80f47e496a53c19bee4f02894d129116958de61e8c50b04f335cc1355cd8aae44f2b30ccdb04d646d2bf6cb1911625fb4b3095ccaf1b38347039480af3f5e7c56d5625ac4a335a77ec57f2ad947c6667947319a14efe56d971f15b95e8e61197a2a9973c5ca658cc71f32336c8f693be9c5b22dc1a2834329f23c7aaa1c8712a86131caab8fe50dc622bc94d96f51e22542481784951c5a394cb704f1f86223eaaaabc303270253c2733ceb51cce4e061229204a6df0a349b74f73916618dc7b9533991660c1c99c546d9ac6357ca3654e79ace358ca734e039c0637ec9c0564182fa358cb204dff9bfe3814aab52498d5a4922973ce050c564b9a8e4d1c91e3d3bb67768f1ea39747248e551d79dda472a791cf911e453cae7c88f2aadd75bac8eb4df7add630a2b77d6eb184d3b5e76b96eea3cb)))) (q (q (ReplayFast.packedGroup 6 0x573c5f4873d28424d04b18cb371e653d769188e9ca17319f482454b38d3e1a744034e4f9c1215c472752d18ea255a2bd9cf252f6559863a8874f1d9e3afab63c6c12e5541ce45690732d8e598414892d1098e28bc62c8b431162431458b8ab5285247945818b0f164a2cecbe39327276e46acbda8b0b29665d14aa391bd238a472445b83e317ba2fa48e68b2107ae338c85c861710ce1d2c3a888471d7e30bc5e4870f1fe63d74c018bd12c6253f42b58f8b231a290c5f296eb159232f48158ca727ba59f4bde867d2de2309496a97ef1bee30f4a6c93bd23be482ca1595112912331c8f6961ea0e7598462c8b431162431458b8ab5285247945818b0f164a2cecbe388ad2d8e4c9c9db91ab2f6a2c2ca5997452a8e46f48e291c9116e0f8c5ee8be9239a2c841eb8ce32172343ca80861710ce0a1c617977120e62f245e8963117ca5bacb3d8a2f2d8a595c9c7975b23264ae4653961d159253f424d86c7237e13dc9ca97eea0e75b1c1eb88b12a025dc461788670c2e343c62c8b43218a2c5c55a942923ca2c0c5878b2516765f1c4569327276e46acbda8b0b29665d14aa391bd238a47241f18bdd17d2473467180eb116a32a48398f99078604e4a4996c5098e5d6c7708bd30cfa19ec82f8be52fde5bac65e9358acc322dc45896c707ae37b4a80947705063d7295cccbd2de237dc61d91df241650aca8892b92912536466392d523da59848fc4ebf908e201ab2ccd6b1ad235b4991582397fe5baa85cc8ad2172608cb639659116222dc148977125a222d41f183d710961d443a78843108e3afc45a8871271e131c04a809309f6488cbd78ea92c823fcc74f945328b65c9c4078e171c3a40ac3589003233619fca2187af0f7e4ffa75fc2eb0f823afc20480eb1e0d3afe263929722d2420c35b8ebf1d163b047f98e9f205e19fc33c880f1c3a510c2a493feacb3596445b90b930465b1c8c6c42910e20cb414883e107a223f445680eb0786413442584c7231a3c14175830b2d961034789802d26d204d4adc518d812a53e47899180acb3608c85c88b705225b1c7aec3e107a222b40758f5d1e0a0bac1859658b04742e445b82833045385635b956eb0475b1ca3b83e107a222b4075982328ee3d74b6358239e0a0bac1859659916a0f0c19696cb22520bfc8a4c1c322913d7645688b507860cb447e80eb1eba5ebabd1cca723b250ac45a8bd120be2f94bd196ef2f3a30ec5f88bf32b9e31441359511236a59629e0ce69280d5f8e27d96b6a80f4314b3750b9a1722d0c45696c7264e2ad4a1494070e9e1d447888ac915a25ed44588b1723ca2c4459295d92f8e2c0c58594b32e8a551c86291bd238e47243a58c2f050e343c62c93b72fc65d6c5e9905f17d64734b7588b707c60f5c5ee8ce317ca4f045a188ad2d8e4c9c55a9429280e1d3c3a88f1115922b44bda8b03161652ccba293b72fc65d6c5e988b707c62f745f283d719c622c458b91e516222c94aec97c72a8e417c8de91c723922fac8e696eb218a1d2c61782871a1e3164c118893112a501c5a188ad2d8e4c9c55a94290e9e1d447888ac915a25ed45818b0b29665d149db97e32eb62f4c85c88b707c62f745f283d719c622c458b91e516222c94aec97c72a8e417c8de91c723922fac8e696eb0c2e43143a58c2f050e25ac6878c5901d65dc41e18a43292628bcb3e84c727ba5bc46fb8c3b23be482ca888ecb1c2a47e496a94d91e2e46346598bc92779608e6539771148659ec517967d2de237dc61d91df241650aca889489231a32c4a6c982325a94f065e4961d2326329cb7893c0ac3b31645a188ad264e2ad4bb883c31486524c517967d30465bc461292d51bee30f4a6c91df2c3938565f995cf2ff6385479853bda33e4ef285cd4070e9e1d44788874b185e0a1c45b90739592343c5a188ad2d8e4c9c55a942915a25ed44588b1723ca2c4459295d92f8e2c0c58594b32e8a551c8de91c723920f8c5ee8be9239a0f5c67188b51952431462c83c32ee2524cb62967d2eb62f4c82f8be52dd65bc46fb8c3b23be482ca159511291241caa03c8b12a02185c433932d1bd950b679490c52cdd59865f88bf32b9e5984a1653c1997a37dc61d91df241650949e09511199e334499592b9074e53649f39406af930544a5e4f31a71e3cc2a49c8ad01d6524abd9d1ab2f695e66bcc88acab7349c4a2c95b8a60b1adc263863ea4cb13ec7df56c7ad8e22daab0c36d199d5b1eb63956111621d44457874f24ca4c14b9988972fba424a848ce071fbd53f6a7e93eeaac35584b63973311624c1445797dd0ea21d3c4238f1121215e8e65396ef18764774a1597a2aac322bcb6393052ac25ecc4978bc919c6329c3a582871a1e2d0c55a9429158e2b4458b88b123ca5f24bb880892d8a28bcb2b96ed162259545868b252e8a42e4be39421218a5d52bd9cbc92ac2329c45a96c70e9630bc62c874f050e1d446878b43260a2ad4a148ac715a222bc58b88b123ca46f4456977114861b1c78d91ad2dda2c4459291c72bb2475cbe394212e663c44bd98ce3011213ecbd796c51d5232f4b2a93ef2e8a12545e88e53272a417c5f591cd2dd65ec47888ff32e9e4754ad49620af632f747f997ef17ca3c3c9ac848327955586b63874f050e1d4498288b12ac20cbc19894f92f655586ab096c70e961d3c1438751260a) (q (ReplayFast.packedGroup 6 0xf341ed969aadab22b440c96772a2e5332964d2c91d52338c3a588b3050e3bd4a7c96d52a2622dab6ac2870e9622ccb6a92c12fe21d543ab8f1125923bd404b8ea929f20bec17a87c1261a338cad483ab077a48cc45693f10ad222dc77395130bee17cc415849b0e5a48ac73c8e8121fd4c360f88dfd1056126c98690df0936151429e87832b9208f286fd2df24554c36377872d0e7a08f2964c7550eae338c3a588b3050e3a7c96483bd1dea22b404b930ca5934b0443287550eae3a7c24a8f112fe2338c3a588b305f645cc45882871dea024c17a92c9012e437c45680f92b5622dcaa891591d4a59b470c9491046a4a0c0f88e9d2602506c3e08ce328a65acc6cd903f1cee0ecc1228f94ab575b5496087550eae3c4474f82870e9622cc77a809705f60bd43e084952b5615c491584831fe63c3aad5cce3050e1d2c45982fb05ea1f0477a809725822194b6a87550eae3a7c24a8f112fe256acb368483046a4a0c7f0914d0fde48ac45b8e571cc25fe2ad5c7550eae3c4474f82870e9622cc77a8097092a3fcc78751598e1e3c3abfcd7e122a948ae8018ea3099e14f286fc8190ae61acca8b84850bc24d3c2a184c10a415fc63aa87572fe222bc788874b050e25b496088b303fa338c1db82fb1dea025404982f521be1f0491582fb1bfa5fe470c9158a4573de47548e9d24564fc4ad5966d241d56ae45b91e12d7a20ac24d88010e5a59a4ad892df253a56aca2a905cafe31d2c1438ce3076e22ccbf88ef4a583338c3a588b3050e22d41db8ef52582338c9788fff10020a1c3a588b31dea22d417d97f91ef23aa491594f927e25af4a8988b6a58322bcbf088b6aff35fe467152f1850e338c3a588b31dea22d417d83b70eae1d54ad886212fe222bc9789158afe3338cbf088b6a2b33fcca054fff8e9622cc45a8ce3050e3bd417d80950126437c0fe83b712da56acb0c8ffeaff3502c978d66d288d5b563a588b305f60a1cb6a518d8c3e21944294f81acda08dabf0c1052aa24e12c06c865271d3d3601f8f4ca0cb22bc0e99064a2e71e148b9529d915a1acca1a522b81260254a7c90df245545ce8b988af0e9622cc143929d1de9528619594a0a2e7338c3ab91731ef21d5445b980d2fc23e042bf8f52afc322b46e89509116960363a588b3050e45cc7bc87570eaa22dc4b6980d2fc2338caa883d72f5e3e048c6857b25e20ef4456518d8f82338c1eb809109ae025c082918d19c60f5caa897f92f5d4636801853b0a7a1274ad3918d22b2124495a57e185f60bd2c06c74b11660a1c77a57f9ab525fe46715599a4423a84acc8f4caed3054c0ae8ee6aff30ef445683b72a2d5fde26090ccb02b4c040d951738e9622cc14391730eaa1d2c459828719c622dc3ab87c1302a56843fe83112fed45ce17d82f4afef338c7528dfd26ee40f445788ad020a3bd41de95510765605618896dd8e1e5b72a89c1f12a255d0eba188b6a5730c6495c5779a13235ec77453559202445a92ac20f22f14cfe99f95769d7b22b42ce9562aa2f22d42b988651cf944c689884c92a2d547ea8f8e9cacef15cc43290fcacd30edcb3451e1841a45e273ace751cfe1cb2ba1c2072b5960167d98c50a87f5ed48709576af2b2b1c45788ad15664384bca55bfab7e457272ece611cba3b9aa41c8b70856520a8a9c6b322a542ce4598305083607f489950ab8552310abb3cf5f213235ec9ad559583de565279ecdb32e8960a68f39198ae33313ca6c54638c3e518aa30c8af24423a840639460ad8339fc398503b8ae63a3299cd2292671586e45a83b92c3622d2c09c61f0d5241aa971d28925c63a8a6e5c6b7038214626c7cd951b1e0b12bd8c8af01d65ec299fd1b9115e2b24568933eafcb2c2ca008b272bb1578635995e0ada713ec17554499de651226c3cd851b0e0baa722cff31c895c4618882112bd136ce79291b915a25ed458691912d7d56ce45b820f067e56da89dc8af2132529c910528b999e334499583a728dd3b869cb956aa68754bc188826d05260bd2c0cd1953031509e58c9426a21f443c456544d95b62b74a2688ad21c222bc9a18ee0a41f0beca234fc782aa00fc7e34e65a9f24c04afb565d915a3d44914965cacfb07349809296a12f425cb3e54cb997a532c45b5471877a4ed2a50c3b927695f4e83d93452fa63362931d263077a0eca709c311007e01147799436a4f3218c42750899162034484452738d8649ca8c6d08323195e5e4278855289e4bd2820c07120d95b667c6884ea82b0a048a057cd80e6573a892cfaf23b15f2e40e94c8ae9f081c12b8254af63563484c5755898a1922957c1c7255d3cc6a6690fc9d8310ccb4b4f078a7a253429b547d916e0344a3e57af820a0eca770c15b1d4158766e3961c9e87075c7a1549390323f828dfc3a307422302b0ecdbb22414ae687482f2ae0b2f4482f8beb2dde473461d96eb23be5c129e3c199278d587e7508f37007e09529a2c8b7197a3e649a2567da296230a8e7c109239d463676885e51dd14cfe99f8f8b9dd65ed2af8c8b7085257c2a6bd4d7199d53f645b84291c6d4d0624e80470a69573e458842b01a241b2a06c8b108565032a58d4b12e894cfe8d597b5267e5bb2772c6c11dc951b645b842928d9466661792d524165364a119198a39f040474e573f96062c2cb9f51d397ba474c8e78bf117e6) (ReplayFast.packedGroup 6 0x503272cd3fb0c795f566fd8571116958e62b285792c713af675e88aca4e7290cb5592732d8959262619648aa430f9c76c5769aed2563446081611dcd37a630f8de89beb1274ad085e71dd143fe87a895321fd37262b985e09afb2c0cc0c4d93915e60946c992209bd3225c04980951bf622d48d29223116d442e9118d852b9d48f6ac694bc9bf702546fd809324b222daacdd6fd2b355b5eb149010a7d35684ac356bb915a0f0cb5d50bdacc642f4a4a56bb915a48bc9148f51006249c2a87d50f115d4fb624e849b27d95346a6888aea4ab492445854d182aa49c46bc8fbaaa7b105c7a557839e665e0a6d0c3b7276550ee05a943aa58b4b147d14dfb8c3e06bc0d88dfb0d56368445981fd112e54f4abf8093012a14149f988af29a206bc2d38ecf115a3aac92a94f8a9a3534445896bb1eba22dab5dc8b305f607f4b5d922527d24284a2984c92dad604e90b841721bd36869f988af035e06c46fd88b303fa225ca9e957f012602546d08631116607f435584bb24aa22b49249813116248f49cf8355244936867ae88b69b4b36946d09824ad934674b644da39b5a368cc12546bacda172c8764f4d915e05547a65255816e3e2445b50d783fa427a937c8b304da49bab80c3b72e660ecab24c5430f2a59226fdcdfb035e5c0405b90d7116d5c06b80925529f1435e7c490d6a4ab0a0c92a88b69bf74fcc4568505098e06bc0d888af035602546fd88ad249251ac8854dfba9f23aac92495fb0c3e40f46fd90f1116d442e91288b0a1e34fbc74f917321e15c060498095036206bc30f97012b3a225c8858e9d1bd2576c4585701912e16e42db93ef10ce213a6f4d22521af4fcc457510ba09a22da72acded223d429645880d121495aee05a96baa867131ca1956ab959222bc51793dd2d55388e19e90d8a9975444a6c8ecb29955746ae88e229ca3394472a50bf95ba2b6c5968b2f2d0e1a4c85f4e2f842222da72ace550c8938f671e85391c5e3a8abe6d7cd11614ce699c9112a60f4c1c45b52ada55a442ab47d6912f394c565f2979d262a2fca9c6d68727195d9e91494bca39f22bc45b80d107ae56cc03691cf2ecd5cde21a9418a2b722dc1e583952235390e4598c1b1f665c12724ce491c86407a772c7bb1dc945060f991409e9710a47a54dd9905622dc457820f1ead431e45b832b0762446ab02c07321115e26a8c874f0ea256c43108ea520794e36862949511623ab4b318ea0a28f4ad47a291471d456096457909911be3dda9ddd33327765132a68c62929a13b7e789840caf3322b40759798a29721c433f87a50fce452a7e4cfc91d5a3b7aaa6c3151e1139c643384c70c8537c66da8de71be22302967c209059e0b0a979d629018e3a82798c8ad116a15cc40c9475210a3cc286cc3bd27655a9e58188b1162e4314b534fa984e2213a93cc74f24f1469643290dea5b3208441392d89d370ef4a6e5475916a15cc40c8e7caa53485c431935704f222ca884d0830d8e4402787c48d1e1d5eb66b793e6aa9f06ccafb954e9f031cac39b8f0f04be3e02aa7d0832a9e22c281dd03b11694c56bce8d810e7a2fc2720d4d91f663132af2c70d2bc95d1e3a59746a16b3b4406890b4a0731d4481c5079893a41e439553c3915e0f5c9e1519dacda14827ffc3131db1443e45680bd02a2443a978d3ef2a454d6e45b90830d824264bbc90a726b5515645b8211240d53760779384ae5b3c94b9653c9a792537445657f986060bd2ab3cef32acd3e56ab88e77a50608d270cc8b31c0e38347a2874b2285456635b86ab03694dee9bd88b09daf3b5c56d91e528522ad4559890715b956ae45b8437110136ce45982750eb15666acc88aca80737eca0152d18c524b427b9c63b1ee53d767798f5caad318a4ab44e459d9e391278acf151b653cf678a8f3c9c9f38447274efd8e3e3bf283fd07f11694fce30f93f2acef59dc45a5153a2a622b27e3cfc7115d576e36095daaf1b383cbc65075877a41d2a73cd5f29cd57261a2817b2835437e429896d109d5f2e35c97caa0e75684839536f86864dbab20cd5f2c81460e9b691829dbf3b7c621543fa87e4cfa73cc2fb24394c360bb96feaa2735b46b4944c9adf35cc6b7944cadab16848214de5915e03ac9e2539da1061b048364f57ab4222dc21a8f56afe34c04969551f916e10d47e952c19ea25992888d11111593fb694181f11fda22ca75ec6ad1d79589e6cf9626a2e73b1c84451058ae656c4359959eac1b217cb0657958ade3b9ab96d72d2f2958a684c97792c51580e0f79602a7e7225c9f9572999ae343cb9450259f0e133c812511b916e447c47f911a9b27365c6c99104a5934b248b9874b050e22bc67183bd11663bd4bf088b69dbf31149928edea2e71d543ab9173258222b48428e9f090a4a728b9c74b050e25b496088b305f63bd417a91730c5e225c4598ea929f207c4049809519c6219442982b92a3d45ce3a588b319c60a1c77a92c9115e1d5c3aa9173210a22b41de97e1116d45ce3a588b319c60a1c77a917311624b24457875512da4b046fe97f12b6221942b5939d02ee214c3f98de50d6622b41de97e1116d379687e8e7d115e4a24a6683bd2fc222da9ced18f1da215ac43288b319c63bd475494f903e222bc0e5810505f606ec35b8ec3251213249ce91511bca37c4b6a83bd2dfe22bc11a81132132))) (q (ReplayFast.packedGroup 6 0x527c83397311832568a70fd249115a225c68786c1271222bc9d085352796127470f8fbb02a20554b98872117ba474c3898be917e62ffcb7591d928564af4a44951118a230ecaed96a12dde16dc79457839bf622d475e9559116e0244aa880950126488c62c8df5112e18a4bc18211062255e445988632386404c6ff93e110f221f496882bf0d5e4a04bb357838a0a06c46fd88b5194e3af4aac88b7197a022451793f30122554404a809324463c9499f8a432d562c349248ab5159222bc45693272efa5afc8dc91e5237a2c448e3968d1e6647245e494211bea225c6878ce30d824e249ee8629185e069c5ee91d3261259cc94093cb2f062fa492488971a1e4f7431484d32d4a2f44721905f17ca404c6ff96eb26b221e4ab48bf117e61a9c3579286af0755ac2a385492c1a214c7c190cb0d5e5324bc155318d8218a4a9f85390a9258347c18852aa5f22bc1f18f4d20ce3d44a97953107023b1c9a055e3a7122f74b398ff317ca4f2caf198089e534fbc60d56a5915e22b49938ab51592431482c96a50cd22c5c79457679d8e3b827adc61f1eb559ce7049672af075cfc7999421218a2c0c4598fb3115a4c9c55a8c1b2dfa30bcbc18e43162e606432c8a430c8a01d404f94532ece0b12bd1c06d244143b635088069f4720647d15559aab24fcc4575075915a467483a90eca92f525ca0c53e1a7c2579abc1cb032e7e5e0a9a0d341252537d61368283050e37d44595559812a37ec45a81b1035e556443197a305063bcc1438df524495e8ebd195591bf622d40d78ebd10c6495445683110362069c17a82f905fe59946fd88b52f463af4aac8311112e218c31488b704220f8caf395bf059257a46d38fd0accb22c491294f92c165054105822f04625994889922105ba57a4219958c9beb225c8e1522591624894a2986ab0c3e131c31f4da79b9a587aaacd7a3062222cc1369558a7db03140a89824a4ab5e8c8759254af4737ec45a81af0356024c04888972f46428c92493ed1bf65e8ca7c8897116a492445895b321455e8e6fd88b50a0a06bc0488897036206ac45697a31b4e568441089691056209c6fa88b70e664c1c45b88b50c3e2194af3913b26b640fc8535307a9f2376498388b127c25edcaf34da7af4622b40d781b11b4e18a499b8e9b1d5244e43558ff30976516a99bc0911b4e1b0428281af1bf618a445b97a3112e06c40d593770e561cd424e8ee907ae201c81f94f91f1e3aac45993371d9d5edeb0694429d371c3404886c1261214149c48629116e37ec45a8897012a3af4a7c8ef31d365efc7c7820f250622cc43195e725ca5edc24893ad21ea1fd4aed57b79166218c36088972a7e510c29a916d0a92134cab497b70a2614349ff87ab203d40fe45a913928a66034432903f2e553e3e04980951f0a53e26d3c8b72f4622b46fd88b50a0a06bc0488089112e06c40d581a71162369c84484351d8e3e3c89d96b30e564bec9d3849d0d4616dcad48f77244235b48bf9596ac170254a7c8ef32c05565e7f9872b1bfe565a6b6ceb31ae635b4459826d05f607dcb0590a10992485c3558e5b0c7e400ca29919d2221369e458806d20da5bf4216918ca023404445888ad112e4884a5e8da71d4200c488990750d4216c47bb849d1c724984922906cad671c343878f8d035606bc8088897012206c428281a72112429c7638f8f2d660a04a1c9595116658a487885b72b5d5ace386870f1f1a06bc6fd88b529f23aa47c48ff328a61aac43284bb0c7d5e8e6fd88b5112e02245178f25237247940488a4327ba3b24a1f8b112d8a2c34b4688ad237a471c049809517ba3af40d881af035614140d388b7197a034406380cd11fa22c458b974d29f23bcc31486c116423ccc755820f23923d7474d8f852506338c4598c1910c6579c7ff92e51792474c7d797a32d661fb476a57a3945e3c948dc91e514864f74764943f16225b14586968d2e9a3ccca108c591162225c4568c2f116a52f40ab815502a65cc4a1b830b2d4e5e8c687840d1bc623046f791112e6a59b435584c71c8a4b447014ed58fd65caa7c2c1f11eb94fb645888b7086a525c9f68ec71f0a473a6c8c03f02aa053aa06c8b101a25de4a0695cf1b224bca75ec61f01221eec6fd88b5112e3af44588ed5116e03446f481b1035e06ac0d397d51d664d9c6fd88b51d7a3b5445b81af03561d2c14388b32e360bec15d82f4a6cf4d9c7638f8f2a524bd46c8962907ae428c45695af24421a847dd849d1f0d56be45695af1b563a84886c03102aa444a6d5cda71b564432a94c84d2a52215ab8dc8972b9e4692beac089012237ec45a88971d7a22c476a88b72faa06c40d781ab0a0a069cb8d929120061a8434d8f2f0f76225c0688ec71e0e12742488ee91f763d7c75195af21463abc7e2926d115a35fcb36919d21c645ac26482b52c153cbeae791a4a6cf22c406895cf20da5bf442652fb81a212746fa8f5f100d3b569f988aea5274a4c45754639c9a453275ecdfb116a21fc44b8ebd0b6e16e47bc94629d7b225caed56398eaa225ca3c55d18d5655a2949c3e31dd15f5645b97d51bd237ec45a81b10a0a02443dd849b0d863e3c94984d50b62574444b90930c5e58e2ae8c5b10d863844706882b2ba24e14ad483bd1d795f5645b97d5115e37ec45a81af0356225c355861f10ca4694c0686450d1e) (q (ReplayFast.packedGroup 6 0x37ec45a8897214622b40d388af202a5de40aa80d11b3a3eec45894f91de650646bc86291d560bd476391132b52412c767917f05f622ca80acebd116e02245178f25237247948de93dd14863b24a1f8b11238e5564aa88dfb116a024c04a9223112e428cb628b0d2d1a2ad456488ad115e4c9cbbe96bf1e6647240d581b11a1e31643df87b7127a1f040d78505202a0a1cb505015916e22d444b90a3115a419c45793dd148632f465382bf059257a4a1b8ec71ea257547509121116640547598ed101a214fc7ba88b10a8e400c94786291cc64c2c8659020ad573af445b8089145e32f4aac8c2f1bf6329c45a81b1035e06ac2828e071d5e316404a8093012255449118a431a1e225cb5588b7012a024c75e80912ab21f040d781ab0a0a1b0c2a196b7093622c429f84351d8e525ab55d6ab267e3c948dc8e0f1c1a41845218ec9287e2c3456488af112e22dcad083e306fe0dec7d18bdd115a2ad449e93272efa5afc9a586a10d8243c4403533fa67e5acc79291b923ca383c706906114863b24a1f8b11161a5a3456488af237a471c2a18eaf0f82428c49e87b70f7e22b455a93272efa5afc79991c9202a5adc8b9853ea02b22bc85188ad264e2ad45648ce3185e1a8435d86c120964ffc4589695202a4f140688d7d2c522f240aa95472e0a08249608c18a697150cb5b934b0a7d4cfe66791b506e65de2b59c8af1ae6419c06388ad24925b5aa07cadb15ba181430588c2aab34fccaac527b9056543a9ddd5d327754b0613692c0ace7381cb395559aab24fc4457927b116e5544a0783bd29b9503e45b95512b6e22c492488aca4f7556493d8e6d281e5acc45b933f0122503caac927b1cda225c6fd88b5115e06c40d59011116e06bc92488ad0c52556473688972b423a6c40394b31f1e3b3c7c48e3328b5404680886c10c5222bc2698e392ad6127438c87250a8e1524774978b219642d2808cecf2bb55ace45986ab25a1503e28281af1d7a22dc044933f24f60a1caac8e6d0122225c6fd88b5115e4fc40d881ab034e22c4a07843501a245748518f572d66201c9d386a30b6e16e476795a927de35b4808527b8a0a06bc45b8089267e225c6fd88b5115e55649f881b10356069c93d960b267e55649f888af116e225c93d8093012a489444b95a11d36201cb818629012255646fd88b50a0a1bb4c0696c6ae075bd47675225a2ba033474e8eab2dea3b3caed560b91624224068806d22ba428c7ab88ad2d66201c9d386a10d4656a4930849d1f764884b058d6d10c6489274dd5a10a0a024492488ad0d82556438c8e9b0a6a3aa4b814da3915e0c441f18da31e9a50da99fcac91dae46f475e88b7011228bc792933f1622471c4579559185e37ec65388b5036206bc0d58505112e2f246c286291792225c6718ac91dae46f475e88b7011228bc792933f1622471c65e88af2ab230bc6fd8ca7116a141404a80930122488c52192731a1e4f7492486c1161a22b455a968d264e472cbbe96bf1e665084876871b0e221c6462c8bdd23a62fcc29a8be917fe134cb5296eb17a2578a876cbc915923b5c75e88b7011228bc792933f162214143148897012249cc586968d24922ad445788ad264e5df4b5f8093012a488c65e95591bf6329c45a81b1035643b4799942115923b5c8de8f25267e2c448e391cb249222b43608629112e1414a978bdd23a64c249408be91dc2225c94086c126121c5438b978b102e54c2770cbf317fe5bac77097830e4a510ca98960d0d5e213c73695689dc32fcc28286c127124924456952f2ce64f2c44b928126122f749ee8d0f1486338c617978b102e31649ac8be517a25a94770887920b143b645991c30e9e1aac9684d8591622c6486994012d2a422452191cb1d8e36149ee96ab2caa3ccca1080952446343c85188ad156a4c9c6be8bd117d6417c8e696eb21da2f745f293a118b243c29d0c06d1a1e3b1c6718cbd2742225c45b88af01a2343c21a8ce30d42201cad08c592f094e8693093a10a761c5c2a18bf3279631649ac50ed8e521c6c39390ed0a695e0e26987250a6955666fd88b52ab2225cbc18407050e5a82bc1c1ab0362556445b93f32f0622c445781af1d7a42246c28d75112e02245178f25237247948de933f1622471ca008b1921a6290cb5596551e6647249ee806d01a210d4b4a8ac9185e37ec65388b50a0a02548858d0f1b9a2f748518f8d116e22c445790891b0a35d42828c5921e13e364568ab5264e35f45e48c592a8e2f745f491cd17a2417cb758be5112e338c45788b7211222c403680d1086a5a5465e8c2f2f0a56841b68807199e16e47218dff1f1943c644b8ce31e4a46e48f291bd267e2c448e394011e66472445b88af21a64f745218ac921461c3438788ad156a4c9c6be8bc91f1b3e3445b88af211222c403680d1086a5a5465e942117a22fac82f91cd2dd62f94bc2836d199e390cb9a90f0af0b32f4b1497791b7a5754bc24dcd915e22dc10883e3274644846e696289aeb54946ba8f5eaf073af445b8089145e3c948dc91e527e64cfc588809114865aac586968d2ab255449248ab5159222bc45693272efa5afc7998bc9284246f48e391c91bf622d46fa8897012a024c9118d0f19c61b049ee8cbd185e329c0d881ab0a0a3164bc18e1f1d8e134cb528bd117d6417c8e696eb2bc60c441f18f4d2af2) (ReplayFast.packedGroup 6 0x420419683c3209a3c4c76f84c726c2104c9ca94f905d636fc8ac830b062618fc7b7958d2cda5162840c2870e961d3c4b5884710963a6c7c790811c461d447f994b927ba2f246538c59185e2b244579327156a5b9458b88b1168659ec9e08f27276e46b47e1974d2e8a2f4c83b94c1285247945888b252bb23cccaa3905f1bee30ec9059511291246f48e391c9239a5bac8ef942b116a28bc521842919c62c0c9c790c520de4b54a6c8cb1199247b465e98292a4e333c66883a720de316461793e728de4ef49008bdd23f64d0c60c5395819a4602711d08127de3e3c74d88431096211c4b587510e9e0a1c45b80f91162388c19e80f90d8e22bc1de93849c47388cb728497067a03e4458902f272a4b2c1dc8dd1076622bc7f9938b098e4a54ad090731e22500c3e0911325063c3c907936d1d465b04b2752cba05e125c19e80f9116a0ef41d994dd1fe64e2cad088af2ada1efc3db91131e22500cb0092cb05f20bfc8058813102e18140b588c31d765f22840d3ef1d36210c425884712d61d443a78287210203e49868fef22c222dcaba83b926bd55d60bb842d292e0cf424b9575205e03e4abd88b5077a43641d9882b1fe63c44a01940b2c025ccc7878813102e4a0c14c84c7273656cc181851505ea444c11b8e7125da38fcb79508182ee4fbc7528e9b1096211c3a5896b0ea21d3c1439081205e125c7f994b9115e03ac9e88fb50d6e024c73884c70c7e514c6ec88af01d6072c7528da3116d376645b92232b9253e46ec8ebf1c2e372c8b58303251e444c6e2872eab67131c81196c120063a8c28e86b121b55b0681396c0a6bf05dc2169497067a03e49af841307660f4c1e596e8a017402ca2c86b72313131ca344fef82ee3a9445793d125a61adc0498fef098e18fca2991892b6653e26d1c8af085a08441f192231b4657aa840c1770112420490c9685212622ba7c7d5fb0ea21d3c9f78ea5207952cea8c88b49d373a6cafd88ac9d371d443a793ef1d4a40f44565407a32a501a808cbdd17ca5302a13c28329d154860ed831f2a41501ea039426a583101c176570580ca01a413d8175225d3b662188ed8a2e722bc0e58177020a37d29aac8af07c60344a2e81d7008e4d5280fd01f26da0bd2806c42920193d961418f4a9c6738cc7b250f1999e33443f5947b15b62b74a8993bb236a22b43049061a64e22baa60d4c12f394cfeb7e842910a13576afd92f09ac7358c6ae8f391de94ab674f85672559525e19e840cade35e74b78969123254c2e1ef8ed8a8bb22bc02383e328b938be71782be9eeb22dc10695aca8cb18b4a3251138f820bd2a48d287292156de9f895b69e1f120c78754fd9da2546ea8d94fc9c8722dc064839b1db55a9e98096151d3950ce2a386b128654b2e2bf8955259553b6ae1895529d937d645788b1116e0f5cac84f598afe3d62accce1127f5521e4578047290d411e3599046a7cb01ac9f280a50582029c21288c09dcf22b440c8ee69b37414c4614ff5916210ac7fa4db9916636e4b994e679fe6399a6dcd2831fc94106b7e887f2081391e18a828105d552b643c94ac9fdb07cc7f688b49caf22bc56390e124c14086bf297c6abdb57b481053ed915e03ac9f64e619cc2395c8aa51d18a921edc29e4dc1a82657dab59ce7b1c964d3abbbd777115d5f261e583d3118136ee6dd88b6ae5b5cb48d04da5915a3694be4518da7da22ba886d10d115940560ce8e709b77225c6dd93f3202a22bc8c68ee3019a53e28c6cdfb116a5bf4214918c9b773af46fd88b52ab206c40d781ab05024054a0a93f3115e43ac6dd88b12dfa10a482c4dbb87c608443e095e91b765accb0f56afad5e22d2ac8c8af116e42b4ac88dc1281957be0e183c72bdd47368e691d12d222fa28cccf252359371e6e38edaa4cf22bc24d86c724ce496aa11c4d70f761502949c0d12525393e35584c710e2393a6e2ce730e55517645780d128b95fb6bf697449b7736ec6e282c8a4c32b44bda5197ab1e465c74f50ffa1fe22d2a1dc33128755d760bb93d0a4fb49f4bae516d85920b0c8b687c124c222c2c02cc2f1836308c61e9805284a4f64a11948923d2466271fce3f1c8e3e929acc32d29d15afe07c80912a593e8e0e281cf118151f6a3e911b1db63b44ad0950ead57331ca93515fa2be197c8aa546d916e0f8ca36568fa0ee5a3a731c8b50ae2398c346868727fe43f2a1fcb251675362e8028d818d7e1b2c4614e399c725bd2b47d68f1b01405604888b7202a0df475e95590f820dec6c5836d199e24bc67195a1011228bc79291b923ca46f49ee8a431d9250fc58891c72d5632f46178dfb194e22d404a92231a1e3e8c44b8bc9115a2ad4b628b0d2d1a472c9f988af15924c9c1f1977d17ba5afc7998c5928422fa48e69359050e5a829acd5e92c5a2ffcb75935917ca2f445819818a02b22dc6fd88b5012a024c9118897202a5bf48c650159d7a22dc0448a2f1e4a46e48f293dd14863b24a1f8b112ab255446fd88b501260254911889721465b14586968d156a22b46878ce318b246f48e38cbd0f8230bc65381b1035e06ac0d390151b720e0c1b8820929f2333c7548d9b27e622bc56490672b324c9c853977d1bea18a4b5f8f3310ca472442795db0b724fbc45982d3058a01b4b5395471792390a80ad3f3035606c475e95590f82024c45b9551012a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46f28f2d1e5161d3e168f28b10a35347948de53c9a79246a28d0d3c9234146ae9e48b0c9e4b3c948d551b99e4a46e278dcf1b23555646ac888b09acb35947c2540da81a22ba78acf151af9473e03991cea5e74bcc45752d18e9e4b427b9c6391ee548c66b29230ad4f52ecb535275a4ea4ab26d2cda5115d5346a6888aca0f3011483c58199e2a60628b9d1731161403680688b69eb3166c7ac54eda9da22baa35d45328d554f6138953ca1370c547d0539581d24e52a8dc08d021a5b6aa32c75128c957be18295eeab333824acc4e23a5065c02b50c8972d4140868e390209c53514c74653b7af8e3bb2810d0211dd945f6387917ca4f749ec45754279e3646e274dc897214545f624b917cab1f0344ac1543f91622c5c862943ea17b5a1ca8995d321793e3e33e9648a7c73de49f15791af22058c0b297daac07212c42387510e9e580c7678f8f27de563c74d90830d4a06ac8418e452b1e509a74dcf8f27de125cb01874f0ea239147f9958f1d9e22dc2148e9b1096211c14393b70d865a2c41590932c0203e435b83bf1c5222dc19e8e229c5355b4b548e531da238a4a8d909b035e05dc45896e521aa0baa84dc82b0d86125c84d81bd1bf65b9c9a597271d454ede7c793ef1d4a580c3a787511d9e22dc4258847115e4edca229654a76f3a6c45780eb1f1e580c3a787511fe63b3c4258847276e511445895911bea5684b305427892e143cc0191770a71511636095dca76f05dcaed88b0acab1024be692229f1f580c7c788b7065a5cd445a4f8fac061d3c3a88ecf1d36211c7c795a9077a412a7c7c8471096580c3a787511d9e3e3c45786c32bb93e3e74d80eb2c061d3c3a88ecf108e3a6c45b8f8f06260c2c3e0965510964edc1e8944521061b04458942702ee1a6caac96951be23f9aa22d4452bb622c29dbc7c1116e10a49db80d103965114a5386c10d8605dca0653b7abb622c2711c0ef07ae0ecaa22c1cb0d4a03ac35b81772ab206f27c7d6030e963e3c74d82871d5222dc21482eb116e03ac0d397bf29f2556488692e5041e444ca1b82312889595627c9602a463488c91856038e965b94b018ce31d3659540758e231d523e3c4258c2f12d60a1c26388b708524edc04b8093012a53e4911904d041e5efc97288b5250615ac745939b2d5e453435b95a9074e1facbae910d286e400c45896b50f825faa9dbcab5285247949db957716225b94b3d96c5161a5a348de91c716865f1c8e4973f2e8a551c8e68cbd116e131c0758c591f6a3c1478f82eb1efe5524458975b17ba0c2c18982ff18322f4ca4d8faf2022417c6fb8c23187630dc8ef920b2a223b2c8f39127046208ac1178bc917e25fd48c981512f2247e462691fb29b25aaa893c8b7098e03ac75491270d6e45649b8817f08123d74016936902624c3cbfa9271222a46fc1e49122ad57480478b96aaa24f3a2c31f88b528a60f0c95b9126ac073a6c71196551096580c1de94dd116d580e754834729f2580ab2ace231d36210c425884712d61d443a78287115e59548b088b7067a22bc7548fa71056126c788901b1162509c0bb94f90122025c21484c7293a03e4457882b09363c4480d88b12506083c98286b70d6206ec841950f1ca651f472683530c8222d48a68e8d1d2a1fac9ff87b720094c16745904d11693e9e457849b01f23e9c788882b2036543c4588e4d260a3edab01c0f90666102445a91591d1559564578e231f1e3a6c421884b108e1d2c4b587510e9e0a1ca5c88b7115e3c4455a942923ca46f4b728a431e3655dc58891c719c622bc5a18bc92cf6475cb628b0d2d1a5f1ca1091cd22c220ac82597dd11622c64b2a974517a2417cb759603115e20acbee88b102ee2c6424d967b27ba28bcb728a4308522b1c7548b4318b230bc6b2809322f601cc6b192cd1b7e0bac7bf8f1f252e13246e78c1906260bfc5ee9083038a5f0cb778be51c02394c93e8e8718763b4472691df2f52308c61b8d9b293620ac65e88172a8a3144a888ecb23ce3134a6c8f17198e336c8d88fb91e565dac8d78cd7198a32c4653832d0fa24c64320902326921cb26cdc8b5065a4c6432094690e5a4d4c34a868b0d6a366ab01d603012a03dc7d38fb71c021adc2639680ac0722bc41597dd116205dc65e84291d522d0c62c8c2f24463a747ae820f1f0a45e49418c19116a329cb778813102e30ec8ef942b2c06025cb698f7f252e0c2c18982ff210607147008ed128c646fc76d56039d523a741079179194e22d49118f851832580c457882b2fba22c40bb8b19093659ec9ee8a2f2dca290c2148ac718b2505c3e0831117ba2f94bb18be5115e20acbee8b1914862b1cc148b1929c25134a798d971da24942c14d193298260a44578a43158e47e45f88bf30e7a5d44bde5763ac0e0b0ca268ec729c214f48c994c10a865d8cc1454179d3a083c8bc8ca724463e1460c8f5d2506580c457849b2cf64f7451796e5148610a45638c59185e505c17a82c92bd23b1c115944d17e2538483b94c11846482c61b95112912331c8f68e2d272e1eacb274e2d9f4a14fc38e86bf17ba42dc8c98c4d23f2536471657a9af3a5bc49f38d6f29c160a6617920b2a22522466391ed25aa60a48fd94d9199e3344995952720e25ea2711c8b7050e1d3c4b5884710963a6c7c793ef1c461d447f994b9115e03ac2148ea52cf6) (ReplayFast.packedGroup 6 0x387470d86a4acf359e4bce518b86160c4c460569981de36b27a5c8b7116a569c1418f4b2a7a485c459960320fa225cb4c86ab0c221a9408388b32316514c7388dfb28a23dcc9b691832511569e27c861f2b4d58ee87e93fb2c765332ad3d07d116205dc45b842b01a2072c880849d0506126c49e95a72ab2373c0de8ee907c20f44175830b1be24d5c9ac88972caa22d49b490a29b9f1aac08388970d493a56b37968ea8fb1a3c2b6863cad570cb4b5553059e5a3f9aa4ed66f2d1e308a80dd6f118453e9e44b91a4a2c353e47bf50c79632431a891cdbb1e3d5b168d58eeb2f0144565218f1b27ba595ca13d4272696445499388ad156646acb6251f9a56a47e2944d55905d9394672892891d4546fe88a90c52c614456bc09106a4e32c848c9530f8d2647c2b55c279082e53a28fcd0491d453cce13d96a6a117514c8455671a7ce59c2883cb191642441c79950a3a14622b28c9d62f217a3f9abaacb192eaa22c2bd6cbc92f59449e5e8973ea9632c644588bc92ca252c4b7793331fce2f428efc8670c855eb6bd6931526665dd2bd6cbc917ca4c54bce97ad2ee9431ebc090c6a0bf41dcb78575bacda08ea8cec0332339562e3d7958aab1f22dc21a958ea0fb14cc294894d2ab241f2a9cd7350c7e3fcca9c4fb597a24c54611573fadca5bbabaacb0325565d5283ed07d1e0222ca83ed07d2e76439ab62cb19164222c4b188f33217a441e5819774aeab3f9c85e962ea43f0bec90f5133916607f420b9132a2a322cc0fe841722a1392e4598e4b2ea949fe1de927f2d915dde8d0966f179247dcbd6906eaeaf39ecbab8ea2a0432b1c4579021234e55daac4d0212b1136c6809960310ad562656388af148628bc9ee91a722e1446e8fb96632d0e58cab38d38d2ce13f267e48cb0a18f2c847f353619886311499291f70f5a58b28adc1fd047d3d0e7a188b0a55b2f44956515d9d8e3efaadbc3b7116e0cf49f288af2b6e07f4459960322ba0a0c0fe88b310ce185c94184c725ee5dc47f28dbf270613ec36391130dda50f4b3985132d0535de90690ceab6f22dcadb88b304f23aac77a94f902fa54f2adbc8b7067a56dc20b82791d565c0477a82791aee0cf42148edeab6f580c8ae83b7116e0cf475597011d8a56dc9f29409021603e4a7c88af051e22b44158dbf2c2e456c90b8f64a2b71b7ca768617098e1accab755b7ae023aac0bf9408acf7187c8c4515d916e22c419e8eab22ba580cb3d938327e256dc4578177050622dc19e915b1e964d842098353218e446cac483d32dd24fcca7c8db0a2bb22dc4598279082e4d62b3dc8b7067a5c0445b833d076e4f948b9882b116205dc2158eab1d8a5024085810d07620a3c854942f2cf6104c04988b7067a45cc458817708563aac9f886f122ba59348ad8ed106260c2c039849b2eee3e8c8838df1037159ee3868eab259a4dda9f2c105270936f6b3790bd29c13f969b682fb1fc937ce5e990769bab420c36081b29bc3105c76f562b84e658aa6c1d3dd23415d3e1f1804706325d3a8b8ca4322e255daa90cccf0fd233426d6c3bd07654b5661792d4b02b608ca0a96ea9b2b22dc1cd8d949caf3c9472b8ab49b2b03248905021958e4082b77d2ff2dde5056b488be49aff35fc6bc9116a1d3095c0fc82389b6f1adc04d8e3789123dba8bdd0830d8606caa22c8b704220f54195944522f63fc421a8e371da2563c45794551b6e20ac93d9777210643a41d68351282a53e46ca9814a1d322dc1ea832b076622dc1ea832b06225154826926929f20baa6cac10d275d45ee03688b7086a45ec18882111b2a0b2c14290e89b6f1684a5088aca2f722dc8bd90e986564134a048da0aaef5e049d891aa9af722bc08293c51af6569a76ed4530ae622d420b8edcabeb552c427944f21a5543645b82850502011c18e821107c60244a09950d019a3bcc12a8f7f045a57d2a86d50d03a60a04142941304da22ccabb88b5050e218c874944f26220f8c1088047029e36dc6d691209b6f0f8c14082852a1a504c02381d3029e09b445982832aee22d44318091050e21440db8db72a420f8c1088047063a09547bf8d831bc237546f988c1224236f46f58ea100d64f9443f93d6a1d30a0414294130122074c0d95577aaee43a4ac1557785020a14a8694130122074c13688b3050e06cca278867262143a61f18211008e0c748748254aa1b09b44598283050e606a874c0cd050243a4779950d045a3dfa792cf252f6a5bb4ad29198ad6b02440e981b29fcf2c0c7f35107a20e420c93e4fe7ac5e5d148628b192ee956e645683c32b713f26a6c8fc91899598652193dd234d3c261888f089beb5dd477591a0a88b22dc1ea911aa90f22bc0e99486ab771e4c90695ba9feb05ec7fa5727a1b64d3a9a5cf8528015b9e8cc9774a1ab131c43895e0ab1f563c45b55c9a8b65722a58cbc925fe5bbc9f38be51ade598c5e8978129613c6e78d97b52dda56946eb5021a84e2b44b768e57156a375abd9c8ad15664384bd95061a3565e0455a90e120c22aca8e0d1c120414ede8d48f85238e50049db4d6d9ae235b2c02d8051165429685288b69d93509c76456ef98025bba6fbcc011bed5bae60096eaa39b2ffc6fb5547aa8e4732b72d54717d55086a1091cca55b50845f54f3396723ccaba2cb392e893b5e76b8b0e9afb3b5c58851bd9dae)) (q (ReplayFast.packedGroup 6 0x5702905cc2f241537de17f82f4a417482c8e68c3aa82b30bc8ee91d918763ecc60c9126a39b4734a0a8df6a3bf535ca9088c2a6b33c749824dfb96322f7461790c72eea2f4498a8be51bee30ec905516f868a5a4abd3d5992cc65e9aa95c3152a555a266678cd129ae4cac8f893cb0fd61fa49cb82d309225cf4b44916ea233417488c537d97ba5dda7ddc03d1f753a6e141828724254c8e9b18e70a247448c17d826d2226556417d826d05d94f66bce93d8a247448c459932322fa3a6cafd93ee9d37072c30f92491d3622d445b843501a24df4950937d0d52606c6fd84c7050605dc9ac942f23be0bacb4a84130336462aa28d30121a54c8e4598867224622dc21a80d12646187c44b88ad28a222d46d886ab25e23ba440988172d420a1c3a7875109f203acaee97710d761b149ce8ec723a2230c7488e70ad43205c40988b3098e1aac44b861f10ce36c4b5084f92bba576c0e581770d761b14c0190891d8e18fc8e887cf11863a3c8f1539dab524e740d2967b1d1651ac72252f19166131c35588970c3e219c45a8db1115a448c45b843501a24c8c2db85b10b7203c49f792f1050657247678075062a5b0c93b97371d4e5b8a767c1cb1d9e072c30f88b72dea45d4763817721113b3e76796e31fe63aac37193f12502585c7f287b10f5e54fc039806d1d3a00b46e195a9274e548c87a553fa4ee1f04a9f8f8302ee42226e1c8ad1b8653baa91d7792d61514645683c3156a448c9f98ac911665144a918075148628bc9ee88ad264e1aac30f80eb039601b4a8f92d11e2a3b1c8bf96031a1e50a47938f8523325e04b4691a9238e5df48df91c918b2131c4338c19116e10d40688c2f2b3a5cbcb2c97cf2b4254e2acec61f0d56072c456959d098e219c91094bd1f7653bc0d28e711af24d8cb4a551f916622b4ace86ab224622dc30f937d2a3e48847dd83c32c7e3a8480a9164aa47187c27c88970d56072c45680eb116656749f984c710ce22dc21a80d12a461d3c3a892d11d9e42249eb81a529ca39c4a6893631d66596480195a120e9548e44b88b70c3e1aac0e588b310ce36c4a9195690cb239c2ab4c1772111514645680eb11665674a2858218d566084ab45123a246363c6dd8f08a24722c46c788b310ce1aac30f889725a2448c4274fa984fa3ea26c7c8b12492363abe7c8b51952338cbe74d8f9b1e22cc7d98c1b1162431458b8ab5285246a48e288ad264e2f7444b8ce3185e4fcc9ee8ac91e4e3e14a1f8dd71a1e44340e08a2f160646645858f2d2eea58c4c0591c92a8e44d47d78c3b23b23144b8388b304da5dc2b83ca432e0e42cc9ec8c59299544366eb88970c3e22c436095dd0b7216dc27c8d8f11660bec45b9323221a35b445a88652d42416499487c12a7e465c29c8e6f1cd639b42a48733219643d494c8e812e794ca66c788b304da0bec17a4d6d916609b430f88ad01d60f0c6b693292672566c887510d9166225c30f82fb115a03ac0488315221a22d484e96a09baf2ad4a1493f31e4e3e14a1f8d8f1166225c30f88b10d822b2427c93dd1f66306c8628b17235247144569327197a22dc5ee8ce3185e57bcc018a432d6e375cbc08b212c62472462c9133038206fc0d381a5145e39a458190952a7a602cb838313061622d46539547226a42cca4d980d1f5e5fbc8ec9805179247da899c8b11b1e22b445988970c3e1b049f9980318b22ad4a148f271f0a50fc8628b17235247149938ac91486375cbc08b212c62472427c96b704da0bec07593dd1f66306c65e8bdd19c630bc89988b5194e219491787c12ce64f2caf98a2f1cd2602caa391351f5e30ec8ec8c51285654448f39489198e336c8d88fb91e465dac8d78cd7198a32c4a6c93d921662c0cb83522f85f60bd2899c8ad01d644cc6b657cfaa8e44d47d797cea21b22cc0fe88ad07860c5413696bb221a48bc6b8909e9b1f1aac45b88b12646187c44b86c12bba13e496894652ad2187c44b88671f3a579c6d886ab2ee2363c2db8ff31c9e5b8c92f93f12e7a4bba6c7c8b51bf60bac73887c10caa3e1a977d2ef1f7d3e7614182872a9560863a89820adc716dcb7150b397a62f94a60507d979247da9d2c26d062a4e92991d32320fa24f4aac88b305f63dfa6b6c8b303fa22b41e1826d09f21aac30f8d6d2d764434917939321663e7484f8ea1242e1064acd863f1b1e514c189830b247941f6355861f20fa225c27c893d2ab2577408385b71c3a127426393ef2e763dbc28e966d0a4a44b48bf8ecf1fe6606c7558f4b2b4d57ce1858313116a22cc17e826d115a57bcc06973d1d6657cca5e979928a639f2991c93d2ab20c047bf4f4b8d56187c44b907d1c3a57742db93ef10ce13e449e95593042552c76782831e260bac7a58e4f24be5cf299cc8b3115a00cc99c4e7dab5239f2887c8ad0786443c991969f06963f4ab2cc8b704120e648904d6b8ca24cba6b8d59b274956665979599165935ce6b98d712c6538267038e092fdd38467078e112fdd35a66b48d6b2c6544d65e491269f4f187c7d34f8b9f163c92ae0d5c128994b5696a94d8accf22cc60d8fb32ccd57ce459958d2be6488403382e5226944ce4598271060e00cc1e191332cb259726e1cdc324413ba644b904aa6bb333c66894d727961fa49ae4dcf8fd64e32944c3d7067a5a628c1d6c51641386e211840c9c3b) (q (ReplayFast.packedGroup 6 0x2c62acdc8b101a2072c21597c0a6730254a7c8f4923c13a060758045012a4da28cbceab205d5d7e17d975ea65347dc96a4fddacea336cb8c8fdc9adb5434b6854cba91e3a8ab83c3191d6144368f291a89b7709746dd5209a39a60849048d649baf024418c8fb0a38b0c34177514186563684085831124d20bac8a094f89d733ae496b544986320844a245539958e54e44575015945e4052784cac7115e28bc55a9199276136ee018915aacc328bcb305823a192608a6c7d7731f7155a6a7193bca0eb024c04a92d0a7635dd49d88d82a9a335cc7089750a02b290c9ee972cac7f2f74be39651226a4bfcb17959927cd35e68ba91faa44330bc6118c3729b65c64992972f23f651348ba572199a2535c9e597212ce554e64568ab321c25b9a8ffd3e723fd4ef6617920b23ba46f2a75cea32456133c27d94eb1f0d4e966178bdd24024e949de50dd86264372be7cead245556768fd92012fa546fe66b8c43188a4c943d691f09e4f172440553cf996250a4b7a91ef1e564f3c92152d1a09a5a9abe9ccb32fa54d1645a8ca91f324d126c1ca2f1b05522666d9488a43f09b490f57d3997a47ac6628cdd236e3c8cbe99242aa3f5dd49d891a0a1eb1f04a1e56eda9b65bb2a91d4db2dda5ff465396e329b15bb665894292dea3f24b764dc398465a72a9fc8190b422032a45c8af1056522c90d5527aa4e22da8bacbc920dd5ab6b5688aeadeb32f48f55527997a549aa95c26d2a5539168db8cd71c895ee678b97b8adc73e6445b5065995222d445b8cbd1f324192bb2d4db2e324c94bb291faae6f31648de5157915e124c8ab50659d6622cab4ecfb32789395e8dc8e56ae53306c459968b2e5135f66be9400ac573a74b15969cae5344d47d79820a3d333147918cdd23d15226a449728a45b5c646588cc519ba46dc791924320f6335c901922d2ba93eee0aa8fbaa0cf03ac0e9906720c93eee0e98fbab04330bc7d99820aed732f4bb588b6afbf2f24bef576b916a32a47cc976a9db30c5c76c5277aaae38c29bdcccf26f65752b6bd6592dad439e8ed8c2321cd3b3e842904aab93513c30b9088a68b32c466d9345236e391683d92431e553e468ed979d28563e42938c8b7050e3bcc9889270adbb3de43c296dc9f23479c61191ef2c6e3e42befcbd12fbe5772b82d7051d4152ae43d94aab02f5134c0b546b9fe6561cad0882b294e58a29cec1732bed57765e89415241646f2a49d28303fa22d42b98865292560868ec9820a0ab22dc06383a71ecd3e4679195111f215a0e8f79682b02f4e34c0b5527a3d6549ac13d67519b646c48ed94db285632c478b8cc5304d5a5e1f39696a0a7414c82a50b7a79258bab4bc1d52d2d3ae6bed8eb9216d4e96992962ca6f70db4bbc5261a4c23c926d7cce323613c2e78588b4a15b22dc068842b215a529c6d751678cf6459aa71d4e3239938c6a7198149c5738ac7184fc9997a22dc66d8cdd199e33449958cc5074e3f22c10d42b30415e8e16a878c9d673eccb58d1db2c6e5094b585683a3d23c8a9e2d1db21cf58dc8de52619dd6498278dcf1b1dd63b22a6cd1eb29b15bb68f796ec9f2359d47c85821a5ae5ac2b45cbc9284135968ee8c372856471cb58d1e72a2247bcb3a8f231f23336c8f44f19a3b23ee696b91bda8565444bb5d1e72cea53668f78cdb2ddb3cac8f4d1b124853eb66268faca407480c66c4f179e2e47a2a14cf1719915226a4491e89daf30f462951dd987647728e3cc3b18a546a68d491c6a3df343c8f751b79a1e46da921cd0f24854aee95d8ed728522b448cc96ed16165a34be3965125fe30ec62895112912331c590962f17a22f94bce8c23186e3134a6c8cb1198a337483d976b237a471c8e594211f5e4764a1591eb1f723c647c88d38adfb5bf4b5855bb8f1e56ea6b3cd671ac9473e47391ce9fff10cc7ff50dd87a643726c6cd8d1161435e86b88b2ab8357044575293a52622ba6dbd36d1b6d48c614492309b430cac6d05191a3564642919c27724653fd67fa88b0a7934f248d5cf2523554d7619583d726b9594e4159652a8471b0427c9422aedf336c8d88cb11f724d14bb757b5a08a18f2764cec92f693cee7d791da9eeb22dc1a18f74a2b70f0c8ad5671874a1fac8389670a61f2cb45979687261d36360378d8d1e75490637887369d6f535ca908eb7293543eea169764a6674cccbbb4e319c6243eaaacc173066259fa820c32f24b24c04820542389221514a11555582fa4e52891cac92f4253845968b2f2b3247dc34997eead435a8489188b7065622d4aaa861f2aa23c04a8c88b2aaab55544569559112e22cc2639123116e5a84aa886ab09f2187c19588b510ca0f5c08292412bce0a1c3a8874f2d160bac18583131efe5cecc1082ff21ce389c45880d1278a5a0c0ab8eb32f464deaaacd6a1224622dcaa88f00af5f219ca7256a1ad425ebc30f95592a3222caaacc2fb04da444caac8ef4af5f448c45b83d7115a0ef4bd75065a0ca4e92b50d123116a22dc1eb935c9dd3122429050dd885e4372978cf132a794d761db97aea6b343849ac4fff83b23ffa777d4d72a423bbc9ae5271819a3b8ab62d7db24013d7e24e849b1ebd3e2e8dc8ad11f16469cb629270a3172f4c8089622a7b353646b493d8ab8351b445b88b121d6072c0bb834326e65f3474e53c7a78e3cdaae9d3332ba6) (ReplayFast.packedGroup 6 0x4184b4697c72ca2219c8d491d7284230bc65e88b7116a329ca5b88ad156a4f8c9938f3d17a238c485991d91ed6482c6678cd126565b8c1d393e7265139ae1eb953526ba3bd4a5b80932aa2498c45654c19f6630bc51791b9115e2b249308f8523522d0c5e491d7148659849ee90612d1a5f1ca108c1b1f5e476465e88b729823ecc6178a2f237222bc56492611f0a46a45a18bc923ae290cb3093dd20c25a34be3942118363ebc8ec8cbd116e39ac55993d91f324d746718f3519522c0c9e49634a98322b455a93e3264e3cf48938bd129e641dca608c2320c63b2c8f48f9926ba338ca6c8c592c4547a65e48b43145e46e44578ac924c23e14521966127ba4184b4697c718362ad445693271e7a449ca798fb3185e46a48eb94211f5e47649f18bd120ee530461190631d9630dc1368cbd116e22d465388652cea579cb7a91e9115e22b413688b7077a5f8477a51e999c647a48f78fad1e4647ec92191b119b6333c668932b074e51ec9f391f717ba08441f183112e22587ab1acc592c693cd667194930d660bec60d93dd14862d0c6178a2f10ca3cd42b982cf05a63164abc944d17ba3cf48938bd129e62f94a319623262a5e74734962d21722c629eccab329260bec7d98c2f145e46e44578ac924c23e148d48b431792475c521966127ba4184b4697c72842306c7d791d9197a22dc45a8ca710ca3cd4a3a95e7059e0b4c9dd8f3d224e2f44a798c592af22f745f293d904da22dc77a975f2aa25efc154945f28fd4f6667198212dc64f64aea4e6b945e46e44578ac924c23e148d48b431792475c521966127ba4184b4697c72842306c7d78cbd116e4c9c7358f9926ba338c7cb88b7115e39ac1e1935d29260bec40c8f3505a6412c2d29067274e3fccabf8e792ebe3a9c7f89259268d419eabc88af116e4d748334f9799522c0c7968fe7224e3164c105533915e4324ac7979d11622c5c83b90c52ec659ba735c6b3116a219491f9475296e39aca998f970eb636cc25d906a9e6b21947d49130af335e647f34f6b968628bc8dc88af159249847c288ad264e2ad48cc97812d1a5f1c52193e327ba3cf462c955717a642cc9045635ae52464c9c055d9968628bc8dc88af159249847c288b716065f94be39327156a46645858f2d1fce555c45a83c301d63e646548cbd04da4d748268ce32bb25b0c18a8fbb2c6a3dac0388f35059e5aeca3081c3037e0f841e897d6abb34f8c5e990b318b24822ba4cb43145e46e44578ac924c23e1455a91992f025a34be38c2f14864f8c79e8bd32166555c9058c232e925b8a89ed3970f6e44f2833c8b703fa2d0c51791b9115e2b249308f8523524c9c43295e720ce5984bc0968d2f8e3bb4b458ce305f63ecc91f828717ba30bc65e97892262316460d92291f5e37948ec88b1162e4e04862913529e65b8cb1190b32cde2c0cbb1574d9e1e3a7a7e1d37f2da546b6b11964ea8b313ecbf553f789824fdab73c8af15925b9abb7c8b519523e64bb75081945e3c945858a432cae42dab27d5111d964f3c91e94629c5b30dcaea932529b54bf697e8f5f116d47b636384cd2d6e3e84b6953e3915a22bc9938ac927ba290c55a8b43145e2c0ca035429996650a4b7a8cbd27c5391626692b09e2f3c5c72255e9a39a4ef2904cc2f24115ef66b688aea4a322dc65e8f991d6545c65178f252cae45c26cbd2af1e9953ce6178fb325ad38be0c381851c5d60a65178a4327ba4682bb1cac9115e4f746b85417886a061415f56e7a64e5b9ab33cc2f2ccd4f8e6628cdd236e3cac921907b19ae480c99592011f663f7c45955db912e576c2db85b927c55caeb1196e3aa22518c76596e3194e47a2b40cc232d015a266678cd126565a243f587bf2e55441e58c8b212c6242fc88351e9996250a4b7a91ef197a47a2a2ed41328b95a0e72792ef28565444b3a91eb1f925a0aad3d5a723ed5a0661b951129b65a02a31d5112d033b2ca6cd7fd29b15c561889714a63328bc98c5349a5fe449c6b98e112ea2431a98cd3dd216d3d2e58c8a2f1e4a290cb2b91ab1e9554debd580eb2bee54dca7c52419056126c3dd9240ad6306240c582bea0cb32f4654906521825ac2aa2c8b7197a3e648f393449b371acc2b9863eaf5354dcb534e87a6f25a9a761cec31d3d3cd61398f34a47340a4a4d8fa32471380699a8f91a5fe3e42851d55125a53b26764978116863f9c79e9799156537c645b821107c64482bccd3272f3159760e59694a56313042a192b0ab7b22cc84795bcad3f45ec7c34e7dacde42fca7057e3adca6052707cb031e1142de98290e1217e2ad485b4e079c0e383ca755499a9323a7a9e0c411083e525aae9d5d327815fdebfb86b722b25f8c0dd579996063cb27ddc0eb1f75418e6178fb320c55fa69f897e8ab4f35ccba855bdab7a44fa7a5cb212fd9386e2088e1a9c3b13ec27c92d2a47b5b8c6534e41a3fa3902977cfb32c6d393e7d991daa25722bc0aa803f22553f769ee8a43145e2c2c78d9588aa8330dc76b95411fb935c65178a432cc237d28d7c5bf0be157cea7c8dc0a45f090c9295633985e2f44a0a912717ca46f4bce92d7264a58cac02d4c72fb544ce79c82fb05ed55a65e990b32ad13c66b9f8f18a13b22cc86b82af2ebd443e96b9736afc7420cbf157eb8a8a5faac05cab3145e4f749e488ad2c5e602c5a191a12492)))) (q (q (ReplayFast.packedGroup 6 0x15cc40c917d20d241b431f80730c421894ad88ff327aa4f4c7558dff073a57cc9f883311fa141a6a279068a95f530462c8865168628bc8dc88af159249847c291a9185e32f445b88b318363ecc17d95792a562f74521966127ba4184b4697c71dda5a2c7d791d91cd6338ca57843501a2072c96791ad0d6645f4c0c8617298221944598e6b19c652bc9678fb3185e306cabc8b43145e46e44578ac924c23e148d482fb2a56290cb3093dd20c25a34be38eed2d163ebc8ec8bdd04da316465e88b70d66524c2b99131059e0b4ca268ec9226a53ccb279623216642e48f89737194e54dc5598b03280d606658c906d1f1601cc89a94f32c9e588c85998190c42189442295b11fe63aac92f8dc109f62c0c6b8966f165e5664a4a863520063ba2c0cc8b7115e072c06888b329260bec136913127be0bd28d6c8b31f6630bc60d9579168628bc8dc88af159249847c291a905f654ac521966127ba4184b4697c71dda5a2c7d791d917ba31644568ab527c64c9c79e90b317a6555c90591aca59f22bc0e588b31f6630bc60d9579168628bc8dc8ac924c23e148d482fb2a56290cb3093dd20c25a34be38eed2d163ebc8ec8bdd04da316445b944f02e62c0c176975f035a0254a7c81f11ace41341078ca728564b3c1568185030244c458c8b2d115a2ad49f1932722ea60648598bd3184a4b54aab920b20c64f3a967c8af116e034421a826d197a4b3c16182d3289a4c1489a94f326f65cdaa57d4c110ca22cc7358ce31f6630bc60d9579168628bc8dc88af159249847c291a905f654ac521966127ba4184b4697c71dda5a2c7d791d917ba316465e88b1162e4e04862913529e6593cb1190b32cde2c0cbb14e6b84da22bc45b83d7020a54d43f98f01100639acaa894f92fc25d7c06683b507764a141858313295e0e8c3e59769255e4262a60cb43145e46e44578ac924c23e148d48cbd116e2f248eb94c1289e185c4588b191afa434cbe38a432cc250849ee90611642473c67196d7145e46e44578ac924c23e148d48b431792475ca6086171afa5f1ca1093ab18323ebca2788b1116e10d40e580d120da4b4c671972b21a64f745218b190c4a18846178cbd1fe6316496193e3115a2ad499380eb1e2a2c0c5e894152dca41dcb78920b18465b8c61b92d529b6448c621972f1b262f72b6bc8b519523e64ac78bdd2ca231645818d712e8a2f447188d75a62a48228e7c8b1116e10d445781cb01a241b40398105239e35d4afb53aba982513c31086250c2e5cac45888b7086a22bc0e580d120da4b4c62c8fb319c6434c9ee8a2f23722b249308f8523522d0c5e491d71afa5f1ca108a43163230bc65e8ff32af22f74b2892c3115a2ad49f193271e2a42cc5818bd11c62482c89191d925aa5b8a961c573258620649d593b8ae57530430b8b19116e513c45790d3148628bc8dc8ac924c259849ee906116423e148d48b431792475c6be97c7284222c465e88b318363ebcb958ce32dae22d46548f992b1e3164c1097292c7e35bc7f3572b916222dc21a88af039603448368073020a473c6ba95f6adaf22cc7d98c2f145e46e44578ac924c23e148d48b431792475ca6086171afa5f1ca108c1b1f5e476445b944f21a64f744588435039603448368a43163218943108cbd25a6338cb6b8ca72b1e3fcc62c93ab103222b455a93271e2a53845e89127202253ccb9556d7a982513c30b88b1116e10d445781cb01a241b49698ce311663ecc6178a2f23722b249308f8523522d0c5e491d71afa5f1ca108c1b1f5e476458c90d3148659849ee9061164232f45818d712e8a2f4489394f318b26084b718ccf19a2588c3f583a5271a3a529d5c8af1162072c45b843501a25f049d393ab2dad4b4e03988af039622dc08291cf1aea4b4aa60c8af298222dc7b588672bea0a1cbb84eb582a23ad48b25451a8a222c2ba4d789247d52ce9ae94b29ed722cca6082fb2a55530651791b9115e2b249308f8523522d0c5e491d7148659849ee90612d1a5f1ca1094c118323ebc4598c2f197a22dc7b58f9926ba338cba494c1116645f46e95749915a2ad49f193271e7a2f44a0a96e520ee5bc49058c23186e5d2490588b726ba338cac788b1062222dc1f182111f32219c65e95e71f3a3164b88958328c6031ca6d972f2c3d5d265ee8c5928c65d249b0d36125a9374e433884f2bf64fba7b5ca2f237222bc56492611f0a46a45a18bc923ae290cb3093dd20c25a34be39421298230647d788b310ce30bc65e88b7116a329c91f8e9b2f12579c62c88ad156a4f8c9938f3d17a25054b72907728565bc49058c232a2230dc7b588af01d6316465e88b707c60c449d1971105ea374c17f901319c648246678cd1205257541d18d969ed72f747b58cbd2cea03ac62c88b7077a404cbf0830b06263dfc78282ff293652246628cb125aa536cc0291f69ed7338c904928b2e91404e1de97e105d553067d98a2f237222bc56492611f0a46a45a18bc923ae290cb3093dd20c25a34be39421185e32f445b94c1098e219c809884f1f523164abc875f0ea21d3c3ae8bdd2ca239ac6718f6b1f3257648be95fb1d3d57664568ab527c64c9c79e8bd11c6242cc8ec95d92416518c96a91f71ae63824708938d160645d458c8b17301a4ad433495c72fdd3dae5e48b43145e46e44578ac924c23e14521966127ba) (q (ReplayFast.packedGroup 6 0x50548de90bd160637ea85ed651116e22d47cc8ca9197a57745e88be52f3a0f0ca2790bd294a4f9a764c8af15923b22b19d6512c66577285ed44f1d694c1645788b7295e22d49ae8ce318b23e646548b43145e46e456492611f0a30bc65e88b318363ecc17d8b032a562c2cbf291c114865984be395152d163ebc8ec91bd29e644d49c093052a6e22b485e980aaa2b22cc7d98c1b116e3e645a18c2f197a31649ae904d05f609b4b458ce31f5e47648de94f3226a54549c054af915e22dca579781116210d406881cb252641b403990dd209a504caf99615259e22b286ed4af098e219486e8ca725265e0445888af116e034421a81cb20da4b4c6718ac921a65984be0965d168628bc8dc92611afa5f1c9db8e6b183252bca608c5910ca30bc65e932701d65bdc9e89297218e1adc27d95471f5e39649f18bd32dca5bbc8ee9793115e22dc068843507c63b048c698251e6e58a4a198113022a587411f579397ba4044bc950dd915a1acc2b98819277218fcad896f58b5253d2bc9d7932f213966263857328ea523c72c5293968622bc51791b915924984bc08d7d2f8e22c40e593b7163239ac60c94af18b230bc65e88b7289e05cc5819519161622b455a93dd16424c9c07591991fce551c7d7929317ba44d4aab91dd1e9a290c9f196f517a64044653920b26ba338cb2792d51792448ab7acc591cd630645a188af145e46e456492612f0235f4be393b7289e52bc4589519115a4c9c55a919916322c0c5858b211fce551c7d78c2f039605cc0759293226a4774a158bdd2aae22dc9ee8cbd14864f8c5e990112416308ca888c372cea5e44b7a8ce307ae0ef486e8fff27865f847b48fcb02ae384a7a6d6c32ea5384eaad8f7ea52722bc45b80d1086a08449498df1231a384abc0ce6b183252bc2638c5910ca2d0c51791b9115e2b249308f85235230bc65e88b7218a185c86a88ad156a4c9c07591992f025a34be38eed1e9a5ad452193e32efa4f74b17954717a63ebcb7296ef23ba5ef46538f9926ba41341e1939519c653e4afb9159162e2c0cc068eb521a242eca3797ef2f3a4b5cb4057bd9cd630645a18a2f237222bc56492611f0a5304a5790d5156a466445693272f025a34be391a91dda43140758f4d2d6a5df4b1795471f5e30bc9f18bd32dca5bbc8ee96f70c2e316465e942b2f7a30bc60c8bd32dca5bbc8ee88af01d631644328cbd116e43241f183111d02404c6718eb92ace49c47798d9d179244ac83b979d1c595ef65ee90b32416308ca888c372cea5bd4bc88ce3115e03acb5a93dd14862c0c86e5791aad24cacbc84e2da416308caee8e2d2c9d559e17a943305d53ae60ea842f261550ce44a8893185e32f445b82f905fe4db4a4d94331d725cda7a6cb43145e46e44578ac924c23e148d488b7295e39ac86a8ab5233222b499397812d1a5f1c77680eb0c2e431460c84c718b221946178cbd1e9a329c9ae83c319c62c0cc068eb51e5a51bcb1795471f5e4764ab388b7160622b4457821107c60c44bde8e81282e367c066930324e2560c17a82eb085e5ec2ab3cbdd226a4b5cb2794db186e308c85993e32cde5dc4b619775050a4b4458b4f4d968628bc8dc88af159249847c291a9116e5304a578e6b21aa2ad48cc88ad264e5e04b4697c71dda03ac30b90c51832316444a889310ca32f47a681d32ee20c5404897bd2d8606dc9b88b03050e0a047828bdd2d16559cb3e81c31ce24cfc7d78d9f162e4e0433c92e12eea555c75b966f2ad2338c1de94dc9e9b2d0c51791b9115e2b249308f85235252bc73590d5156a466445693272f025a34be38eed0c2e431460c8c59185e32f452193e32efa4f74b17954717a63ebcb7296ef23ba50ac7a68e6b183222bc45b94af21aa22b4862861710ca0f8c1888e811606505c6cf80cd24e23b8c17a82eb085e1094bd84f4d97ba42cc9058c232a2230dcb3a96f516066034bc890dd19c55e465e990b3241655a4b278ccf19a2536c838946ea1bb22bc0758c59116e28bc1de97e11e0a3dfc17c82ff21ba22bc45b83d7185e308c61b8b43159232f4a4d8cdb236e3cac921907b19ae331465894db24425e446f28b16a1bb075486e57b185f20bfc0d497b0a82f22dc45788ad2026338c740831107c608448648b43145e46e456492611f0a2ad48cc93272f025a34be391a91dda5df4b1795471f5e30bc9f18bd32dca5bbc8ee93dd148603ac62c8cbd2e2a3bcc0d481a3282e3d346d28b172e6242ec99dd2d72f3a4cecb2750139d020c441de93b520260a14a924db79efe5cec6db9708a35b4ee4af6902f291d39aea5794c118b221945a18a2f237222bc56492611f0a46a46178cbd05f655e4735952b17ba338c521966127ba4184b4697c71dda5a2c8d694c12af22d0c51791b9115e2b249308f8523520beca958a432cc24f74830968d2f8e3bb4b4588651cd6338c5ee826d295e31644498c2f197a22dc862861721aa22b455a93e3264e03ac79e90b317a6555c90591cd302a4774b2792d5160645d458b9819116e10d413682fb115e32f40ba8173030a0bb404a94f925a258ac6b38ca724525cdcab08de4b03357dc9e897f72a6e13ec35b8ca71ce25cdc3269688a35b2c6496788ad156a4f8c9938f3d21662f4c581955724164734c0a91dd2c9e4b545e49122a59f22c40e588b701a210d426388650d66) (ReplayFast.packedGroup 6 0x5944bf6934917a253cc5f296e32c4642ccbce94d129c139be45988b7295e39bc459826d1dea02540498c591f6630bc60d8a2f2372433472b8f8514864f74810968d23522d0cbe391c91f5222c4908968b1f5e476445b8b1916422b1cb3094af197a5fb4bd49135160638cc65394f3202a2ad4a1295111cfa59d45e990112c465f4c6589667198a52246678cd121e251ecb224e6f9c6622b2b22c7eb271a45d2908c8b72a6a08441ea92112c893ea686688b3295e219430b8fa92af248fc415849b04da0bec44a88930d8e5d7caff8e6f2226522c90d88512886497c43c86630a9235dca99523f8e1a522cbaf52679002200caff911324cd3ea645988650c2e3ea491f94af219a39baa16d3dd148628bc58b938117a242cc5f2942d2f3a35bcbf94e6faaf20becbaf9113291639bc7be50cd96864f7452188b31f66306ca578c2f197a22dc51791b91e363e1486688b519523e6462c935d1606338c58597e523825f1ca8a968b1f5e47648de92d7226a4e04a9b88ad15664d62866c8b3219a481c6718fb3185e306c5a18a2f23724f745218f1b276e4d2cbe395792d163ebc8ec8bdd05f6316458c88b1295e32f445b8df510ca22cc415826d05f622c40e580d10b4220648be94930d6615cc82182ed0e1a5d7c04a95b122620b3c15693df27ae4c04823904d26c659dca3a8ead25c537d64568ab51e963c7458191351bea53ccb279623216659bc5968b2f2d0e1a4c8f891bd194e5f8e82697e2a40f22c40e588b707ae3c0498295512c125d7c15b9206a19b22dc45994af219a38e445694a519c63ecc6178c1b168628bc8dc93dd14863c6c7c28ab522e25a34be391a923925a2c7d791d91e3a0bec62c8bdd197a4314bcc913529e6593cb1190b32cde4654653904d1606547cbf18b16a32b30bc62c88b31f66306c5a18a2f23724f745218f1b1f0a52bc71c88ad156a45c4b4697c723524724b458faf23b222dca528ce3197a3c74bcc913529e61b1c8de8ccf19a24cac3f59532afc75564a7c8f7eaa6709b417d975f2bfe5cf2bccd32716865e62a52d4a51e0138e6415849b0d8e22cc45b85a125ce206413682fb1c7209b417d83d72a6a3c049ae84fb0126554488996772a2e498c72e90049c73410c7f991131c714336abc88b2ac0b4c04b024eed89823ad2b5ac5f709123722719c8192aca45f438693052b6244147548e33247d52bea5796a1115d542e17f950aa60b3c04a9a94f8a94b0ef4bf0527797ba49daa57c8af116e52bc45a904d294a4c14b5a9771050a504a982d4a5260a219c26388af116e52bc45a935d19c6413462c8f9919522d0c51791b9159249847c291a9197a290cb3093dd20c25a34be38eed219a2d0c51791b9115e2b249308f852352290cb3093dd20c25a34be38eed17925084a998ab32fc6290c51788af23722b24930966127ba41845a1938123262c0c9e457e397a25f8c5e48b43145e46e44578ac924c23e14521966127ba4184b4697c7232a54cc559930517922d0c51791b9115e2b249308f85148659849ee90612d1a5f1c45b94af116a4d746718c591f3232a46178cbd2b1e55e44588b17270230645e89415224e5b948de93bd25ae59e46218c45264a41dc3d695d2a32b2f74b289533156622dca5788b526ba338c62c8f99195232f45e895dd17ca4c54bce8d731c224eec5819194a19b22b455a93e3264e03ac9ca8ec929f2551c5e995f722b25b94c0a88b1162e431430b8b031cb6433485d97ef2f3a57a2a99cb43145e46e44578ac924c23e148d48a432cc24f74830968d2f8e3bb45e49421294a22dca5788b526ba338c8268c591f3232a465e932701d64e5476494f917a257dcb729815162e5774581953317ba5eb2a52c8af116e52bc45a935d19c6413462c8f9919522d0c51791b9159249847c28cbd294a5dc4581828504da543458597e5238230645ee97c72d163ebca2888b7115e52bc45a94a52ee209b404881d3209a0a14a0981b7260a513c9b88e7110ce131c72d828710ce131c6db5451915a2ad499396c323323cb496894511fce2c5c86295572dce59bcab454a5915e22dca5788b526ba338c62c8f9919522d0c51791b9159249847c291a9197a290cb3093dd20c25a34be38eed294a2d0c51791b9115e2b249308f852352290cb3093dd20c25a34be38eed260a219c26388b7295e22d49ae8ce318b23e646548cbd1792508485e96ef168628bc8dc88af159249847c291a9148659849ee90612d1a5f1c7768bc9284222dca5788b526ba338c62c8f99195232f4ac79579270230645e88faf224e5b949de8b032a655bbe5ee96512dde59443598a43218a5e04581980aaf0338c4b28944f17a257745f2979d1c123844ab756ef91622c647c58b0317a238c4bd695dca94b22b455a93e3264e2c0c764954717a65b94c0a94a5115e22dca5788b526ba338c62c8f9919522d0c5648cbd145e4324ac7957911622c5c60c90c52dde42ecbce93bca94b2f74ab450bd968628bc8dc88af159249847c291a9148659849ee90612d1a5f1c77693051792508443384c7116e52bc45a935d19c631647cc8ca9197a4c9c07590bd168628bc8dc88af159249847c291a9148659849ee90612d1a5f1c7769421116e52bc45a935d19c631647cc8ca9197a563cabc938118322f448938faf16065b94a9993bca17b2f74b288ec91c62))) (q (ReplayFast.packedGroup 6 0x5c8c611920b28de4f9c61b951129b647dcb3a959ca7ab22b4359857310321684bc4917d259e4d3477385f92e92188431295b11fe64f54371925f2aca478ca668893112a436aba4c5f92f1215cc43384c72e924cbc4288893112a5acc74897c4a04f45ec17587c12d59371e1048dc69d3303e41de88b7295e39bc90f91ad1cfe22c49f98867098e3a6407c88b7295e39bc90f91ad1cfe22c441593f30936131c14387510e9e3c44813972d2a4a0d0419f955102ea3994175915922f61f047388e8b26a64fd2b96d21f183246b45ee94af116e39bc73f8a2f23725e2455a8f25269645c4b2b910727ba4fcc5a18f4b226a30bc9db968b2aae38c48ee87510e9e3c4414380f9077a2c644588c591056219c2638a43270a0ecc563973325062c0cb968e7d17a64044611920b186e544476597d3209a5654653939b29121fcc40096af21fe4fbc81797251e1e5d449c68fdf22ea48848fd920128515f4e73783bd235a03e41d99733250622dc9c284c7295e4fcc90f8e7f1162409c3a78751050e126c43393012fa61fcc4008e292e760bac8bd87c11c924e2abe9c8b7295e39bc90f91ad1cfe22c426393f3204e4c04415874f077a03e41d997332506126c43397d30f82408c98087510e9e3c441de882b10ce131c27d809329f20b9c9688ea928ae4e6c9f78ff323aa4bb482e8236a0475cec8ac917b2046396c7458e7520615f4e8d68bdd27ba52bc9f98b43116e39bc90f8e7f2f122ad47a58bc917a22f941de80f907665ccc94183cb07a64e145638c19145e46e4792934b22e2595c8839135185e4edcb4595571c6247741438b191162316443384c7148632f417582f50126025417c82ff04564b44a548bf1194e5e74a158c23241630dca88967523d62c0c9cd9777244247ecbe9922d2a2646ea74cc8512426584474c87f32b565544b9d8fb72c2e39ec35b86e3231239c47459453251e40bca6955ab81f20ef4458882b10ce131c45b83b32e664a0c97b91e31fca5cec7478093012a38a4ad592d11d560a0444290ff222640d4b928f0326ed522665e967523d639bca579789156a31649f98b4327ba290c6178a2f179252246218c45264a3f7ca3787ad289a58b47569663234648b2a44ccbd2cea536c65897d3198a4804a4491fb199e33448788dcf20dd38a6980809329f24b44714941aa04f03e4752809527de3edc35b8ed29cff4354456929b28ca3fcc36386171056126c43384c71cfe03e41de929b28ca3fcc36386171056126c26382870e9e4fbc8f68f11205e3c3c80f95512e760bac3e092ed301a4ddc8138e3c9cff2144996950f2aa25cecb0b86e32a1240bc787980d2ead543e07c83bd0c2e4e141d9950f2e66198c32892f72e7613ecb6f85131ce1407e43384c7270a0ecca458e532e660bd4751928326da409c80f8e7f2df546b690f8e6f295e22dc8d688b1288a219c9e693f3235a22c421a821110ce131c07c831128e20d0419f95512c9a5cec9fc8fb71d4a585c73d86b70dc656c474594691ce240bc947851ca79b22b4359857310321684bc494752cd63b9c78593cd27d63a8c2fa85f92b624124725885124263a443d787b11d32230a8d6d4650c2e219c94d9141235a0d04aa8973b27f23bd4b8a51ada8e222b4359857310323be485c91ac9deb585c75286e32a11487e90f88b71dea22d419581fd1cde4c1408597009deb22dca578e6f1dea22c417d826d1efe444c982849b09f655447548173294a042ca0d88ad28a61acca49881922fa59acb8095172772533c9e990052b6240e2a52c8b1260a05cc06782fb1efe554404984fb2af220ac13682f5222610d4a9a83bd01f25294a0d94572c2a498ca299733250607dc74687f90fee5ab49769083203248da77ac6c728ca185c94d957905f609b477a82f5222647b424d882b1fe613ec9bf93fd0e5639ccb7c8ea29cdf22cc73782fb2a55492ebf7924b0d624fda737ce6f27e652ba737ccbd116e39bc45a8f99195222cc7d98c2f183628bc8dc90cd1cae3e1452193dd20425a348d48b432f8e47247d4968b1f5e4764a578ac72cc248fc863913529e650948f38b19116209b462c8ef52a22024c04a8b032cea5ea480a9345115a2acc6de918aa47f39bc30b90c5295e1b1c4598fb3185e306c51791b9219a395c7c28a4327ba4084b4691a916865f1c8e48fa92d163ebc8ec88b7116a3e646548ac72cc232f491f882b2fba1b1c459826d05f6126c45a81fd0656499c8898f8709a613347f9925b26ee4e2c2d08e6d115a48ecb0d9304a47f338c91f973725ae44d4b1790b710562b1c87085a12322202cb5485c9156542de4568b03216d3ea6abc88b29cdf39bc67188b31f6630bc60d8b43145e46e48668e571f0a290c9ee90212d1a5f1c8d491c9295e2b1cb308fa9218e551c7d791d9163232f462c957917ba44d4a79964f2c462f245e8931516064052737c8b71f5222c421a90cd116652bc17d826d1cde48443fd880110061fccaff975f1efe4c143e0955110ca042c067817326ee5ab4a0d910927e2420ca298edb2f8206ec1ac86b71fc258f487e50c796322c8445890c72c5e544c98998009cdf290c9ee8a2f219a40847d48b19164246e472b8f852d1a46a45a197c723922b1cb3088b31f66306ca578c2f197a39bc67196e32af222cab71cbdd2d1620ac7d7953f18b22f248ec88ad156a) (q (ReplayFast.packedGroup 6 0x131c62c86c71486218c6718c2f197a2c5c9c0955724ee2c0c92693b12cde2f4c808920b239a4774b2792d5267652b443c874f27de4a948a5902f1e22472a906c6b7086a072c9b893d1012602540b981852831433e24d882b28ca1b1c4318851295a19a43338f8724f655b486787b70b6a497c90692651f6d472e7878ea2a677218c30b84c7249a492c5e491f6ac6730bc8ee8bd12c662f9499593e728de4ceabefd7ef27965f7a93cd27929715e7e30b8e6f098e218c45b957921aa22b4bcf91cb194e41d4b9d93f92c2e21443ea86590c81472e5a18a2f237252bc73786c721aa2ad47928f85115a45c4b4697c71486595cbcf8b032632185c5e49579183246a48e594211f5e50548938863098e4934a5e88b7086a52bc73791ad04220c44af3929b18b21b1c6718c2f197a0a1c9f796d305ea0afcb58849505f20bfc7638183261614fcab385450a9637e40df9103291a363aa5ec8510cd2199c32c8e7120561adca2994bd06223a049e890f31c5d52f6415849b24f616d435b8fb7297a13ec8ab96df0a265d5a879c2812601432e83a904d20b23edabcfce6f235a55e460c8617295e22dc5e48a2f2372435455a8f251f0a46a445691712d1a472c5a197c728423ebcb2b90c9218a131c62c93dd1486218c6718c2f197a2c5c9c08bd1282a5b94581924d276259bc83b979d1846482c61b964f29b64b546218c45264a51bc3d6979f23e241bcaee8ac7194e03acaafc3c31d694166a5d80f701e6024cb8a55e7a536185ca3286c710c6484c74d95e720b249e49f796d3057e3c4424a8ec72abe14fc2a490cb101a43cc4118f829b1f46d46c751ada35a487c73794af116e53b48d68091062a22dcbc788b1289601d40e692692c12512402191f51f8208b47fe54eda9da22c403a8435062a024477b88672e76131c89f8fcd039a5824175975324d2546c9ba952d1ce2584472d97091f9e5fa495454ed81225cec77b8315098e219c97b8e7b227e0bac93494ed062a024477b82eb24d20a1472388670c2e214443e932d098e20ac8e187f31126498c195834107565494bfa861729655fd64568f4d005a126cbfa915f2e3e182c30290daa4c75ccc30b92632e0252cc45654ed916a0cacb8054b3a96653b2bc7ce6f235a487ca5788b710560844048973b1dee219c97b861726225e3c0488ef710ce185c99691c30fe65b448a08d6d050a53b445683bd2d9e54949da578f916a0cac826970124d25e3ca0454ed8c2e219c359857329da42e4af6932ea35b52bc9f98b43235a22d445b8f9919524f74521921f183239bc6178cbd145e46e49ae8ac71cae40847c2968d23525f1c8e48e7f17ba5a2c4158faf18b23cf473791ad116a39fc62c921f183228bc8dc88b726ba395c7c293dd14864084b4691a9295e4fcc5a197c723925a2c7d78bdd158e598419583b7195230bc65e80f92e020ecc1e983cb2a8a46b445a88b7065639bc07c970103f239fc62c921f183228bc8dc935d1cae3e149ee8a4320425a348d494af27e62d0cbe391c92d163ebc1db882b17ba2b1c43386170d8e5f745e4942d0d8e185c43385a122fa4fbca878850a85b2ad4a16934528ca3fcc363849b050e1d3c9f791ed205e3c44787901ea68b2144996866724f550b6b2888b7235a22d47cc8ca927ba290c90f8c191cde52bc6178cbd145e2c5c9c08bd1282a50ac8f3942d1846482c61b95112cea4d14a6d92d51886311499287ad289a43eaaa2c8b11632431c89a8b0323ba4ec4a1590751f6e3dfc0e181bf05f208aca5497db17e22f24b3792d717a240448fb95112cea4b54aa24f3d915a2acc8708f3d1792555c5e894152856479c7b88b1929c24044611920b186e5444b3a936126893dc624d85a1269a45f443386170d8e5f747b8925d27de213c428866311263e1c3db8f829cff450445b5361a6c2536a8d6d4af235a126c7378867243e22dc9f9882b1cfe4f5445b94af1cde487c8d68e7f116220ac9f9849b10ce131c07c8e99289e1884ac491ad1d3218943108ff3289e03e445b94af1cde487c73f88b110564fcc143874f1e2240bc71895512146409a718d21f183246b45ee94af116e39bc73f8a2f23725e2455a8f25269645c4b2b910727ba4fcc5a18f4b226a30bc9db968b2aae38c48ee8e990c4a1d3c788882b108a2f245e8862127de3a9481782871fe6513c07c83bd163222c462c849b10ce4e141d98ac72e662c0c9419829262a308c9058c372a223b2c81380932e464b44aca8ca7291215c4730914cae472c0c56388b7086a39bca57882b27e6126c43384c7012653e496880cf2836329ca2997231b8e5222ac4d5892aa2428cb9d915922f6585c97b8e7b200e1b8c801902f24fd56265e486250c423fcca2780f9077a2c644588e6f18b252bc9f98b431056126c5ee8867098e290c90f8c19185e22dc51791b9270a0ecc5638e572b125cccb308d7d276e4a0c97b9107218e478c7f2973b0f625a2cb28913517a213ec04980951f5e4b448ee8ca72856515c75582812b623c4417a91132e1647547c092ed2d5a39d428882371e061d1435f86cb1f4a1be486d91f31dfd515e7378867077a03e41d99733250622dc04a809325a252dc55a8ca7270a2b1c62c94af27e62d0c415849b17ba131c9ee8a43243e30646178cbd145e38a4a7c8b030fe61fe4067941b28ae60a4a2993151cfa) (ReplayFast.packedGroup 6 0x35ae24d882b28ca1b1c30b88670b4245f47ac93ef1fe6214440585c90b9e35ac2f8557da35a2d0c74d8617295e22dc45a8e6f10ce55f4bc4907521964fe4bc85789a35a55e460c8a2f2372290c9ee8f1b1f0a52bc55a91712d1a5f1c8d491c91d36431458193c92c5e551c7d788b72192316445a8f991952338c65e8b17305259bc5e996e52e7e4ef4bce8bc920ed5e4635b88510cb239c2abec82b28ca185c43384c70b423d647f9957d10153a6e8d68e9b115a52bc2d097911cde218c048882b098e5e2435985732daa59aca7a93eb0e1a5534b9d97092b623be2b93c5f50bf25c9a74dd4af1cde46b474d8863112e495c387870d2db21c3cb9a93ee9d375e440488b43062a39bc43191ad19c652bc65e88b7145e46e462c82eb230a42541408c191d3622c458c8f0d086a01d40e6967d2cbe2b1c72b8b032d9e4dd4a278d7d1f0a2c2c8e084c717ba5cec83591891ce2491cbe38b211792585c73d8ab50faa3f3c9df94212332329cb1f8fe71f5e58ca74dd791235a52bc0488e9b230a0c5484a8bc91cde54345ee82eb05020a14a5d8617295a218c4288c19112a224c5a190d5156a3bf45178f2516062c2cc06924b23723e148d491d7218a39bc26391ad295e31644318ce3185e32f445b8b17287e5f1ca1096511f5e4bfc9c091dd17a22f94bce8c23241630dcb2792d529b64cec6218c45264a5cbca37966f0f5a1e9cba891f12eea46f48cc8ca72abe2b1a77ec1cd0cb259f49ba8e70aa1b02448c28863062a0bac30b8851212a5434b9d96170dc6131c415849b0d8e519477e956d1e22202c32887cf20553a6e8d694af2f2239bc74d91c30ea21d3c788929b21253a6e04883151162073494b8e9b05d53c3645881cd00ea582421a831521a65b0c7864e9ba89e3a6abc8d4af27e65e42acfcb4327ba290c517931516064682b02d60525a159c66678cd1265659c278dcf1b1cad5e468d68e6f295e5e448d68e6f2b3e3164a578bdd2f3e22c458c8b4327ba290c6718c2f197a28bc8dc97e318324084bf18c191cde131c8d6959f18b22f74bcf8b1911622d0c9ee8a4310c6338ca578cbd116e28bc8dc92cf03963c6c0758ab516064edcb2b8f4b222a4ec4aa391352aae49dc76b8ca720ea4134aac92971f723992810cac71cae4084b308d7d276e431c8839547226a555c93b91dd16065b349d88ab51cfa2f4c859920b1846593c61b97a724415e46b6688ac9f73513c0169369026e56e276bcc2f23ba3b5c61190b32cde2cb459795992cc65a1c349946f23e23ee276bcc2f23ba30dc76b97912c9e46f4b3794db2656598ca3757e3a35a39bcacf8c5917ba22dcbcf88b116322d0c9ee8a4319c652bc6178cbd145e46e47d982fb2fc62b1c72b90212cc235f49db90c7220e551caab927723b22c0cb6693b1156a39f45e990b324164734b2792d52c8a4ef465390751efd59166678cd121e20e94b2257e385f63ecc737959f17ba5e7c58c88b116864f7452194af185e22dc51791b9259e3c6c55a8b03276e595c7a591152762551caab927723b25f8c581932717ba2d0c65391e5179237ea8f2d1ad18b22d0c6718cbd116e593c8de8ccf19a24cac83883a50fd64f9c9c6966f21664b545e491f6ab3f46b473794af2b3e39bcabc83112f3e22c445b84c723ca41d486593f905d65cec35b9612a3cb46b4737957918322d0c51791b9160647947ee968d2f8e44348e4979f11624f74a5796cd156a4204aa38faf1632290c8d08c5919c630bc65e8ca7293a0c4445b979f116210d473790eb03963a048908ea70c4a45fc76396272831448645b979f116210d410880d107c644840e580eb1b223a0465391ad1cde55e460c8b43145e46e458191e51fba5a34be3910d23924f74a5796cd156a4204aa38faf098e31641888ce3185e32f45e49415224e363c2a294370d6e5a5c387870d1fe656c474556979cde5e7c45888b7086a084418891ad098e52bcb668e81039603ac06883e31b22448465e8c2f19c63164abc8c19168628bc8dc8b0323ca3f74b4697c7221a47249ee8ab52102551c7d78bc9282a449c6c78545286e070c0df86b72d2e20acab3849b1e22178c7558dff1cca1c8c9ce84fb0a71559e403880b2ace56a41408ef326024e74b2e97c109f650cc6f593c7233a08daa4ecac7293a39f45968b2f2b32598cb438bd30d2651bc8f88f18ab3f5b344565613850a584c96886e30faa3a94ad8959ea86f03ac0e593d1036e05cc27d8ef305ea50dc7fc966d1b515b3641585a12a3245f4b669042a93b329c60c8c59179230bc5e89415224e5b94a4e8c43188a4c94b9787ad0f4e5d448f88e691d2a4ef2a4ed2d72c9e46f4a6d8ccf19a243c461b87eb1cd25272973c82b0b424b9c7f99042af3f39bc8d69465295e1b1c5a18a4310c6338c65e88b7145e46e4263861725365e7c5ee882b1fe65b544568ab51e4a45c4b2b8f852d1a46a4be391c92d1649e44498895254a2c0c926931924ee433c143874f107e4fbcbef902f1e223c3c65396b7101641d4751881305d6452cafe90f4afbf555c94d94651fe63164363874f27de40bc7888f0f2d6e5f7a867d29b28ca3fcc30b886310a219a432c921b1ce21adc90690cea54b46b4a578e6f28ca185cbcf929b1fe649e444a8893145e46e441596d5156a3c947c291712d1a46a45a197c723925a2cb2b8bdd218a))))) (q (q (q (ReplayFast.packedGroup 6 0x7f47cc8ca909ae21fc1368fb305f632f4b0798130ee649bcb0c92b1289a58b4764955717923802a57d4af27e6468274dd58f158d46865a18a2f237252bc8d097b31f0a46a474d88ad0d6646b445b88b5209a39bc43384c71f3232a46718cbd1792475cabb83150122552c8c29771212a31641428c191f9a46b48c294af115a39bc43384c70c2e3d64a568851112a224c41585a109361b1ca328ff31016413cafe8f9b0be21944ac24fcd91622c649a5843500ea0734be38b032c12508458597531f5e2c84b9d93db1cf63f349c6962f17a2449cb7293bd1d2a54e4ae4941327ae4e1c991554baa962c64a578a2f23425ecc45b8e9b116a39bc45691ad2aee2c0c5858b2128922d0c8dc8f8523522f248eb934b2f8e508445880911f3232a46718c2f197a3164aa68c191f5e482443395f4a41354e4ba28bd1224e5054b72920920be59bcacc966328de4b5c8de4f9b9f361ebc7ea554ba95e46b48d088ad2a9639baabbcb43145e46e4a5791a12f663e148d488ad235a2f248eb90e1156622dc74d88b51f3232a46718cbd1486595c9ee957718b25a34be394212afa46b48d08b43145e46e4a5797b31f0a46a44568bc923ae290c9ee8ab32cae55dcb4697c7284245f424d8e6f105616848708e9b10ce32a445a8ce30c2e4314363946524ea3d647f9874f10162144aee86590cce46bc99755dd98b22d0c45b8f99197a2c5c9c08bd12dca6054aee905f2cde2c0cbba557d91622c648638bd12dca6054aee941520be5cdca708ac72b1e2c0c6fd51a1a34222dc74d88b52afa22c48d69311112e41d45a18435163241347378867098e3e646548ce3185e32f451791b9062a3c3403a91852cfa597c0e69095158e395c58180f72db6513c9ba8c191afa4edc58593db1cb639c4be38b211f9a3f3cb45980728de3ebcb1791d9226a443a8d0d4af235a22dc74d88b52afa22c4988889720ea2d0c62c8b19209a39bc43384c71f3232a46718cbd145e46e452193dd1e364d2c9db8b032f8e5fb455a8f4b2342551c7dc91ad2622225c5a1957d145e46e452193dd1e364d2cbe393b71d3652bc73788b1116e22d483a97ed156a3d2caa38b1916064684b4791ad2622225c5a1957d145e46e452193dd1e364d2cbe394af116e22c474d88b5209a41d458193b718b22c641e18e6f10ce131c7cc8ca919c632f414388452ad20a1c45b9075086a0f0c826821106225c4415f807329764b4401693af26d243a41298d951d4155a61758bdd2d160c2c1899449156a3d2c8d092772aae55a473e966f158e3f2c07581cb2ab24dc431f8fb71cca070c752802d2b1a577c9f7568f98b2219c2638f991952338c65e958f2af25cec5638c191cf639f47d78bd317925b94b47973f27793ee65ee92772aae55a473e8ac701d655647328fb92bed5fb641584c70b421accafd97ed289e189494b8ff31e4e5f0abf6d1890b9a5cec7b75449a2fa57ec9f75311a95e4fcc45b8e9b116a55f4458907516862c647cc8ca9235a338c73794af185e32f451791b926223c3403a81cd158e395c58196091afa4edc58597c7164251245ee97ed295e35ac8d68e6f0b423d544339690afdb5a2c55a91992fda49dc62c954d183244d48ee8d652856308c8f390b323de3c8c92191b119b659d4a8892d718863114992972f0f4e605aa24d6cf28914c46a5791ad1d362d0cabe8b19116e22d47cc8ca919c632f451791b914864f7478d8c5926964edcbe39311156a3d2caa38b031b0635d4a579311156a28bc521957d163222dc8d68e9b1606360c5a191b927ba3c6c9a597c7276e3d2caa38c59116a22c47cc8ca919c632f4864958f2af22b1c60c8e7d1f5e2f4cb7292092f3a2f2483b4d7597ba49dcaab8bc91ae94c46a5791ad1cde35ac7aa88670b425a464278625212535ae45b8e9b116a55f44589075230a52bc8d68e6f18b22d0cabe8b19116222dc74d88b51f3232a46718cbd145e46e452193dd1e364d2c9db97c71ad62ad47a59547160660a45e48bd12dca60549048d7517ba5a44ac7979d158e39f483b4d7597a235d26b5c74f0ea23c44afd9092aafb52bc9f994af2afa024418a8e9b0c2e22dc45a904d1cde219c263882b230a4254bb88851050a52ec6b5931128a602dc81597531e9a19ec3258651005a5cecb8491572b714c465a18a2f237252bc73791ad1d3622d445b904d2afa185c4338091230a21446b58ab51e4a3e14bb8828529762c0cbf297c71616470418a909518324c4462c90c50786131c7cc8ca919c630bc65e9431162e4e04aa38faf1d6a22d48269771050a52ec0488315212a461430b83c310ce131c10896cf2e764f6c92c92f71cf65e948468e149d6b2f7489a955723ba55a4b9b966f25ae4c94b97944d2eea46645638eb5242a5cc26b5c091062a42548c2861710ce131c35985a110565614a5a864b0ca217042f8973b092653daa18c6592d4e39c435b94309c2b3f5ca0fcea1283e3ab470a554b8b42219caa58f590ea2424aabed1ad18b228bc8dc8a4327ba3c6c7c291a9295e1b1c5a18e9b218a185c7378867116e22d47cc8ca919c632f4abe8bdd1ad62ad48b8968d2f8e4724b458b03279258bc93b95572ad259bc8d08b1720ea48342da85b30b5a3edc9f79790a41b483430b82870e9e0bac90d948b0cae072c9b88e70a41b214433386590cd249ec738921b2419) (ReplayFast.packedGroup 6 0x1d2c431955d26e6168440c88b1098e1acc2b9967720d2523caa9882b0f76126c73094eaaaa74f4431e811d023e57b43ca8f94a99f20644318f9f0d6615cca8b948f1e16533caa9928d1d46121496f53739d9222c4457958f26e63ec4843c8ad1032218c26396f50d6615cc7858fc7ab6218fa9b9cec916324f745178a431e362b24b309061164222dc45888af03964dcc1f194af1f6243045a191b926965f1c9db8c59197a03ac9938b031fce3f1caa3908719c655e460c8faf17922f4489391db2f425464a27973eaf432ad49f1905f184658dca888ecb2a4647f4bd096052d0e329caea93c4a10f22bc0e5937328e2421c19f97f09f6355e44594e879ac60bec74380f7012a00b49b48fb1048e456a6b1c0931ac53b26a5795011d91416eaf2905a9d9355e445950f7a9b6593a843c3bd2aa2421abadc8ad10321acc2b99493210a5d6c87b5499ad7a1bc4a4c526fa4de52bca808ec9219222b4458874b1eaa22dcb6e88b510ce3e7c8be8ff321be5c4c74f944f0de25af445781cb01a24d7483695872b03568445b80d1057a56047ab50c9a4de52bca808ec9116e5b7445890c92766073418c8091115a1acc3a58f55116a219c2638f9f1d624de4b688ff71b4253c40868f6f1cf6122424294811d3e3aac74e947d1b193ac645888b52b1e22ba9bcc74b1eaa464a9d9c8b7219249bca57950111620c6404896dd116a4ecc9bc8ec9115a1d2c7aa8eb104f651748c9c5a11f3e424a864d0c9168649bca579501145e46e47648ab31e4a4d2cbe393b7115a2c6445888b72dba22d47cc8ca9218232f4521965727ba418462c8bc9164250848c98bd12dca608cabc8c19228622bc56390e129c241dc7c8914119c5450eac788b49f2b3e548a14ec99d92484c93794af2a0222c43a58f55116e5b74433960f21be5e6cb89944f2d7e3fcc7dd94b90de25af27ddc8b1039a22d41e188b7115e3eec06896c31e865f0482096a71fe207cc7e88fd7040a3a82764d2132dba22d493794af0e963d547cf87bb1fe63b249bb86f1205e3c4474f91d510ce131ca57874b116e583c849877901f20cac9078e2322853b265a1926f295e540451791b927ba290c78d934b2f8e484c5ee8ac92cc222bc9938ec92aae4edcb459277163222c458197632dba22d445b935d19c63e7c3a58f5518b23fcc7cc886721be513c5e48bd1262a47348328c2522462ad49f4973e9e6722c479996cf039a01d482692d1050a4c84b0495712571484e909926f295e54043a58f552dba22d445b94a1078622c4433960f21be5c4c43d8877289e5eaca208f9f10ce131c3a590931fe63c4480786f12ca64e0c12f8e851b3208e49b695712cda1e3c7b78e972e19484e93794af2a025b7445a88b12b1e22bab6ed26f295e5b743a592132dea5794ad856f5915a1accb7a56dda95e49bc3a596dd116e3d549099503289e1894b0094af24de1d2cb6e88b12426513cb2f94af24de1d2c43396dd116e484cbcb950310ee21ec312944f1eaa4ed2b00cff32c025afca9d90d3115d580631295e51d3e3fcc43b887b205e125cb0087bb0e96219c4589713289e072c06880eb2a9e501483692810d6e3b1c29e91d10a8e4e5c9ff94c8ac0322bcb8796012d7a1afc9ff878723a1510617d88b7288207f473c92051e720bd412282411b294ed63dd95e51fe654ecb00902f077a03e44098817276a4e5caa8917b28795e5e45b88b12e26513c45781cb01a20f8c07597971db24fb4be08de5280a58a46da8f3702ae0454089961d040e3facaad823eaa7754eca5c5487915e0344a4357cf8fd65f3aa4ccf9f29315176a2e88aea7670cac1db93b3021a44ca799c09126f25b3c7999706a8830f0c17d9379288236ecb82921da43a5a9a899cda1021644ca767c8191d9d49be93780912a9a22cab6ec87f0c2e2132b9fc8af039603ac6f2811703753666a5c86f12d7a3664b29554f81d6072c1de8f5f2fc2553a937d26f163222c4a578f9f27ba290c4598a2f2e7e5b74a578f9f116622dc90891a511664844415849b295e3e7c17d88b70b423dec45a94472cd24c14b368ea90216033c0b991812876454cb2d51a5915a469445a90751e015b7667196dd2af24692b6ec8b519525b744568ab52cae2c0ca8f8c1b168628bc52193dd1e3646e49a597c7276e3d2caa38faf163222cc45b8c592af22f7489a9251184642cc73e8ac71cf25812b9fcb43145e290c9ee8f1b237249bc9a597c7276e22c4a578c1b116622dc4578ac903965984830973f240e22bab9fcec5115a2ad49f1979917a62c0caa396e5302a5cfc808975f213a0aecae49812a02322cc58c8ac919c622dca5793dd1486306c5a18cbd145e22d46538c592af2404461196831d6659148fe56dd9f3e22cc2d090930c42604c84e51a5905646943108ff32dba5af43c4960eacb74174b2d4f7b9056469440c86211fe63deab02d04d1162072cb024ec5916222dc45780d1039610d4a578f9f116645f4762904d21ae604ca2786212b925a54be08ff300e6561ca0995a12ef259649794ec5916222bc0688435116a469440c944f0c42572482596772f823de47f982bd1d8a583c9d397792df9435e45990d7055e5d7a937cc1b145e46e452193dd1e363e14a578ddb15925984830968d23522d0cbe391c9116655e4b458faf17ba316445788b70c2e469445a935d19c6)) (q (ReplayFast.packedGroup 6 0x126c41585a105f6524c3598f9f0f7615cc43288192d6a463c72886ef0e5a1cf4902975aa9333e7c7f994989ea722cca49917d0d6621fc30b8f53242e20eca08c4d711661acc3dd826d2822427c26482d5055e430c95892db05d651647514f79916e3d7c45a88b305f64e040b99161a09a45827a9d4ff1ea63de42b386449ebf22dca578ec91ebe4e04359926f22fa47fc83888650ae6072c45982fb112a224c7cf87bb2962211431095b11fe61bc492f84352cba4224136958105661cd49c997b4a96322dca5793810d6645f48ff9071039622cc17d9493211209b415991309ebf41c440c88650ae652bc93786b31f3e4e0445b94752cee3d7ca5885a110565ad4b6a92e30c423fcaa58c8b7295e49bc76493810d6615cc40c907110ca51d4b3b8f5f19c6329c5178a4327ba3c6c5818b0b22fa47fc58c8b2118b246e47c28b4323825f94be3968b18363ebc4598bdd197a2b24bb196611f162f24a588bd11c9e4c5461192ef1c3947fe43285730c2e3d4c3224f5faa9e3d7a838c8b3295e524ca2790709ea753fc3298f531ef141c645982fb04da5d7c15791309f8f218c3598573098e3f1a999d33322e943c6727942b27ba290c7648bdd168652bc65e8a2f25de5a74a888ccf19a243c4995952320e247fa70ed69d2c9e59c472056b58d665ad27afc1cb0f76200c0828f5f1c3a4b1c72e922aa70352bc458950116864f745178a431e3652bc76488b11bb62b24b3090612702431458b8b032ec659bc5e991b91f0a50fcbe38bdd2aae42cc8e691a923925a2c93b88af197a22dc4598c1b1c9e308c977973711662d0c9ee8a2f14863c6ca578ec91162376c564966120c24e048628b1716065d8cb378bd323723e14a1f97c717ba555c85991cd1836308c97791a923925a2c93b8e4f197a185c35993f7301a5fbc43294ff18b24b24b278e41179247dab9bc8b519523e64b9b96e1a6ba338a764c8b71d925b8445a958f2da2375c14388b3098e219c799926f116e5b8445a958f1bae22cca57886720025b4414384c72ae21e3c9b690c118322c0c62c889511263e646548ec9163222c45a18cbd145e46e435995fb21ca1684bd98e7b0122597cb67967d289e3aac95194f70912466abd9d7b326964edc5858bc92f8e2c84a108faf1de21fcc40a8ce3202e58bc5e89127278a308c82f966f1ada54e2872c8b72dc222d4ac78dd7116652bc43390012da20a1c263957121ca4db473d90c118323b244588b0318b23e646548b19168632f451791b9115e2b24a4393552e9e49846be8ce315664e349db97c723325d54bba95472cde2f247d78bd3224e439a799cf3311593bc645984c71de240247a3558fab1e3ec445696e12e4e219c26394af0e9622dc45a8ec911620c44865904d20ea0bac48193db050a1ddc3bf87812d4e4afc9b4944f093a5a7aac7cec92dc222d4458958f115d3ec6abc8c19295e5c9c8608b431d9228bc8dc8a4327ba3c6c9a597c7276e2c0c45b96e1116a31647cc8ca9163222c465e8bc928423ec47d78ce31d363b2445896e1116a22dcb938fb1227a41d4bf64e9b9566595cc14975517a2449c9e28c2320be3a6c6de5727aaf222ca89ed58f115d3ec645b96e1228222d2873d05f21cd5b86a5796e10e96218c7d884f709f6131c18895e5227a4f6ab0bd2f91c0e4efa8e2c2f9238937fe26388630e96513c98092bf1d1600b48178f950ef237fa8cbc4fb03963a049b89297289e465c98053738e96218caae88190b421acc9b986e32c2e478c28497271b914dce2639104a32f3a2c8cb56e1aaf222ca98ec8ad10324a74359931d09125b827d8d4af1f62375c800936d2da20a1c45988632f1a55749b98fb11d9222c4b2f96cf02e65d4a9b9c8ad26e616849a785731dcd4dce6b688ae9f633ec49b99553115a5b34a8b9141116d43de61191fd2c6e43da6d0d4091b41545eaa99373295e3ec445685a11032218cb7a86b30ae659dca8b94cf1e16533487c95b12c921a24ba45553a6e63ec4aa98ab52aa252bc8608b431d9228bc8dc8a4327ba3c6c9a597c7276e46acb2b90c72a8e22dc4588e8718323ebc5e4912723b62f443a588632aba2c643dd849b2e2a22dc7648e812c095c565639715295e22dc76488b11d0e2f24263874b10c6557460c94a119c6430462c8b19168632f451796372a223b2ca9191fd219641d435b973b16065e3471393bf292a41baaa8cca71d92554c55a93731f62218ca57874b179255e460c955d2aa2338c8348a2f14864f747648b192aa62ad4b2b937324de22c4581951f116e0f8c07581cb01a2364476c955119c652bc7d890c1168646e478d934b2f8e46ac8638bc917a25b949db9547302a449c62c8895112632f4be793c518463a5421a97ff1ed23f2cc038df12c3a0e7cbbf5069958e28bc9ee8a4323562d0c78d9657218e46e49a597c7224e2f44b7293b72a8e6054a5790c124de316444a8893163232f43dd849b2f9e4f14b8acc2320be538498992f924555546a578fb1116e51c41a09551098e218c3a595e506225c549ed8ea5227b1dfca624e659d023992be7c49b0f76333c668932b2f9e126c3dd8ccf19a25484a6b932b236a1fac80286bf211e477c3d7873f2279554ea578fb10e96218c45b8ec91162554c743955d26e6131c3599069291e3e7caf2917d0f76126c96f94eaaaa755e476494af1f62) (q (ReplayFast.packedGroup 6 0x477c3d7918720a541e667190792c2e3094b1b95112a4647f460c82fb18b2430444a8893278a5f3c27d826d05d9585e5638ab5115a4f745218bdd168628bcb0b944f257e2c0c43b8f092236503c73e97fb23ed585e563849b0f764f745218b43145e585ca7091f717e22fcc70497fb0e8a4094a7586bf1cc2397c8478f6d212d41e6415849b0f7640dc37787f126ed553e45b926f295e5b8472888ad2a022ad49ee8b432cae3d2c76488b52bca2f245e88a2f2372290c78d8f8523565a34be38bdd2aae2c64458959f239a329c8d491c92d1649dc2638f9f18b2225444990c1197a03ac0e596432f9e553ca5788b524de22dcb708e51115a224cb2b8ec9112a579407595011162072cb2197cf16322ad4581982901a24f745a18f4b17922f4451791b914863c6c7c291ab2d1a5f1c5ee95572b3e473465391a923925a2c93b849b10ce131c62c87bb197a41e4671969d184a3844415849b2a021eecb4388b12cc60bec0e58f7f2ebe025415d90892b924c0495f81f10f1240749024e11acde47dc7048e112ff648ac70685711cc658b4815944f214d553e60c8c23278a338c1de954f29ba5f84a2781752a4a4dc47528ec2a03b4074396511b97ba538488d9174ac87131c27d84f7205e590c9b88ed2acaf22dca5796e11ca222b462c8ec9218228bc8dc8a4327ba3c6c7c28ab523565a348d48b432f8e4724b45965717ba32f445793e301d65e645e990b324ee555c8e691db261e306461196372a223b2cb76935d19c65daca9191fd17923bb2b76ca2f1ca22ad4b2b88ad295e3b2445b926f2dc24f7452191ab115e5e649f18bd3168646e478d8f852d1a5f1c5ee955721664734860930f1832308cb1b91a923925a2c93b91db18b25444765950111622c0c0e5932701d62c6444a8893197a22d465396751792448c8fe96ed29b63f246718cb10ff620041de83d72a9e331497e94dd2fc235ec78b833f26e246d47778dff2e2d4c3ea5796e11ca222b445b88af2a0222c417d930f2ab24582987c8af20f2338c5178e51156a595c45694af1d925b849ee8a4323565e649f18bd3168646e478d8f852d1a5f1c5ee955721664734a808b0323524724b459277264e2b2458c8c59218232f445a8ca71792448c61293c5261e43c283cc8b726ba41e2b70ca2f2372290c9ee8f1b1f0a394455a91ab2d1a46a45a197c723923b24b458c1b1f5e22ccb2b88ad17ba49bca578cbd116e3164b708ddb1e962c6489a8fb5116a32a47cc8b032762370c45b8fb5116a394445994af2dc2376c45688b105f655648b04dc3958e48cc73e8ce32166370a7daca2f2372290c9ee8f1b1f0a394455a91ab2d1a46a45a197c723923b24b458c1b1f5e22cca5796e11bb622b47a591351c9e2c6493788b718b22254449965717ba32f47da964f11663ed472894af2dc2376c45688b1116e0becaac9160ac9f2b1c9198ce317922f44acf8c2325de593c7208b03276239f48fb8bf31c22603cad352339bb622c417d880106565af46b193f1246648727dacb43145e46e452193dd1e363e147288ab523565a34be38ec9183652bcb708ddb115a3d2c89a8b1918b246a48e4968b1f5e22ccb2b8bdd194e3ed45638b03276239f48598c231c3a49bc72888ad18b228bc8dc8a4327ba3c6c7c28ab523565a348d48b432f8e4724764968b18363ebc45994af2dc2376c7a591351c9e329ca158cbd17ba3ed45638b192cae2c0c9d88e7d2166308c97795112cea47ac24d882b112a224c3dd880310020ef4b5e94bf0dde603c81286bf2a42336c8db8f2b248641ec66b8cc5196239045e495a69c3b338c5e48e1cab4f569c8375521aa42477ca48873f006246d27dacca7168628bc8dc8a4327ba3c6c7c28e51156a46acb4697c71d92306ca5796e11bb622b47a59135163231648d491c92d163ebc459965717ba2c0c83c93b119c62f247da8e1cadc322dc72888ad18b228bc8dc8a4327ba3c6c7c28ab523565a348d48b432f8e4724764968b18363ebc459965717ba22bc9f19799216644d46118e4f25de544476596e1168628bc8dc8a4327ba3c6c7c28e51156a46acb4697c71d92306cb2b88ad115e5e6489a88b317ba4f8c8598c2325de46a48e4968b1f5e393c45b8c5915920bec65e97e71f324d7467194631c824df4aac9160afcf2d0c51791b914864f7478d8f851ca22ad48d5968d2f8e3b2460d9657115a22bcbcc913511662f749f190b3184646a48e4968b1f5e31646538b032fce41e46718bc91c395b8645a96e12ed53bb658183c310ca22bc9938a2f224647dc58c8bf117e638247088617301a41747768ea2a6fb2c0c51788b1162e185c862980d26f941e672888ad01d649bc45b82fb295e3e7c3f987fb10020ef4a6e8d632fc254949b48ea5005a41e43788e9f1cee5aba728cb43145e46e452193dd1e363e1458197e52f8e3b245ee8e511792594426395fb295e1d2c86091c12d161acc7cf9381197a22dc8be950120b63fcca4c8c591d3e2c6445a8ca9115e2b24bb186f1229e38ec7c58f9926ba49dc5e88ce3262a47349e28c23184a30643b08f6f09125254b3791f71ae64eec8ba8ab31cf2581270ed2ef1c9e32f470e88b69ca3394493794af11664e0445b8f5f116a3de47a981cb05f6422413682bb05e9394645788b7295e3b244598e05116a526475482fb22c13816a4c86211c0a) (ReplayFast.packedGroup 6 0x550c3599167267a43bcbf78bc92c822f44a7c8be505d65e749058c232a2230dcb3a976f29b6310caeb9346aa8732f445b8f99145e46e4c018a4327ba3c6c7c28ac9234e4184b468b432f8e46a4b458f2d2c5e49dc89a91dd2856479caa688af17ba22b455a93e3264e03acaaa90b32a86308c58b8d792a815056aa68283116e10a445796a10c2e2194a0a82fb2a3247643599493103215ccaf0904727ee44c426484bb05a6454489b94752cee100c20a8401256a51cc75684911fa24d1c9728f5127e20ac49709055225e56841e894131d9a5bdc7988e2b0e1a1cc28ecd51918365054c0188af2d422d0c8628a2f14864f745818f2d2c5e538ca798fb3185e46e478d8f851592469c830968d2f8e46a4b45927723b2185cc0688652a9a0a0c45b842919c62f7465e88ad156a4f8c07590b31846418c61b8ecb244213ec04980952446359c97894f91e26329c8b7967527ce54f475697eb1ea21f0416482c518b20824b118ea12a4e01b49be9666aa7b3ecc6718bdd2a7a3eb483e91faaa7b5ff4a9e97f7194e4f2c66d8cb12f715466a0a9803115e5a845a190c5145e290c9ee8b031e5a58bca7194f31f6630bc8dc8f1b1f0a2b248d390612d1a5f1c8d4968b24ee476430b980d10ca55341418ce317ba32f445b84c72a3231644568ab527c6544499380eb21663b2c91084fb012602549118d6725e253e47898ca722de5904bfb967527ce516c8f586b70d6a2f249e881bb23ee2c5c8418c25233e5a24aa05221aa925532a0ac8652a9a600c51791b914864f7478d8f8523522b248d390612d1a22bcb508b432f8e5a2c61790c50c2e338c5ee8cbd116e22cc60c8faf17923164b288b03301a546479688ad156a4f8cb17932701d62f4c8599135282a482c61195111d9648840bb95f72eba5fdc27d90750d6e5fbc6538e7123ee59d432c864d0cae47ec8f58db12dbe550444988951ddd48865818c2f30064f745218cbd145e2c5c9be922123f65ff4a93920121224e92796cf1b1592469c8308f2d115d538e5ee8a2f2372290c9ee8f1b1f0a2b248d390612d1a2d0cbe39557226a538c60d90b321aa4f8ab45d1c92d154706be391c12d15535ea6b93cb271239149fb86bd0d6a3e4a796cf2d1dd64f22a3cc8672a9a580c44b94789c6b22cc4388e349fdb3a747f69506a6330cf4a38558b898e1ec4ac54f25960628bc55a8f2516164c6445655cd8f1e1ed43d795ccae8322cc26397412add556eaad91489b5b03e46d6576faede22dac01d8032a9959ae45688b310e215ccb3597090c7960762e58516af733314bdc56f5915a131caf296f52209507679f941d30393bc645688b3103221c4778533397ba4ccaab2cff32ac95536aa693f32bb65534a5788b30e96606aaedd5db1aba52bcaa68fa7116a22dc45795db1cf258126aec8ad2a9a225ca578fa7116a22dc457935d22fa357476255dbaa9a576ca5753318c2e19ec998554daa9a53fc4568ec9295e54ac3109498aa5754aca5796e110ce131c3a5809127b64afaa95c8b305f654acb70554daa9a32a445b9087115e31649ae8ce329fe2acc5178ac923323e64b7080911e4a22b47648bdd168652bc65e91b91f8e4304a808b1926964edcbe3968b16065d5493b955717922f44bd691cd278a308c18a909518313f1eb7088b305f654aaaa6d4ff2dea5b8445694af2a9a57947e3554d91660beca955087a9fe22d4b70908711660beca9554ffadc252bc04894ff2a9a597c0b9944f2d7222cc3a584c710ce4f6c95f56b99cf25ae2aa6d6e1295e22c4a8088b305f654aaa7fd6e1295e024445a886529fe597ca27954d0e96131c95f93db862a1dfc9ed554dadc20244aa688b2a9ff2194458950129fe22cc14382fb05d95b8645b94af2dc239444568c591d92430451791b914864f7478d8f85156a46acb4691a916865f1c8e4968b17ba32f4a808b192cae3d2c93b954f1f325af46719233183244d48968ac71c1e44b4a5796e121822d0c51791b914864f7478d8f851ca22ad48d5968d2f8e3b248d491c92d1649bc3a588ad2a02595c7a592772466306489a91db2d7a338c4158b191162219c7cf8c59112a224c5ee8cbd2bca55747888bc917a2585cacf90f69c1f32a49e28c232166383c73e512da95e5b8472888b7115a5404b2b954f078622c443384c701d6072c83a96052bee4dc4016912d289e04dca775233916e553c72894af2dc222b4a8088b105f641d47bf56bdaa9e3b2445b926f295e5b843a58e51115a595c415849b10ce131c44a88930f76200c40080f926ba0cacb5e872f24665c0437786f1204a4a0c35f8fe523c61e4c3bc9287298a494c27b91d4aa9f2d0c51791b914864f7478d8f851ca22ad48d5968d2f8e3b245ee926f295e5b8445695012cae3d2caab91a923925a2c93b882b163222c44338f9f18b2225444990c1197a22d465395e51e222f245e8959f239a476ca15954f20f2553c563926f295e5b843a58e51115a316465390c1168628bc8dc8a4327ba3c6c7c28ab523565a34be38ec923524724b4595012cae3d2c93b88b52bca2f245e88bdd2aae2c64acf91cd23b650ac7cf8f111056126c433889511261eec65e87f3100240dc3979025301e1afc5818f091cfa569c61296372a2259d47e488b7295e5b8472888ad2a025294b2b4fc9983247f4a6d8fc91962331478b8cd12656)))) (q (q (ReplayFast.packedGroup 6 0xbd495a87912ae15c466ed954d1f7e22cc26388670c2e22dc45a832d2c0610a41418da706224134b8893a31e3e0bd404a94f926da55c478992f71cf60b6c3d694cb115a0f0c82c9693016e507a6edccbd116e3efc45a8f99300622cc62c8ca9267a376c6178c19145e4f745218f1b23723e14aa68b032fca4fcc5a191c12f8e561455a8f1d1e4a44d47d7942b23ce2f7430b88ad2aaa2f2499a946510565f747f98ac70506126c26388672c0647b4bb2940726264be49df8fbd1f861b1cbab93912ff15d9680d8c37238e5444b3a91db23663cacbb68cd72eca4c6aac2c82b098e185ca3286b30b425614afd9189212619e433f8ff3112a224c827880b272e562cc0e5555916e22d4826954d27e603acaaa94f91e0a44a6aa68283116e22d482694f905d60c2c18983c31166131c196960322c25cec17f92f722524adca82939f0806456299ed54d1f7e22cc2638867116e22d41969603115e4cf48578f8f261622b499886b3216a3754459954d116e1e44ab8946d22c13756a658ea309f612247b78dbf051e102c14694131ba942d6457933d1f7e553445b88b5065a42bc43f84d707c6185c85a900ca617553445b8fbf116a0cb4857930b1166131c30b960328f23a0407583c32aaa4ce47a48dbf1e0a478497b8f1322d245640e18f6f273e59b41ca83971fc53efec018fbf1bb64b9a9a7c8ad269e5e5475152e79166553497388b7067a22bc1eb969921aa22b27dfd2e72a9a22dc19e88b310c6580cc01842905063efc45786c722ee51c49d1821129fa369c18888ad2be20afc24d92e922b945de45992e71f7e131c30b9803115e1b1caa68283116e0cf443194652c064a6c8f68ff322ee13ec86a96f9115a4e446d682f526da36e28bbc8b3098e36fc8bb8e3527153efeaa688b7067a0f5cb4c90d511595bd661b91db29b646cc98d8f2b19ae5db2973d2e72a9a5bd445b8343068a53e478f56f5b0065bd436388b310c65534b018617098e4a6c7df84d710fe55747c7936525693efe45986172a9a4b9cc0196f50d8e218cb0188b7085208446d3828306225be49d182bf2be23b1c7df52b5a56a3a8c2be8676abe357c44595365891e382c9b284fb205e1f04a788e34adeb600c45792e711665534b7a90ae9d1713ecaa688b723123a2c8b594530906590494f54cb8d664cc4a654d67a3665db479557cb91265f2a973c8b3282a600caa6960328ca218c97388ad0506185cb7c8d66a7234dfc9c8973c9acf4a6c45984c723da359c94d8ff31166131c41586c72a121b8c92f8fe52e7a0bd2a84cf112a12202cb8591d509060f247ca8ea31f7a5e1a6b3c4fb205e5cec71a530b83aa109c18b930a9b4f553427d8f1ea51b59b494650af850642ba767d5e51d9d57c637287a723c542be45b83e30622084421490af2be20f8c9d197111b4d40565e4976120355ebe30f97ae9db30f7c0e78ed89b5f33746d751db99b636ba8eeccb319895b965e996e4aedb338cbb651b399c646ca7d7cfaf23b95baeb7591daade35bc461254279e36509ab2ed65d116135c66b890149ac335846b357ab82e65eaaa55c7bd295548c66b09230a82b600caa688b70c2e505443f8f9f267a09e417d9639116a105c8a896392a9a22d499e88af282a3f44aa688b730060cb413c8f9f09f249247728ebd2ba222b4075849d1d564da42148de09fa33f4445a5151915a1acc8a8960322cd45468a884c928221d544239085107a412ca5a95a9211550460fe9410ac7322bca0a933d05f6553413c98031f3e135c3dd887f0c2e2194b7a9639115a1acca4995e127ee44c426491511e621d5437897a2ac73600ca0a96392a9a22bc99e96f50c2e603443282fb04f21eec7e891a70d66524c2b99475226247e415797eb09f642528d3ca2f2372600c52193dd1e363e148d48ac9234e4184b4690c5115e505499e8b031e5a58c4b45954d2dea306c7d79639168658bca718e4f18b23f44653942b01d60bec13c8bdd197a2ad49f190b318464bbca88967523d657fcc019415267a55343dd8e452fd613ecaa44e458c2e22bca0a933d301a600c3b98e452fde55344238c592c7228bc52193dd16063cb48628b432c5e538cb7a8c1b17ba4f8c8598c2325de54447e88ca71f6646e478d8f8523522b248d390612d1a58c4b458faf19c632f49e5982723fa2f248fb55ffabfe185c43f886510ae225465398032c722d0c62c980d2a9a1eec6718bdd27ba290c65e97eb29ae336cae58cd7198a32c4720937d02ee5fdcbf78bc923ed58e64328f9f2c725742b7ac617301a135c3dd887f2c065794b7a80eb1f1e4dac96e533da82a22bcaa688b32c064cf445988672a9a580cc0187bb0c2e5794aae96f5301a03ac801936b228d4cf645a933d1166219c7cf86170d56508ca7297412ba14cf68b38fd11159459e43384c71f3e135c3dd887f0c2e45f435991672bf64cf4ac294fb25ba3a7c7f988930922573437892d90e553f4645b904d050610a419680eb2aaa53e478282eb06260c2c15c8fd1256e070c209950aa6d74dacbf590832c855056aa688b7282a22d4826955725e20254aa4555797ba28bc8dc980314864f7478d8f851592469c830968d115e5a845a197c7218a553445b9415116a2c0c796962f2aae46a4b459277209a0cb47cc8ca9050630bc30b8ce3197a22cc60c8867226a31648ee942b23ce) (q (ReplayFast.packedGroup 6 0x5574788978d245613dc27d9197205e4b7cad892970ad655cc75186070c06573431f86b50a1656f2915d40d30063e7cabc88b32bca3c44432954d2c0655747df88b102ee1eec24d88b7085648aca068f9f2af222ccaf28f112a9a580c263886529564fccbe5882b09364b7c6fe870f23aa424c40588931b36204cad48e531c0a3e52915d22b249e400c8418fa52066463c7f9974c9c0b1afc84757cba81a22b4415954d2a7e211cbe595791c09523e359948eaf1b5034abc954d1166580cbe584c710ca52ac7cf88b71f7e22c421587952f1a386475795710f624a0c37184f709f640bc9b9920528ee3c4496094f1231e09049594eafaa9a22ccb018fbf116205dcc0188b71d5e133c2a187951c323e94ab892830f824dbc90282f505de53e479b840701e65a4abe5c8652aba22cca5588ad1032168435985732f965ad487c9563269e3bc42fa85f92006133c8b197c4a81b22dcaa68fbf116210ac45780d1281a22d419696612d420a0c82681770396566cb55965d26ae5f34af988b3242e504c7548f89272a06eca2988ad0d6e4624ae2884928d536f67df8b191162600c9ee8a43145e22b45598dbd202959864578fbf30064f745218a2f15925984a06942725421aac45a95c109f222ccbd78bc91162072caa696030c3e39c4b3d8f7326da56b45ee965123723c6c7c2940123524724a1087af0f624d448608c19116e3e646548c5901a210ac65e81771d7a4404ae794d50d161a4c34a912511865fbca15882125fe479c96b95112cea476c6b38cd72636536c61b9759266a4b144568ab5264e3c52ad6d54d116e0cb47df88b1115e034421583e32b5a05dc8528d7f245d4a8645788b72a9a3efc458842b281a22d419680d1254205dc0e591011b12600c7df8b1915924f74457940d116a57044598b031ae228bc521966123062d0cba2954d116222dc0bb8bc9065a3cec4588177116e22bc0e595cf2b5a361cba14f3b97ba4cd465e8f9918b232a48dc8f1b1f0a50048d494272392551c8608c19224e3ceca1591e70396580c7cf842b22fa57ec74f8ff31d561bc471d963715664a5cb3f94f8ac6f2f2445b8f99197a36f480d96372a2259d48ed8d6719ae4c6ca6d91fd26663f4c9c64d89915a4a5c9e880eb2cfe0f0c6c480951b6a070cac890a91e92489c1f08de72d35361e1268d86ab83553445b8fbf2d5622c2a06cc5930062b24b3088af145e46e49ee8a431e363e147df9401163222c48d4954d197a22dca068c2f284e5a845a1817703965704b2e8bdd2d164b3c45b954d1f7e22c445796a1050605dcb2e886503965f34b559371012a59549ab8e1b1ac21054a0981bb2b2236d41e883e12dd14b3e4598c19259e2f244568ab527c65944993929727a203ac78a9761160644d48918dfb012a41d46da81c320363ebc8fd95112caa329c61b942b2e325ff4ac891eb07a20f84b6291dcade330644598cbd116e5bc48fd8c372e32471c98d95112cea47acbb691dd19ae4a2c900576da3d636bcbb656f197925bc2a06c8af281a3b3c4598871098e1aacaa68fbf116205dc45b81cb2b9e3b1c068842b2202600c27c861f112e580cba3863f2aba15ac2b890031eb645ac9fd8e2109063c1ca0e87752e393b3eaa6940d1d7a5522a6ad4d505760baaa06c8af281a366c7df8a2f30064f745218f1b23722d0c9db8f8528025f1ca068bc9284222cc43884c721823064aa688af116205dc45b959b039631640688ac908562c6465e8f9f2c063b3c459954d2c0621c47df88b102ee22dc45780d10856072c8808f75215a0cb41a294f926e13b3e5ee8ecf2ca222b455a93e301d64c9c94b8f151be6406c581911b1b12025489396eb2c6e47f4911951129b6564476597fd28ee47ac94192271c32329c8f8931c9b3722cc43884c71f7e22c4aa68177116e034421581cb22023e7c42388492aba366c456929727a21adc72d8e7120063a2c9fd531da636476c66b8d66a15b22bc45b83e3116621c4458817701a210ac0e591012b365d0cac890ad051e024c08380eb007e36fc98e9116a81b55347df88b102ee22dc45781cb2b9e09e417d82bb05e95d0e45888af039605dc45b83e31eea5d0ca09940ca6e34dc494b95b5115a4a7440c857328ea1224b1d53518d8a4d428c1cf1b23055db6bb691b31e4547768ee8daf23663cacbb68cd7247a480a7dfcfbf2a9a22dc6f09699116a358cb8894a31b415c46aa68de11f7e0bec13c82f52d3222d4b8898032b6e522ab4ccfbf05f6553413c8de105ea1f04aa4809509f6600cb4c86c7116e0cf421495792a6a4c1484d8edf1d52134c90b8617271e3fccb9c5699915e55346f088b707ae0cf4c019699115a5c449f2935d1f7e09e417d91132a9213ecbf5861710ca4a14359857328ea4b8a6f0cfbf2af255347df88b71bc20d141a194f92a91378645b954d08523efc13c82fb1ac23784a0a861725366034b9e4de1916a37846af9160ae7320ac24d9739297d5bd6bac96f4ae7b600ca0a86c7093655347df827905f6444caa482f51f0e13ecb9e84d31fe654727dfcfbf2a9a22dc45a933d2e2222bcc0186c71166131c43394652c060a0c8a095b7093620aca458f112fba5b4c17a8e531d3e3fcc9b6975709065c2ab88c8b526ba22da99ed80311664cf4b888f8f10fe135c6ed86c72a9a131c43386172c060a0c6d383111c16) (ReplayFast.packedGroup 6 0x20ac24d93f31f7e22c40bb88b70fe240dc7fd8ea901e6506c7f9945328b640b432086b72bda4ff40dd4ffb89f65534b0184c730065034141882b09363efc4588177116e10aca7c97bf041e3fec941907f2d5e43fc80190051fe63e9484192351d8e40cc7ed95cf22a94dfe405937f10263ef4c07966f203630dc8e395112cea47ac74180cf01e6506ca29945b0c821adc71f904527a2442492d4e8389f6329c5ee954d2c065264a068c59300630bc65e88b729f25efc7fd92831d064e6cb9c86bf21b6477cbb2504baa9a3efc458940d02ee21945e4929d2a7e580cbaf96cd156a131c141882b116e412c403881710261c3438795b11b623a3c83a8dbf2ef53a3e387870d2b621f047df8b1930062c0cc148c19293230bc51793dd14863c6c8dc940d27e62d0c9db8f8528025f1ca10964b17ba594478e93491f5e3d2c99a954d2c06131c62c88651056126c4588cbd116e329ca1592eb09f63a3c75480f328363fcca2d902d0d6e1ac49e881bb158e420c73e97211b5d3a3e27d954d2c06131ca069803116e53e4bdf8ffb25064bdc73a8e8f27361ebc6c54df7a8560bd46fb82eb05f24db404980951df639ec7ae94771d52033c079941b294e3d9ca29938d2ea2378cb378dfb2a2259d48f590931092516c98b86b72eca06ec0e79238a1275d7c60c9499185e3efc517980327ba290c78d91b9281a4fcc5a193b71f0a5004be38bc928424a74a9f964b17ba594478e93491f5e3164a158f4b266a32f445b90932de2189481696712ec95a8e14188b70856103483a835706ba5e3494b947703965a8c88e53fda1064ff2975cc19293230bc7df8a2f30064f745218f1b23722d0c9db8f8528025f1ca10940d2ca23c749a48faf18b250ac18583130f825534141849b163222c465e88b72f1a3dfc6df929725d60bfc73d81cb038a4efc563949b29c236be8f39764a3bb5c6498d91dd1b5e48048df8d66ac975534b0184c72932503443282831f7e22c445b821106223c7c17a964b012a4db49118fed1df65154b669476aebf5534a9f929d281a4fcc7df88b102ee57beaa695ef281a0becb018283116e3efc458842b2ebe358caa496cd062602549118e1b081a358414c94bb1d3a51dc902930d019e44746ef96e8aa7f4a747df8a2f30064f745218f1b237250349f98b43276e3e14a0097c717925084a4c8c592a9a22c40bb8c2f197a22dc4598c1b2d5655e47d99125194e2f74a1596512a7e2ad478e8f4b26924cd4a7995112cea47acb7ad6ab194e57bc7d98c5905065d7c6b1954906260c2c04a92231c363584a5d930d2472537cb7a553faa9a54fc42488b3281a21947df88b1116e1acc40c85732d6a51d2a9fca2f2372600c9ee8a431e363e147df9401281a4fcc5a197c717925264459957917ba59449db9421185e3ecc60d912518b2553445b88b12d56329ca15929d2bde0a0c4158177197a54fcbaf8d632a922ad4189830b012a3c747a5922326924cd470d8d6129e652eca88930d247259d4a6f91e72de94a76a0688652a9a20ac7df88b1116e22b494e86b3103215cca9f8489109251d4b6688b2a8eb5aaca3a92e32ced526645b954d1f7e22c4a0694990b6205dcbe588b52d5622cc43385b30b5a3cfc26385a1115a600c3dd849b1c1a16d4a42882b1f3e3c447338ff31d56490437893831cca4ce412f978d22b24814803936d22895266a4c88b72a9a600c7df88b1281a5f2c45a96ab116605dc3a58867098e20ac3dd849b27e63e7ca558e0d2f563b64be1940d116e3efc45897cb116a5eac7cf83c31166131c41587bb0936553419684fb012a53e47a48eab22f207cc9f895931fae1cb43878fbd25be3a8c82e939926da4812be1d78d252e072cbe1927b24b61c343878ff32b6239348c486b70d6a1ac4c0895bb1b7e44fa76cc8b72f560f0c196842b1db24ce4bc69297238a072c0e2927b1da24c7c1ca8397256e5b2caad5499915a1acc45b954d1f7e22c4a0697cb116a5aac4598867098e5264a069803295622b445b954d1f7e22c4be588b52d5622cc19681770e9610ac43384c710561eec24d8f87281a22b47cf88b72a9a3efc45897cb116a5aac45994ab0e961eec84186bf1e3e025499c8ea91fea3fcc81e91931d8e414482786f110823d027c3cf871d8e573c93e927b24ba4d3472995c31da23d1c7a2931f0f621ebc1ce8f6d11861a5484b5499a93218842b3863eabf32f2499a578da1061b0c94b57cbaf96503441598030f76126c45b954d1f7e22c49f98f9f10ca05dcbc68e0d1cce57e445984c72c065794aae918f2bf222ccaf2954d2c06131ca068f9f2f1a399ca5593f31056126c2b892df1bfa13dc387970b2126202c44988491b36204c7298e5f0d7e3be484785151fd1463e751918f2106072c7c3967320623894310856b0e5a1dec31f850b1fd157e6aa695f909f6600cbc6954d116e3efc45882fb04f20bb404a8d632446381c91581cb2e1e3aa46b094f8a457553413c82fb05ea0bb47df922b116d463e2a288b127e605dc415842b252e13ec7d28ec72066573c8c78ff3254d573e45881770396573a733c5ad1cce3c42703d40d2a9a4fcc45b8fbf2f9622c40bb9083252e0bec13c922b05e938367068e06a457025404992231ac20aec7fa94f8af1b5534a0693f31f7e22c40bb886529563e7cbe5882b2af222cc26396032bca))) (q (ReplayFast.packedGroup 6 0x42c4b9c8e891d254f7661788b72a9a57bc98c8bdd251222bcc018fbf27ba2d0c55a8f4b266a5d6461b833d1b5a568424d8e750506316407c88b102ee5bfc1e983cb158e2c645218cbd145e2c0cc148e7d23ee47ecb8c931b2fb6070c0dd90831ca64012bedcc2f18b222dcaa68fbf116210ac58c980327ba290c65e8a2f2fb65ba4bec949b29523aec8b68cd70d96503c95d4e939d2636026b4c49b116e55347df88b108562fc45f98d691c121d14bdd960722da58b43658f20abdf57bc5e48cbd2a9a22dca178fbf1162503494e85b12d56329c62c8a2f30064f745218f1b23722d0c9db8f8528025f1c2d08ab5115a3d2caa39499185e3ecc60d9125285655e489a94f32a2259d48f58bdd02ee4cd4b7a55efaa9a22dca178fbf1162503494e85b12d5622d40bb85a12bde22b2a17cfbf11625534a06929d0b6205dc2d088ad0b6a22dca1788492dfe5eac60c9499185e3efc517980327ba290c78d91b9281a4a742d88b43276e3e14a0097c70b422ad4456942f1e96551caa68bc9224e3ebc1418c590ffe16cc45985ad27de22c40bb88b708562c6465e964b17ba4cd458194c32eb260a461b91c72a223b2c8ee8ca720ea0bac3e0937727e20cb47b2835706ba3952bd5c8b52f5644a28eecc19116659d48f591dd23f647dcb38966f23b65664b318d6728de5892a17c8b310ce50bcaa6940d253a16c42d088ad1f7e22c42da81772dfe526414188b310ce131c2d985ad27de256c45b842b0936592c88d8ca7065a3d941e1907506ae0d74ada82eb2f1a45646f687c106260c2c803911f1ece5b2c9f88ed101923d3c88c872ca237503494e85a1156a3efc58c980317922f745819829183252646178a2f27ba290c78d91b90b622d0c9db8f8528025f1c4568f4b2a8e449c7d7933518b2530cbac8c37238e5444765954d1162446c27d95b5158e39f48fb96f0a2373064a4c8c2f1f7e28bcc0193dd14863c6c8dc940d253a16c45a193b71f0a5004be385a1156a22b47a595471792449c7d78bdd266a3164a619759186e471ca888ecb163260a488d95a525f242fc73e97772de1446e65e8c19293230bc7df8a2f30064f745218f1b2372503494e85b116864edc7c294012f8e168455a88ad1e96551c8938faf17ba4cd462c94c32eb230dc8e395111d9659d48f5849b2a9a0a0c45984c7116205dc58c88b73052446c56385e32b9e4f4476386b71f4214fc2a2854327963f1417a511ba2365384b78542f916a32a460c9499185e3efc517980327ba290c78d91b9281a4a742d88b43276e3e14a0097c70b422ad44568f4b2a8e55344588177116e0cb4141942f0b6a5bfc7b2841320ea4a5c0e794df2b6a2b1c58c8b03305239f4b7292ff1f5e4564bc68f991166131c4ad842b197a126c8038c5905d650ac18891e717ba57e4bac8c37238e5444b3a91db1ace335c98d94db28de42ac72154c3983252646178fbf145e600c9ee8a431e3646e4a06929d0b622d0c9db8f8528025f1c2d08ab5115a3d2caa391271f5e553414188b3116205dc65e88b72986531c6b98d691c1246d4c03977325ae544476591e72036503494e85b11686168455a8fbf1632600c955501ba03630dca6d97fd23b6359c66b931b194e0cb47b29075285e104c7d19296a55759bc5819828a53b55347df88b1281a600c0bb9499185e28bc8dc93dd14863c6c7c29401163232f445b93f316865f1c9db882b05064a7445a8ca91f323d9482696ab1606485c4598c192556131cb018c592fda22b455990e10d6645f478e8fe71792551c89392ad1f5e50ac8f394f706222f746fd95112cea476c6b38cd7263656c471b88ad09f653e4a4792a29c6f38dc9b682eca9ef5fb445688b72a9a3efc458929d116a5aac459904d02ee3d94196828305d613eca7c94f72906515417a834f06a658849b6928ca9ef600cbf688ad116e55347df88b1281a526494e88b52d5622cc14182eb09f6523c65e8f991952316460c8c2f145e4f745218f1b23724fcc5a193b71f0a5004be38b1916064aac5598f1d21c23f9caa38bc9224e3ebca1591e730521accb0184c702ee3d9490b8bdd266a3f1417a4e379c6e53daad8d5b110921c3440352a396063efc58c9803156660a445686b3098e553445b92a321de3f7cb2094db158e36f461b4fc598324db47e28e7b2e965d92bf6c8b72a9a3efc458940d29324a7445a96ab1166580c26381771eca485c209832d050620ac24d93f3085641d4bc697ed05d64a5c189830b039607147ec92b71da244746f692831fca0bb294ed40d30064a74a9f975f2c962f74aa69603098e2f2443293f316863efc458817727ba22dcb668ab51e964cd4a10832d068a0d0c65394f925d63eaaa10d75f183252646178fbf145e600c9ee8a431e3646e4a0693f316864edc7c294012f8e2f24a10929d2a7e592c5ee96512a9a5b3455a8f1d26923ebc7a593352c06131c62c8865050620ac24d88b102ee22dc2158b19197a103458198292d46329c6fb954d2096212444988950f82600c7df940d293254fcbaf96cd156a2c64458817727e62d0c4328bc9253a580cb258bdd160660a460c8c2f145e4f745218f1b23724edc7c294012f8e5084b288f1d26923ebc7a59335098e3164415849b116e10ac65e8ca728564bac27d937f09f655344248893112a5034c01929d2a7e5d7cb2584c710ca) (q (ReplayFast.packedGroup 4 0x3efc458954d116e525cb5588b52bde0cf413c94e9242e4f044568edd0b4220643599057260a51d475488490c4a55929e0c33d04f253a420a8177278203e46d696ff07960f4cb745497abde553445b8fbf116210ac0bb8283292e600c456833d2c060f54a228f1f28aa22d481d97beac0757bcaa688b71f7e0cf48b99803115a1acc45984c72c0645f427d973b1ede1224b3595fb116a56dc817517db00622b48be95ef2a9a22dc7df88b1085605dc141949711665c041d6810b209a57bcaa68fbf116e0cf48b9882b0936600c45685a10d6622cc43384c72c062064a1a9563207659b491896c91f2a4b3473a9002a09b22d482695b72bf6591ab80c8ad22fa57bcaa68fbf116e0cf4458842b02ee0a0ca4b8867098e580cb8092831fca40ec45a916106b6033ca735701ae0222d440c857327724412b23d647281140ee941881906ba40eac01c8b7300657bcaa688b32c064a24457833d1b5a5ccc433928323c6131c7f292f70f221eec7cf849b1efe1e043be84fb1f4a49ac9c190030e1e4b7a97bc8b32a9a580cc0188b72bde0cf46d6973325062f2497b87af0f62219c2638fe523c64c6494488af09364fcc60c8fbf11620a0c7bf82f5222613ec83a830b194e52dc6b4809501f24fc4107926b0fee38a26b4cd6927ba1fe4402929921fe) (ReplayFast.packedGroup 0 0x57bc18080891efd57beaf7954d1f7e22dc19e917327e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808440400900000200000a000000004000000088024000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808440400900000200000a000000004000000088024000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808440400900000200000a000000004000000088024000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 74, 77, 87, 91, 122, 157, 159, 181, 204, 207, 218, 226, 230, 235, 243] 0x808440400900000200000a000000004000000088024000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j16.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
