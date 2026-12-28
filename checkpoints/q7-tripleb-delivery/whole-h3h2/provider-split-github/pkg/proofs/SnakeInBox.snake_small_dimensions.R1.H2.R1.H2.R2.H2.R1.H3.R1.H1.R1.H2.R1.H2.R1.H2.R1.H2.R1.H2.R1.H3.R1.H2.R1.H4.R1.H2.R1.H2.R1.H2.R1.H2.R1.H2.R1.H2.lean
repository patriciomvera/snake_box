import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a433829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x15e2444788b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae35469853)) (.fork (leaf 0x1ea1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6a054)) (.fork (leaf 0x1622b45282d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da3a472865)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbf57723a)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1141f7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ba3546685d)) (.fork (leaf 0x16a2644a893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1be36c678cb)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b235c63857)) (.fork (leaf 0x12622c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e88d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xce595242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12781e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16629451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a224446889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f636c5d89b)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1b235462895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10114b) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b627c4d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc6d8623e)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c437831) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb6565234)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x19623c45883) (leaf 0x132834))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd5da4246)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x102169) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844f821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc5588f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc357f23c)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10ea1b)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15226444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x140850))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd1d9c336)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a625449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1722dc5a8b3)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x102a03) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1422744d895) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xca58d240)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x10d197) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xba56d236)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2b44688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd95ab248)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c6584b)) (.fork (leaf 0xf21a432849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613425843) (leaf 0x79072)) (.fork (leaf 0x1da2f45682d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1da39452865)) (.fork (leaf 0x13e2744d893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc157b2f4)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1d239c728e3)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x18628c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17a2744681d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x122894)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de344678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x11462126a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1de39c578a7)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ea35462855)) (.fork (leaf 0x1021e43b859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x17627c4d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc8589310)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023fc78881)) (.fork (leaf 0x1762bc568ab) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x124898)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844e891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea35469895)) (.fork (leaf 0xee1cc33857) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c4578a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c718c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xc4d82302)) (leaf 0x1fe2fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c668c9)) (.fork (leaf 0x10116f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x10e195) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb4561234)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee35c63857)) (.fork (leaf 0x13623445883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457831) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x123896)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43282d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16626c49883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021fc3b86f) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2744d88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219422825) (leaf 0x121812)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233448851)) (.fork (leaf 0xf21d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212423809) (leaf 0x87)) (.fork (leaf 0x1131ab) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea39471865)) (.fork (leaf 0x1b22644b889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xbd5732e4)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1b23542c855)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x142854))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xdb5af24a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b635469893)) (.fork (leaf 0xfa1d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x73066)) (.fork (leaf 0x1da2b45282d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc05792f0)) (leaf 0x1822fc5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746689d)) (.fork (leaf 0x16a2744a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3646b857)) (.fork (leaf 0x18622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xcf597242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21b435865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1662ac51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a228448889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1ea3945a8a5)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x19222424809)) (.fork (leaf 0x17e2bc5582f) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xc758730c)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1d439833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1962ac45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba15426845)) (.fork (leaf 0x1762d4598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd65a5348)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac2582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e899) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f636c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ea3545a895)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc39867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622bc5582f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x110a1f)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb355f2bc)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1922a444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214426811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e22c457891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a473869)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd2d9e33a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3446788f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16625c49883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1da394668c5)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021f43a86d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d81d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466891)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x85)) (.fork (leaf 0x1762bc5582b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1da39471865)) (.fork (leaf 0x1422644b889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xbc5712e0)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744888d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12581a)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21a432829) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x114a27)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f636c6989b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635c69853)) (.fork (leaf 0x10a175) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc558a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x13c848))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11e88c)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb155b2b4)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ae34c63857)) (.fork (leaf 0x15224444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578a9) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd159b244)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13625449883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1622bc568ab)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e43a859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x120890)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023f478881)) (.fork (leaf 0x1762b4558a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d2394718a5)) (.fork (leaf 0x16e27c4b817) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb956b236)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1c23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd85a9248)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227448821) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14224446889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c45782f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x11f88e)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c43786d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d22a452889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023846f8d9)) (.fork (leaf 0x16e2644b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xb5563234)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd4da2246)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1111f7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xcd593242)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4f01e)) (.fork (leaf 0x17a2b45582d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ca38c62865)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11d80a)) (leaf 0x3783f0600bd1742b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f63746d89b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xdbdb035e)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e2444788b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ea1d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x72064)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbfd782ee)) (leaf 0x1822fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1b235c6a8d3)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xea19422825) (leaf 0xced96242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16228448889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2d4568a5)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xee19c2b837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba13425845) (leaf 0x15222414809)) (.fork (leaf 0x15e2ac5382f) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc758723e)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c436869) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x102145) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb6d66234)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x15626c45883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x20230440841)) (.fork (leaf 0x16e2d459833) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x13e25c4781f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd5da4346)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 6 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xde1b43584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1822844e899) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f636c6589b)) (.fork (leaf 0x19e2bc4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea354698c5)) (.fork (leaf 0xf21dc39837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc357f2fc)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x10f1fb)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16a2744a815) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb2d5e2ba)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c63897)) (.fork (leaf 0x19226444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c457831) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd259d338)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13625c49883) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ba354668c5)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x104a07) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ce38c63867)) (.fork (leaf 0x17a2844e89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xcad8e240)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5)) (.fork (leaf 0x1762bc5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da394718a5)) (.fork (leaf 0x13225c4a889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbbd702de)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb215c2a853)) (.fork (leaf 0x1722d452895) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da3946686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd9dac248)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a432849) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69893)) (.fork (leaf 0x102175) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11e80c)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1de1bc35867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2744c895) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae34c63897)) (.fork (leaf 0x13224444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd0d9a244)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23746d89d)) (.fork (leaf 0x12e25449883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e29c4782f) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x120810)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023fc60881)) (.fork (leaf 0x15e2b45588b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc59893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd7da8248)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a224447889) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea35469855)) (.fork (leaf 0xee1cc33837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45788f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11f80e)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x10416f) (leaf 0x12a824))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2023f4768bd)) (.fork (leaf 0x1722a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13e2644b893) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xb4d62234)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15623445883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4568a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd45a1246)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1942682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1101f7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a62cc49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1de39c678c7)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be3646b897)) (.fork (leaf 0x1021fc3783f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4681d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x121892)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1d439865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x4e01c)) (.fork (leaf 0x17a2b45588d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1422644a889) (leaf 0x126645274))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xbdd742e6)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19a2744680d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4e891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xdbdb024a)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d21c434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1de39c5786f)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c4d85b)) (.fork (leaf 0x19e27c4888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc53897) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d432855) (leaf 0x12d82a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7506a)) (.fork (leaf 0x17a2b44682d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d239452865)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12964b276))) (.fork (.fork (leaf 0x10c15d) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1378be))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1be36c6b8d3)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1b235c4b857)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56891) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x122814)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be344678c7)) (.fork (leaf 0xe21b43582d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a22c448889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17e2dc578a7)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b23544a855)) (.fork (leaf 0x1021e43b869) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1d239c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xc7d8830e)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc29833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb7d68236)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b235c64859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1942a845)) (.fork (leaf 0x1762d459893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141852))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x124818)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 6 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422744c821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1dc39857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11620c05803)) (.fork (leaf 0x1622bc5388f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc4581300)) (leaf 0x17e2dc5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1121fb)) (.fork (leaf 0x1d22a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11a804)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be35c4b857)) (.fork (leaf 0x11e23445883) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc48831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x123816)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b42682d) (leaf 0x128820))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a625c49883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3946a8c5)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea394718c5)) (.fork (leaf 0x1722644b889) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xbcd722e2)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x19a2b44888d) (leaf 0x133836))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1da3345686d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12589a)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a23346284d)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f821) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b2354698c5)) (.fork (leaf 0xf21dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2c4578ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xc2d7e23c)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca12422843) (leaf 0x10d1fb)) (.fork (leaf 0x16e2bc53827) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee35c69857)) (.fork (leaf 0x19224444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd1d9c244)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1da1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16625449883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x17e2ec578ab)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xc9d8c240)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023e478881)) (.fork (leaf 0x1762b45588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239471865)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13a844))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1b235464859)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd8daa248)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16224446889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be36c4f89b)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xee1cc2b837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x12222408809)) (.fork (leaf 0x1de2c45788f) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x17627c4d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc658523e)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c437869) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23a472869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd55a3246)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 6 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21bc35867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x112a23)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2644a893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c63897)) (.fork (leaf 0x20220438861) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744a81d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xcdd94242)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5a034)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ca38c52865)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11d88a)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f63746d85b)) (.fork (leaf 0x10f18d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xdc5b124a)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5a188c47f08d90c3e372862a86130c74573831e860b3a5c1fb8e988607282c20b430190aa2c3c42942ff90322cfc40b41ad9dd606b477642f992660be217ec5eb163617b2174c2e914f50bee0ea81fe85f3163c4aa891c85ef03b4085818885eb1ad459686b685d7216c42e8a9485d3173458d85ca85cf1f7c54242e181de062207ac0f503090b5e3eb884a85ab0f3c57383d085a3213459f884a859f29ec3b682ca85730ae454042cb94f624cc2cd85cc80db01b42aa8a8085670a3c15942c98892112c35a42c7868e0d0c0c342c58e620b02161c84f1676214a160c85f10b2062215fc4f710be207215ec5d114f50ade46f82b685770bd417b81828573051c45982b791c2062215ac5d514f50ace14481828563126c24e8712855f15542a88a7b01b20ab6086810f030d0aae51384708553127c23442a590fa21fc0c242a388d20a5e17882ef0305051e54088af028e22ca148cf0d1e3907d60fa8d6c850707d46b5428183ea35a213fc1f51acd09f60fa8d64837306e4642427b8372320a13cc1b9190109de0dc8c7e84eb06e463e41c1838231da134c1c118e9099e0e08c7284cb0704638425f838231ba0e8c1d118b1095e0e88c5684a3074462a424f83a2314a126c1d118a1092e0058c48848f086c5f8424584362fba121c21b17d9090610d8bea847f01e45e741eb83d62efa11ec1eb177907c60f88bb0844307c45d741cf974208840e78b92847708845c7423992362d0448f42378d7e2c3c35e42358c861af2119c7c3139a1fe2118c18d0a92221429e422f9afe1f7c6c041f59ac200046b141e7978e2f240f2c55314fd0746626818f189d0706635864f18d906f662d8acb18b906e663c81a118f5038661c8c3718162b14606408198420382005c00b186630840d8800b03a6086c619808117c22fc4601800b043601e46198081186a306460d8c0b181a2ffc5f7822f17bd06c65fa8ac317ed02066108bd7156e2f62005c2310102086c5f981d317ca07d45ea81eb178a06f40dc81c103a207940d8800b1e363c645aa400b80162d8a0d8c1b116e107960f28b7a83a307445c441c183822e620dcc1b9175106f60f38bb68103086c0e9807903d607c46038c0917ee2fc45f08be317b22f445df8bb10466073c0de8b9117262e345c0808116fd08ce5d08b9d0bb908c610d81d300f2307460f8c0b181a088c6018bf117c608be5e78bc715622f22111cc0d18162fd455f8bf6844308845be818b16fd08860de8b8084372f9c0c88be883a701e40fa8bd280f3086c11081d3039e06f45d18ba5173a2e445c98b8d170201e45bf422183e22eca10dc1eb178107d60fa81f103ce2ed20fac1eb178507c65d58003175907ae5dc818d1775079e0dc81d3174d06e60e081b9172d07060e881c1170d07460f281d116f107960f281e71e323c5c5a941e780162d820f2c1b116dd074e0dc81cf172906e60e081b9170907060e881c116ed07460e881d31e2e3c545a841d380162d7a0e8c1b116d9073e0dc81bd170506e60e081b916e907060e081cf1e2a3c4c5a741cf80162d720e0c1b116d506f60dc8b73037a07047888f0f169507060058b58837b06c45b341b9837206f47898f11169906f60058b5a83732da40d8ca7716c9002e5398b5680130024581800a835f0024580800a835b002457f800a834f002457e800a8347002457d800a800f0024571800a800b001455280068343001455180068323001455080068007001454f80068003000454e8002831f000454d8002831b000454c80028317000454b8002831329e453a8a90830f29dc5398a8e830b29d453c8a8c830729cc53b8a8a8303002c538800882c7002c537800882bb002c536800882b7002c534800882b32984005415794b6002a0aaca590015054e522800a82a31fdc00341498fe6001a0a3c7ef000d05163f6800682871fac00341418fd2001a09fc7e7000d04de3f2800682671ecc00141318f5a000a097c7a90005049e3d2800a82471e8c00541218f3e002a08fc79d0015047633180068237198400341198cbe001a08bc65d000d042e32d80068213196400341078cae001a082c655000d040e32980068203194400340fd8c52000a07bc625000503d6311800281e7187c00140f18b0a001a077c583000d03b62c0800681d715fc00340e98af6001a071c579000d037e2bb800681bb15d400340cd8ae6001a065c539000503262978002818f14ac00140c18a4e001a05fc525000d02de29180068163148400340ad8a3a001a054c51b000d023628c80068117145c003408989ca000a043c4e30005021626f80028107136c001408189b2000a03cc4d7000501d600384d5000901c600384d3000901be00384d10009018e00384cf0009018600384cd0009017e00384cb0009016e00184c90001016600184c70001015e00184c50001015600184c30001014e00184c10001014625c8008809f12ac004404d894e0022025c45f001101261d48008808f09fc0024045848e0002021c243000100fe0ac80048073055c002402b82620002014c0890009009e02c8004804b00ac000402380520002010c0270001007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10be38d871f0e421c7421987d30312141c427842f086d0a8e5448499054511ce00088050fb21ed222ac16d048906360c685430a790f76542849909190f66000845486ef2a2423f847286232a2416f847f08e509261888a8880fb063c1bb4065831a01f403241759392272c1ee83d8829b00041298248826b063c0ba814d0269077e0ea81de85e72a2417982a88467001411945238da2071461c8c370c0e1804250812514f5105e20b8a868a430ce4575833a8a3f16b437382308a3b0cf455a83368a37246c58f89228a33080456a82048a2f29fc37f8b150df914562398a88811f0644047447188e22a22282c4691511140e2398a8887c70f8c54244ff8df629fa27ec6f914fd13ce37f8a7e86330c6454044e980021ed20d3c1a71429139e4de8a8489cb271454244e3800a1fe2270c9bb150912de4e18a84835f06bc25b40d581aa29ea26fc5cd14f513762e58a7a89b7173c53d44d98322161a26bc8b5150113564588a8089a7000412444d191662a02267c0030a510eae0c7813486370c6c540432186422a020d1c1a3075513360d086648997063403240d981b229ea068c0d114f5034e0698a7a81af035c53d402d831600b21f5c3eb15090176001805c883f107c543441988322a1a25cc18f0c5510862108a8687ff06bc52f40098012299a1fcc6f714fd09462358a888487063429e41f187f20ffc549409984a202646208c43187230dc07081f10132310461b8c390c0107c653d81151842309c60881f103632fd42d58bf6813312e41218c210362090c61084cb097202640f88c1317f2090422e81e7047a0884241823b17162aac5c644cb8486308425c8a7b181a304404c81f08363302c60881b103e102665fa809917ed1326497859b0471131e14982990305131653d87670aa20af2261ccb90d9632ea16dc2db058e0c8a260c9550ffa214a25fc18b0ffe143c27342358d8608d225ec41f150d120e2418b9e8487090c615446388c63b8225dc4631dbd12e61218c2c83cf079c5e5445d88ba2f6a25aca7f0a9e12ce53f871f0df50b366e882cd1ba512be68587231a1912b6543842d0896107a255ca7f0e3a18dc37f44a99c46238c71244a7903e13ec01e8a7a89431b5c0e68189000a061a24ecd470f36351224acd191a162b8468644939ba221846e940cf94f6034455d80ce85bb000416e8454889728142258a84891b09c41f5448b8892105a229c2c108a60622244c0af0411105e20f8aed082d0f962a8855514f6036455480d4868311440b28422849713c440c4245841e080211fc20f0402088e0ee81db0305086e32686b483a70f9454241d18316139a0e0ca7f0dfe2c9437d41bd8c6a1bda0dcc6450e3a1c4205cc88511060612040c34506822a4a03cc91d168a2462005c1bd091206e40e081eb18d20744122823f001601e40e9821b189230dc6258bf5044602045fb8bf5187230dc5e38bc9017216c453d4081979e2f8c0408bf718722f642ec408197e22f7c5f78c0518320204617423f847e2ffc12580e11829091612580e1048a3064618800b189512260b98c92837b32946518489037a3252244c1eb18ca09a413d825782e632420f5c2570912090c61881eb048a306a244cc47048630ac6108c4518722b1c61b424383d6305c60a822303e3073c5fd41eb839e08fc60041cf8486122424581eb03e2120c0e7448b83ce2f32244c45d17b9120e5cd8513173912066a980071aa911be6c680051b1d11b66cd88091b39119e729895b1ca9119675983b91d69118e5448edd09023b6a230cefd035e3bfa123cf0500123c1a122c23f180a091c22e81d317c108fe122846103ce08fa230c45d17bd079e5e38a7f1792079c0368a7a82e7321c6448173150d08be6c0822f150a09cc6bf445f8c9a1e1c38a445d97ae15b45ec445b9b96377c6f08dd11ba637145788dbc88b3062422bc191030d115613682930491114e3e08820889b120423944418e3e1c74160443790d62a52219c84b10aa141c217818910ca2a52217c863085d10c637e8a7e885f21a40c444278d72040c0608188883b038c07785ec8837101c39982ea882322b4540440f8dea29fa081c6b502061ae2203c7350e720b02202c7930c8e1ad2084c10102121ada201c5ef07d210062fd818887fb174c53d43f387e60fd40c343fb8136027c0c143ed884e10cc54943e98bde03742f543e7915e2a021eec6190c362a521ecc9cf139627244e681890c26185454a43d19d2e274474c4335856e0cd41dec8ef11e606221ddc9211642248a1dcc42f150d0ece1fa813b079d0ec6543841f15de10621d7c22902c2080a1d6c3eb159a0f92188c2df06210ea64a4895315290e9e135835106690e9640081848747193454243a18d7a2c2c35d439f85e60bb42c78358873b191c164439b997e33521ccc55f0e250e5e5438393888e0dc21c6c8b715010e2e3ee8a0305a10e1e543844906e10e164df8b3b13850dde319862a86eb105c5434371882e2a1a1b6cec7034e3b221b5c0cd01d217da1b3cadd04010d6e11282fa86b31ff4490434f9c460d24712433f9d2e3a644ec89db03110cc60c487c1116d0cbe6fa8e0a865b397c0d18e60864b3b9c192432995ea11c20d6c1ad1de10c960d68eee86130c24540431f88fe11ca099c9c1150903d609980f4863b17c458585f283bf077c53f83178e3a)) (q (ReplayFast.packedGroup 6 0xe0c72443f19ade1f246b843ef87e20fba34dc7c7132d1a6668587371a191a4615680d2811b023435e466d8ab212c42ad8e3f0aba09fc33646878e361a1a1d6c3ad15091a3e0c484530f821a36584881e8d17107426846098e3a1822094c06d0aa20342092cc39186e04940948186875b09bc1d6468983120adc3e888dc8d0f1c8454a44cb9c3638ba033c06709951a16114868382f207fa17dc22705f519e60258a928cef0b040c487d110a919b62b78e710cc6199e73f86659d1e3a7a331c467050606b425d8257064a09ea1f7c3ef1525198610783ae8cbf07541988b1903bd197638f81888cb7199c33581848cb333ac67f45818b022a1a32bc81b1666207232ac5110715194e38f87128ca3153c45c41018202145a324c71f0ac61c4a31ec9590ad614442f540bf94f613d440d8619017e2c441fe420583fe2b4410244eb89d60742198c6410e3a1c5208ec11d020e1c52058c8190162208215cca8105720adc2a783308c6713d42fd83fc8c5f0adc0c487c109ad18ae543816d0c532a1c21683b08c4f10b41a0462595021f1c51183e68c37186c54346238ace090a310ca7b127e13e430fca7b0aa21dd426f461d841a0874101461b82f211441b841df8c82077a243ca27090e2a02250ca810a9e128230cc0bf0162136a04ec09d0142060a30bc44b08a2212a30ac3c50a0518460c285d703a1183e0ec81d70a49182e38a87130c82157c16046098c8a1c52301c27311b20cca2f9c7650bcb19a43af419d832e2b240ce412d8896111c425412b825a04ac54945e18abe17e42fb45d989de07422ebc6730ce206122eac6750831174e0b481828ba31ee43e684e88b9f0e5404b8364870b0e1454244279096213c09f84268b9b19bc33681848b9713c40e845c99502152451184a080fb19b403e44a195021f1c25045c794f615342fc82bc862f191418b45c583120b043e988548b87110416085c18c7213f22dec96512ce06122ddc7bd09d116de21585808b63157c38f85898e2e2cac38944738f7611ca2c1c9650b05161e4e689cf031116163de847283cb079453d45838f7e11ca2c0c41915ae10822bfc26f09a50c7e18f8a888afb04ec0cd402b805614122bdca89093e14142bcc1d903ae060a0a5c14b0755064e0c98acf032915de0dd81bf030d14b623f8474875b0eb454245278b3e090a1c1c38312822a02292c29b053a060a258ce2f1c620d3c70b8df91c051286540892d07cd127653d80d9155e034a246cdff1c25120e6eb8dec890336b46e0446d890211b2237cd111a4911966888d2a85b30b6467d446399ce33ea230cce71a0109d613a8cd482e705cc6584459993232c213ec1731955099664c8caa847b08bc24e8dd8845f08bc2378dc2845f08bc11e826504fa35da117c22f1b5d08f622c823d0a4e34f222cc4590a4a349a22cc459091a344a22cc2d9090633f216cc2d908ca33a216cc27508c2335a13ac25f04ea330212fc17304be32b20b9c24d02e6326a169c2d910ce21b4169845888bb1b440e284a0861f19c44b3818f0c9218d4187443794a21dfa131c4b104c5073e0e7852c8443073c613822108ba30fa126c1cf049a10dc614436d86da118a294c36d0a51119e23385288aeb3a5475245739d263a922b8ce951d4515be7498ea28ac339cc742455d9ce63a0a2adce43050115667108e348aaf387c71a45559c4238ca2a9ce1f1c65150e6fa8e0c8a8337346f1453f9b9e378a29ecdcf1bc914ee13c8db883eb34c40fa45399a6607d229bcd091a3914d66838d1c8a67342468f453199ba33ca005c00b199914be0058cca8a5b309c12641cf8a5a073c5fe452d97f2304a123cef5048d09ee779824684d33bd477c42579de63be204cc099196908ee04c8cb2801702640058cb683d708ec64e40998a5a095c13d8269013207ac633452d84763282295c23b193d091e77b8246835b3ba40d644639db2118a294ced708c512ee76984ba86db3ac41b644679d5e0db2141ceab05050a06728828084ff393c13f432d9c9a0cb42338e58865b0cb4732449d9b7e11be1178daa84f335f413c42779af609da133cd7904cd11b66ba8264845f09f4236846f1ae608bc6c1446f88de3642236c46d1b3d07d66a181f4849f350412742419a7e0902240cd3b047909f6293827d090234e424e8d48890312046ab45279a461496687848d99f2120e672846599a6118665e82759952097e0b98c96849b30f4110417388ba05cc13a825f18be30ec126417382e6322a22ecc25086f2fe460741e7971a079a148cb8b03cd091e148824708c23c0a123c2471e150a46148843708c23c0221bc2471e110db61b68ec508ca3aea1b6c36d1d9d0a0e1418ec308ca3ae2141c36d1d990a0614084671cb90a061968e6884ff09fc2338e5a84ff0cb4733427984f209fc1178d8a84ff11bc6cc427988da369a13bc27704f208bc6c4427988de365a13bc46d1b49099e1338277045e361a13bc46f1b29099e2368da284cb0994133822f1b09099e2378d9284cb11b46d041f583ea099424e8d5084cb12046af424f8506093c24e8d4e849f12046ae42418502090424e8d4c848312046ad423d84fe08f424e8d4a847b12046ac423b847609e404c8c6304cd08ee0b98c8e8443088413b8265049e3182110c1731919079e120845d03ce08f4110823b090510ce75e844b1d7d) (ReplayFast.packedGroup 6 0x60a429c6350971213636386ba87ff28841ff48498c5a1c74279480b94fe202c1fc40a7814e02ac0c1452b8a561572423c25f04ea0e6c0e18ca6908b24b454048439c5621063d68e3b065920fe53d82bd160a0ff200ec01f003a049453d870e907b10042fb4833906a246c4978832847320d411c892d106520ee182833f150920e66e888611ba520de6e88af11ba520d644382df150120ce16f8a80874b200c1d244719512094457b8470905b2554412c511109d205e4aa85ea90271c4c5938710890f121c53f4115822a16745fb80e118421c3c04a8c0b0499045653d8c0d0b562fdc08a48118b2a1514370802c901f059c0b5818281ab035453d480b9662103a3fcc2df1502221c26447f799ee12bc67f8d148feb02cc29247f394f6303408a466785061eac33347f19d3e0a0a3a6c923163a246235ec74d150115a63218a030d6e2cbc35d44ab94fe1dd425542438d86190435e403394fe1c741cc402d911615a4121400d82fe0034147803300591cbe214872e892b346c24a8cf719fd1fbe1038abd03fd00b60c183fb00590746287866b09da074236cc7290db206223f6c66b097d1cde497891a8397342c39b8d0c838f083c0cb4093838e072c54940918122024c0c147cd87ee102c542818713b21f323f5ce2f1d3e38fc747827f0fd31eac73f45af8ed227b41ff45ad8b5e16b40c247e7950209643f047e581ae14723f1c33915d20cda3f0ca8106422abc18d47df80fe0ce20c6ca810da606323edc76703cb154426f406d80da07923e7c4350f9d1f560018351030d1f3e01d81948f9b000c0c447cb838e072c04047c98f361c52167ca7b09f20b3a3b5ca7b0ed600dc06947c5827a06623dec821016205240c446238b42188a3dcc0a30e891ede54481d505511ed665c8cbb038a07340c347b380fe0cca200c5f908011ec60ca803f032d1ebe3fe89331239074e327864d03a517be28885ee8e5b04440898a928d3f011c0c3446b951211fc235466d82d6065208ac0e1049a0454610466383420622148c2910e590e0e14883831cd637846f98ddb0cd9156e148869e8a770a44331452b8706156a196c383065910ce219852a88db0fc4236426787e2099a13bc3f104ed08ee1f8853a83d710cc11d41e7886607aa0b9c1e7086605ca04cc433013108be21983f103ce08ba16cc43303ce0b6211ec1e708660fc411e8dec84fb079c219827c84eb10cc0f3827484bf10cc0f3825e849b10cc0f3824c81c310cc0f380e08a63002c29844678522119a1b6c29106d914a6148852885070a4414145619cd615822aece6b0ab909fe1c1827e85030e0c72282808f5b39ac73747ab9cd639c212ec7c904ba2a023d4ca7b021e00dc06c47a782da2a1a39dc17d02fe060a39bc73b0e6e06223d2ca7f0dba1c7c0e047a3950a06242c387d302650b9e107816d032909ce502837081af09cc17340d581ae2a9c06a46c58fb21b123d0c4d516661342169cdd105a6374a0bdca8708a205ec1b8474d925e1d32146c5111406212a036c06d14fd0a1e143828d03051c3e61c8601186d1bfe5408dfb069e1c1a375c179044b089410342cd859a37146d48db08dc71c3c598870c839f1e2437581ce8d3b1fec3ff81848a5f1b8c53f400b886614bc00581c3194d002e11d800a8867316c09e8c5c852310cc54341e783ce1bfc53d84fb05210fc61f8869d15010e0e7248e470706251c53d462f8c5e2a023cfc5a10aca090a114c09504521ab2211c447084516962d2850b0b95034653d809f041e00c4068479d89863252138ca8504e2111c1f147978c821b4435e476f82d61dba3caca810a9e23cc20847919512126418f478f86f20e04549457d837615f2330c0950cc11e2e2b6856b066d1e0e2d2850b03a11e0613583430a39045661c8115186d050e0a184b68eff0dbc1b247738b4216940c24771946e140a3b7c03100591db653d85fb09ea18cc58884da8ca7157c32946338c6629ea3acc5f90abe17d23aaca810f921d362a883e68be31d1c58885c0880706242838402808317e42af85f0805f00bc020802c8e97207c41084fb077206522e0ca7f0e3a17023a3ca7f0e3a18e4218410b87f2042c27f4035806a00b217ec56b05f901ce08286b680cf01cc033414382861382345c5ed0d151a6e34d8e768e8b083c0b682028e832a1c0b6873d885a106239cc6c30c8208da347c2c10d1d19b66f88e091c3619b239ac2c103121f0c410468d8d1a2082399c44b109d1cc624d84748e5f10945494683844a1a0a396ce910aea198c395ce9f1d420c147438e8c8bdb03a406685ec8e53342c3958d0c8e4f06940ce472594fe1c7c2a783988e1729fc3b8871b0a2d1c1e7018e171c550e6653f84fd164613fa110c2c108820e620e7c5650e1903860e780e104411bfe148803d03cd1bf66d88dc48df705842bb41c39972070c65d46f99c460d547124577830e15dc37bc03703391bd673d8e8c84c32a043e48a7304c1023610d864d01191bc665c86d719751bb66718cea8db71b4c38b46d99a161cbc68643bd9c460ef471246d381c6033426846c98c821c5c08c86b681d70e3407583e68d8b1eec27446bf843e080a359c84f16722142358c507109d1abe31881848d5b083c0b082028d571b3417546a199721b4465d469f950a3a24182856f1d1e3a7c331469d9ade09746b843839c8e))) (q (q (ReplayFast.packedGroup 6 0x13bc26f48e5858223924cdc1850f7622aa4cac565062d264e4288b0d10a9264651185f0831b154449f85950dc222140c684df0662051c27a81888bb3082c10e82068a1b14342ec498f890e0aac1ea83d2931b21ec4a689208d7f082c35f448f951211dc247850289770d3c6fc432589760c924c5c92f10f623c24a2c47708f62a4a49cc48714460f2a478c58f113b25444904847928a23c22adc945065a156a0d8c9390362211a148c94505210e0e44e89450705261e4a2855a8a77251429d4483913a120a2a1c89d0a850cbe44e832e82e706c40b942d9836224e416c427d836209f213ac1b1127209d212fc1b104bd03860d880e0873724e41cd4531927214c2005c9390016337467a41ad928a06b2192c9450649261644e8df0930724e466d497d927233624bdc89d1be525de49f862492e31f4c2e28b0d10a119e60e0867892db2a2423b84910a05106e1e983d50a050b1620d82c505d525ae544850315be09424b4c14712750bde0a382f68cbb1c7432e496382720eaa33cc4ff0a2e121c45d423d827a0fe2027c3cf0cf20f2c02783ce809b2a2423b8503009a0f4a117c939113a06c41178483106e08f24aec1fb01462554544849912ba141454082e311912586231846588ca09024afc955119110ee01d8139087606524aeca8909320b7c282494f92aa17ba4a5c565100d23ae1f488ea906f20dc6de4945928a2a147718a351dc9251677184a51dc925066828494927b152c379c93b056b0af458382b485ef1bcc26284df015a0bda276c4ed0d5d24ee1fc82f709fd052e09c814a922f2a043e089169273333c2978cd0926f2a1c21a8580926b2a24176849f0a0924ae54482e508d524a63f48e8e900f20144038184924f2a2424f82488ba705c42e9491f88de11b20e8c599100e074248eca030fa6201c28788508fe71f4c4284227844e05b41078095041109360d8824d0fe523366768cff1199246e4aa885692331dec6e44917950224fc2a88410922b11fc2358adf0a052236446846a92271d5c69046e78dca1b9c0c244d5950210445a284d4849b09343874909950224b41c649078a5e09422d2c8030b491cfe10c873f0a6d23fe0b88169057523ee03b88fa8cdb00c4336466386a223bc331486d807a00ec40f48678a1e219a3d9c4a30f65219e2cc85d88397377c22d8dd11ba621b46d88867039623f61208d151a5123ee1aa852091f30b1c3c0833900ee061a43fc13d03291586259887e84831584120446d8ac211b2127c561049d14e62b0853883eb15840fa422f8ac208ba11ec561047923de23f83d28d2329ec3d886908cc7198c0c34733888e1cca47ac339066e256c06b885491e33a1c542832d1d1e0a442ba8e7b0a7639dc1e88e9e91db028c0578a7b0b2218f2475c955084d073601b81cd038d23a623e81ae91cf1e4c326855f0dc509b606b826f04da0a3454242e385c6221c5404029867a00a419948e5858614242e248e3852a11441ba48db92aa169c496891c91b312a470746ed9a32125425786ec91ab29fc22085168f93080c1b387c891a71be41de800307e513de160845309ee195a467c50b0c192136284884c8dd72a1c21a816d08311a0e3758abd0d05040e288878d020521b66e8886d1ba5233668b8ce108c518f631e87929197201c287884a89c32a142708b4909cd232649687fd0775231674383db1d111c663c9864d0e31230674b8e9913b61e823b9c773030a200c49048bb827a0f2a45bc92d11611b1e28486c70d7100e601c83ea916b1e9c1d848b384320fe2458c94d06b122be31b871d0d861332456c07f072a0cca455ca8908e229fc243847f0d791c4651487210e21158669b82191a6902662b08099114632ba04cc099198d228e65c8cbb15b6329a44ecde91bce0b8c4438a808f433a5c3d08e988c1b165c2ec45a38c0e18340c440cb819603dc0c2436586ca0dcc1b48a9289d7200c275459f8b3e168c0c24899952a1c8444bca1b09fd224e0bc8208911f088c1d5488b992a11646618cc50386329c13248898146083c1b3c36704051cde05c873691030b7c41a873715010026517800890ff042c0c4487d946a126427044e98f7602e4274487985be020419d48718a221eaa424ce2b1c5a12a4707848c8b87170c53d47ab8f26086a2e1c54d0bf20ff217ec95905f914de1008ac1040d14ce29b85331a1634346818ae119ed03a626d80e909bd157661081b101c1009e1e7819b032a009c1f943f18b8629fa140c28107e1099e140855c8483090413341eb83d6331a2b0c09919910fc63d58560865b1eac7404279865a389c71e427784ee0fc413c8dba8f5b09dc6db477b84ee36d2196c32d0f5909fe720827e816b02cc05a421994fe1dec10c8a7a8b3b14942ce465f8a5e197a3fcc93f10e11fb64248a7e8ed70bb43fc466b8ece1daa2d2c66b0b49108650584208d8b1fec36245f18be229fa0b5c7670ef605ac1014603894a180a293c6e70a92149a239c88308e516164b285848b6f2a1c14585b68c47222c31147cd89e21fb23d0c40d0f991dbe3d08a808ea7027c3b745839106160a0b7c52f02de1d4c0ff44598866116243ac79b0f12080a438c55110e121ce27a881e90e31f1c51188b88b3b20244968920814b24841dd82030b3a029453d486f950e0acc435c42b083121a671f827e90c71e1c21340b5816a) (ReplayFast.packedGroup 6 0x28ae31c82c50861022e0458188941f1c5c58c833093bf1fdc34f49d18d9a1b3c54a49b194f624fc27787da88fb29fc372876713610c3623e830c933b038413249839b9225f66ef88e292f70bb44bb422582c208922adcdc91bbe150c2a9855a825730e40958c3692ef126428242fd8a221e4c17e455b9b8a238c4fe8e1b0ab525d653f8ce1095e277a484c30f121124ee4a688c8922b2a1451987dd09c10c5606b84e0861b29ec186831508f21cb406a49098b0616b2447ce1d1c5d072665c81c91975203e37384f512752006496890909af2c5426b46ef841e29ea2c5c80f040514e665c85f519750bde54086ef05ed13a600a888e826b076c09a405b9002016c274405980a60162286c7ff0b161432006c011001e003213bc53904ed07d60fa8276847714e411d426983ea08ea0d6c1ad04d1095e0d682568a8725ec2a148f592f63822471c97b1c0d07ae0f58982813302644c1424f9a5e093a467ccc512f9219e2528a35150902de4ba80b68de7283c53d43fd87fa29ea1cfc6f314f50e66499839e83af0e640eb47e38fc623d2401ca2b150102ce0598a808f3f267453d422783aa089a3bec91515111de640188668e7f19cc46746ff91c62a1a14fc809053d1ba610c877c87ff1de41ff44bb910a1e7a203c967080d10264bb8a80856b14bc39f4113856a29ea03ec6e912ce192c03e40cb89761bfa043c087019504161f482c0809f0444089872d009e251420483cc8203041408041bd837a29fa4a1c9d11d2d0ffe4a183fe946f28cc3c38a36948b1e1c521c6dd0ebd290668a84648fb71f6c53d4a3f8b2a16640c24a3d88fe11c242bc85f0a12215a51dc2b70ff128e6519856b0f2628de32686e28333066c5538198911708640ce45a3911625f219ec3d7067a147400185610f8223bc45c43ef87de168a21dc20f02ce10ea1a9c4af1a29012602483528e0f330c38341df8f26077c4f9c2c11059168e4a283cc87eb25dc57c87f887a70e6c1fa8cba850f30e461b85a3024902ce3e088ef121100d617684990a0a076c0ee80b3050e00d44d7405980b227ca1e6c3d315920f32516c9b9143928ae2a788f30edd289e243847f07cd1c1e4be89e4848315041978cf71a0612bc68c8e771d0e2a147078ceb0fee34bc127877b1b92377c4bd8e071c36156429589d51a523a5c74c824113b610346d886571b8a38bc6ed88690e0d10e601e81c6855b10e423d8373042e06ba027c1110226013c15645278aca149a0f4c03103d12896243847f12d128762d886090311286658b81b8942f28d4237489989262752393c89914fd07a60b081e90e4d11be54482ed0a090fd664a83f488db11bc23644579d2e3a6419f840d0816115a50ac9f5033902ae3f78203013e088a053c0ab014e04e444741458fa6264c0a481451171279e10c820082bf302c53d8c9518421c3c0d8414b82be052a4c2ca8905da15ea3d1ca8903aa1412031c07500c601c43d14707908e261438388409177102c1e94853865a3a3a105c20b041112e632584b910a622ea237c9e708dd101e36f840694271f641464a118106137a507ca7f0dc216542b080ad815a137a027c13b009d15762ae824d0cc2302a122c3fb048928360518244941337144fe4a059c4638941a6c34d06a70d4c54949d39b7a124c4e94a01836a329a1fac39b0362148c65c433d87ae0f541fa833c8ab738bc70188691c2e0a04421855a8cc734b4127435586aa198a05accc312f902ce05980b5050e15fa3cfc5490f3d27f66ed898493f300ec0e345a38342168a4fbc265073527d601e803b103127ce2ca87368f3f1b843cf42318dc208c2049ce231c4a1f541a9834d0125114e49f845293df34a41208db093a3273474c49cf8c8a273c31c871d09990b4e70782d30cae377c2a9897b0a56381c2b78e1b13a127ae1cd8cec93cf0e6c23149e599d627524f1ce231c4a1be433140418abe0102331c8f30cc5278649f82c103121f043a549df88c6247a4eecddb130a380a4ebccb919761ed40c885f493ab383c68186ed1a5a093c3bd8cff1a2a14fc6e48d291bbe09044bd8db10a86274e6e2838293a31fac29d469f9a52090219ec33d00521a7a16cc2d9123d19962b787e90cca14ea4e6c40b081a061a05bca850a0a260405b44538582114a4d0c4f5103521263c387388977381470b8849097638aa203c64b10a5075e27f84fd043226820a5c1d702950b1620382c48a0318dc28b44eb8a0213aa15dc4871272094409c82ba9397288450d8a948acf159c29346db8e3e1b6a4e3c481090527160a081370719270e36f86e103092706470876e937f2a241728914937b191c25c423d87a60f3c243823c815f02bc34242a985da0aa24ddc7c7082126d63cd87ee91030bb444042fb815e0bea35ccb2b0d7126ce4aa8920815b02b415e49b18aa206f651181bc935f2a2424c857f1357088c28249a9925e137a4bbc55112ed1f5637c81870f2f388c1a88e248d73018c03884e48caf388c71286f90faa0ef22fac6d10dae0622020c07100de10042fa8b0d00811396542858709ca0e143e98645031102de51a83848117022c05b86b888a7195c27a845284871e5c121819a823304242078073823201ca1fec83f07fa13ec0ca497192e206224d3c4fd000619721cfc955073d2696711834d1c49268609e819a933f1444202499d8b32)) (q (ReplayFast.packedGroup 6 0x1d1c30482190ec228a416e8128867725543c483018b62076216ec2eb10d9076616081d90b8908c60b284190859076628382c28143059450681db03ba14943a04073950e00d4024816500e502764848a8480e71ff4496820f12aa06d4052404994f629fc2a88a2300922a1c01a8449150a16143fe892d089601cc0de809d0ece1b743ed87a50216202c27a81890142114a04ec58502ca02740ed81dd0a4a1064216414194f6080410c8401022502864b986b8813b29ec2a88165125a12ec3a0829b06c618d4523820080e70a2c49b4065819609fa024c92d0ffa29ec4d94035925a2a1c2258141006a01245428a7f14460c0419d8073150e050401a830115de019417283910efe028416e857a80cb2a1c53f8141006a0c04496862505da01b431483d902e205a404e818303b20192039c7fd121208c40398a850b0a288c49687c7119625342a4851f071622e428488be80e70c1c3c6882d12aa144442f83e90b8a24941a2863900e61d0c3a884308463161418785c90942175c0c284eb0462040a183c49f05ca0dbc1ca85cf0fbe183c18343458f1a25544754307860e11d219dc16d11110c065438035028224b43fe80e707762552118c2c1123a0622104c7ad1b91054e717877b1306386a024c035028224b4543844b088e1ff453f8a230092039c0a986dd041208c41b782ed072a173c3ef860f060e1cc2118c5a70f1a20b42888955124a216442f83e9084e292c52481890e8628aa104c92d0ffa039c36e8a23089612840a886390b4e1e3428889550206249403987430861054e5438035028224b43fe80e7119225520a8c7fd058225542e841118a122142073c16d041e0d9c44485b8809329fc5118a87088e1ff401a8141125a1f1c225894d00920c540ac85670a22040c09680e58fae175a067c5510ece042a024c16d041e0d9c44485ab116d00d6543844b14fe12941188a7f094a1b743c38a23125a2a1c22584470ffa149c543844b0f8e29fc51184a50f0e1b74223833b0932054c17687fd088a10fc0a0892d012e0e54024836f0f021dfc14584150826085c1a288a7069217043f2803514fe1b7451184b50ece0c34281403587e21ef4436830110a227a44f6894912a61424107868703121a4401a84fc80931e9c4968a7f0c4a01b451187c7100210240a98a87089612943c386dd088e0cec1ca8141012e126417687fd088a10fc10787a902a2012414d829d06ba088c067820910da039442f8354809324b4312806d012e10240a881110f8e20041ca82ed0b9e0dcc024852101cd149e2d3851112aa20b41f48863124a0b043a1874684632a1418785270462160c0c2434594461f1c45c87f900da0c3406a8323068a1cb210bc21711d117462238733060214244e2818886ab0d5419c433b8ffa24b44a6833b0ac3190438e8a0e894b054c0a08a8702da28340ee81db0a4a1d020a9c4a5150a19345438a7f028224b43e3844b02da083c0a987fd0b0a1e4c438851112aa12ec3b980f70d6e259c2d886b90bea28541dc856111ca0cc42e84153950e12945428a7f144624b43e3844b1002172425087fd0b0a18ac41689550a361dcc1608a7f088214443c986470dbe182c3a381530d6d174643383108ac305b41d844a5950e05b425244e78ffa24b43c9882d10e2255425d8773051a216442f80f71459129625288c912a9129654384470ffa29fc0a0892d0896139c3c9882d12aa110449085ab08aa14bc30584a50621139e10787fd14fe288c49687c7100212843c9851b105a14444aa8441058224842d584550c72190429788d50d6e054c3e443f583b60aca19dc159062b2384328415985820c5433b415382a605640aa86aa862b142435942318f0e19cc285821a8013292c4ab800882a303541ae842d0831052628482b8828329ec49682310b3629fc3ed84f50ff2131407789b10ece15445118315150e112c36e85610b82202c27f814102a200d4542864d0266139c2de87090a3d00d63fc88df0292050420482e50ece0fd42cd844b088e12643fe830110a21f8c48285130ada29140b6851f0bae174401a897308a50c5611887fd14fe24b41dd8a7b0b3626c41fa840912b62a1c22588b105be0c5453d87db09ea13143df4315950a0c3c3268585030a147c2b6833b062a0ce245fca85056e22fc4618a5484f7219c43e80d70e1a15b419d4231950e29ec225816d13ce29fc3fc823104f60a6c14e822312f509ee0b68419085908c6542874108260a6c14e83630446161413d8201043208c24f3ca7b125a1d0440489b28c6b062c3cf822313cd08c653d8a7f0aa224b43cf84df022613d40778a8514fe288c326880b0c7218d40c481850fa608c437084e10e1219e23efc49f0fbd16e62d58a5c837b1544511892d0f8e16642ca81850c6a1b7c0de84fd0b72110440f431590ce0c524d9c58f136529764aa8920832f06a4107819694b7088c107820894b31b7432e851691971f744a6830f1195295e2a8876710150d4e230835294a7175c529818494ab190c27048cb91960612529c50f0f0e086a3dfc7670aa2288c36e896905be1e4213dc92f0aa2288c0b685ab0b3216541008219101618d40c287bf0b060f9c54282df0932141212bc25704f52456542864d12291ae654286b900c5294612681150d5a302a523c18504321b7c0de416b8f3605aa4a5c94b102d) (q (ReplayFast.packedGroup 6 0x125400585331a42198c13b806f00c220ec34c8e7701b637e423f83cd0796276c09e84cd0da2071c01d8da91da2275206dc16d085a0ec46de8ea71a422a143218c9503ce02646778ca7195e1a8405a8ceb1a0a125400585330cc609dc28887930d6e1b4476881c701b60902072cc0b049a09941cd8463123e36cc6e28ed10705036e01d8da881ab01d40b6892d14fe10b414d829d06c611d41118201040a29ec15d8a1704321e6c2a886090f3e1bcc36f899a801b01240b6842d0896035400684190762202449680db01ce29ec4d940db90122a144968a7f00472554288828d0f261eac49081d90fb2021c2d8400d81aa012449687fd001a039c53d89b2801b1d0422384931b7a32540f38099006a10b46708cef19ee340c53f84af1a32002c29980491a42198c13b85410766195c06a8e371c1e05b473b80db01ca003c0088023001a09146d4852f0ef637246ef85430aa614ac3c8816d041e02ac01a842d0f36348464a81e7013233846778cf71a0629fc2578d190cc60ecc32b84a51c6e24b46fc84470ffa124c6de84991c1e05b453f844b1cee036432686db058220b2072c791088e124c21683b30cae36f424c8a7f1c6e383c0b6844b1cee37e419785530a56141406c82230002139a06dc92d01aa1ff453d89b281b33a9c7688505130e07740ed87e910de21a46d4815281ab01240b68035085a29fc22580cf150a106414d829d06c611d41118201040a0aec10c879b0f6e24b453f8a7b0aa21e7c3268a1710161b8c09e83cb08fe289c0a3818d0da61eec0c4818501e60232067c74105360a74111897a8093033c024842d12760d8447f8418819f00d402480d5019e10b422580d915de175408140d9950a0e42067c035089629fc02480cf0a4e0354542892d0ffa24ec4a687dd10ae26fc15c40d5888e112c3fe8a7f019e035403780e481ab111c49d87fd14fe149c22589bf0251033e21680cf12760d8447f8418819f10b453f86dd02921e1c0258a85146e158c0a488d7085a112c3fe88b502b1012e2258447094a1ff44a6812902b211fc3b886488093012c02480cf085a112c28f40cf9192255203fc0cf14fd012e024849f14fe012c0ea82aa80970124496803514fe012c03f82df01aa01242258035009601fc17782f10ba618a4113806881ab29ec2c785510ece1af44d887db098a051c3dd880e81671b5c35b407f885a112c03f842d01660ec41ec81710af502ce542849f085a29fc22580690ffa13ac1188355060e200c160899280ff01fc1d883d902e215ea03fc49f14fe01a4464807f12b60ce419980d70efa1ff40598803031201ee16081108097012401a842d14fe012c17688c912a9012e225844700d224b403d83950f66012c118407b9192256c3ef804b0f6501a63c6810480970f5c47b880302a1012601a842d14fe1e1c36e8049150a193402584871442286c49c83cd027a01a4030807506621c744ed8a59146a1134266876105da1b3c1d488c880d301a42438a850c9a1b743c382ed0a06219c371845f01be18ac03d406991922552025c049150a29fc36e878700960cc4034844b142e10b443885d505360a74111407b88961ff4160882c80d323244aa40518e82013e0ee83f48097012c4648954809700d4225842d00922a1406a82ed006a10b4156804f072a025c06c836f08fe1dfc1e683cb05360a74025813b0272060c03d806906460b6c1bb8327006e043c02880db042a21e206cca7f00922a1432686dd0f0e24b436d87fd05821d042258aef1059035653f86dd14f60bdc2a887670cf1013e3c3844b0c560412024c035085a012425282ed11922552024c04911922552024c035085a13ac1768a7f0dba1e1c027806f06621c7432087170ada111c3fe844b12aa1444096804906be180a027c035055a0bb422387fd0932111421f842d14fe1b743c3892d0896041402780d908961e1c223810505da1ff44968a7f082a0d741af836301aa126401a842d0766111c53f86dd089603c447b88f90cd60cf206cc0970b9e0e542bf877f06d20fbc10a816900da154406c803102da088c10f848882d310b41d98a7f01e2051c3b7817102d223ec0c1835100f6200c29040d580da154406a40f18766051c3b788fb06a203c425984fd043204f40134351858206240018509030e21441a887e4820b1ff42d38955105a144408242f794fe1c7c38e878714f61d9c2a8893f101604f41e5847f144e051c17b87bb0312164c2eb808c8a4f121c4b5451f8206175414d829d13090f56216874105360a74111816d14fe263c2a882fd0a6e0864405813d079e0f5428241498f0e1b742b0412982920b04094450f90121062275ca7f14f6154449f86dd0ece16341fc876d098a04f451283ca81271f5404986f6894b121c20d423185da08c223ac2231419114e2b285ea886308fc01881c68723256432a438d8a220fa2072c9590a220e342b380e505a10e363c689590a22109a1c5c50f0c190dce2e9841886ab035c3ee88ac85bb0b044b84231872a1f7a0a4c54f138104a6359892d0291028607587bd071901ce16085d08093218c2ea842c806b0124543803500e60284176823105360a742bd40a1925a1ff407388c912a901ce53f8a2300922a1c01a84510ffa1124542892d0f8e112c03980a10dba169c4aa8789124a16c40048a4904620d741b181d90b82) (ReplayFast.packedGroup 6 0x3ce3e3816d14fe121c24c820f077e0edc1e3866d05ce066c11189f510da09bc4c4898110b211040e984fd0a9e03cc1604145910e2a1c3758289051e088c4bb411587360482014c02915122a1c3a0829b053a088c4bd402994162a1c223800d1512221c43d84990ffa14542438a7f0aa2052c6de8493095e33dc64a81e7013233846778d031a32002c29a8d210cc609dc2a0850503b607740b68445087e3a9c76888831c6e329c6578305091e0c44437842d08f636a40148d2114fe12bc67b8c9503ce02646708cef1a0634643318da90ef637e46de8493001614d413b85410aa2121c49f8a0b194e32bc3e383c70be206f426a8041028a02540f683fd0e9603bc1f840299cee00a408a8265119e33ac4ea88c5079e04f40a8882c8053383c24c8a87062237e41978447092636f428281dd03b605b44378da90ef637246ef88e31c36155c73b852b085a0ecc28a847b091e338453f8487088a10fc7538ed1028a1afc7128917152603641c783df07b600a428e83cf069604f44d3818682a72a1c15986ea82a3110427e414b94fe1e4c2c78511105a0104220810909f901063c98955105a010442c8402828b383c69086bf069a2a4c711851d071e0f7c13588fb0ab61ed46d880b50d3e050667587f681e303c454341398a122782006ca87001a2a2208ec4b7028604740c4412d8b8a1424161412985361062090ccf712e904463fe8cf701ca20b4231885910be1b6448f410f8a22205a082cdbd03ce329c657824d04ca233c67b809919e2340c376800b0a6609d4466824f04ee15041978e0f0d3e1eb46e4838305a6371439486a105b236ca079c5f5099903c614586ea81cb30841e940d5835a091a01ac035085a00342c0880902ca039453d893f01aa052c078842d14f624fc2c08809136610b453f8581053a183c15d84ea81e30d6c3fa89b281ab003421680e514f624fc2c0880913660034228842d01ca29fc0788a7b0aa224fc224858110122a140b2844b05360a7411182bb028a0d8c2c780d5028103c60068451085a039453f8a7b0aa211242c0880908961d9c36e867908822a1453d893f0aa21c7438f8a7b05d213d44b840e7853611d2072c00d085a16040da80e5001a06d40d4842d0b02059410781c70062036c464895481cb05943f786ad03ba076c2d589550b39036e14d83630446224a039c9550601012e2b78e030a7638743f54049925e26ca013c9550a2212ec3d5828d0fb2175a011c23f08760fea006c42d02da008c06d8023001a01240b6892d085a1ff401380e714f6163c20c83611319009e0118447129a1ff4006804902da24b401a842d14fe112c0398023001a05b44968035085a29fc2a788e10e3e158c26c804b006a10b40118191009200340b6820f004e04f409c820f14fe1c7c2a7856311c213644a687fd125a10641b080451162248c05282450b6a1e6c297871309fa13cc5188a21024229343748437149d012e53d881108320d8445885b30b3219e429786df131e012a039c1590e3a03c403980e481e329ec2a8881105fa10641b08045116216ac2cc80f114fe1544297865f044605ac33c40f1931e14dc0788219030a103c3dd813d144e0f2a06dca8507620e42039c5ab012a18f2025c1850f760c52011c00d009205b44968035085a112c06d800d009224b43fe802301ce29ec1cc40238ffa003417782ed009205b4496842d089603cc0118641041e02ac3cd89550a22248435b85ab0da210c2011c04902da0034177820f015600d42168a7f095e32540f3809919c233bc67b8d031a32002c2998d210cc609dc22387fd092636f418282ed1c6e0b7c1788af7125a329c657844b1cee3a9c4d98023009630347688e891272093409c826510de233c6d489e480971e6c22387fd125a112c4aa8511105a01cc345812d10be153c07d80ff01ae012a079ca7b0731036e20c880901b6039c53d839881b705b421683b10832202454282ed125a29fc06d8022819f154453d404b866a1dba006c04902da00d4216800d019e24b43fe894d0096039c53d83d50b1e2482025c94d0ffa10b453f84a5125a03cc2168a7f07aa23b453d84550e8a14bc3cd865f009503ce49085ab01e6039453d85511022166407881850f76289c20d40f394fe1294223844b025211fc20d40cf950a0ec41c8400d809200d4225800d01e600340d0806f02da00d42168a7f0896111c25284990ffa033c23f88f70a5a0f2c1eb83f70a5e04f438e864109fa13342a88a7b039a0b1c3c581de819f1ff402480cf125a37e408280e714f626ca082c0351cee01240678e37088e124c6de8d21192a079c04c8ce119de329c657800d0d4202d46758d05092a198c53f87f70d3e1eb46e48ddf11c6002c29982770a820cbc7078e1b0ab214ac320871d034224b422387fd092638dc6de849902da10b422589b312aa1444416879314f6248409686b70b56073422a87d50a5e182c4dc80d881e71edc06d40f194fe1c7436f862d09f9039622a87450f36197a06dcc9503ce02642168ce119de329c65786a1016a33ac6828495001614cc690866304ee05b41d88dbd0926150420c8ea7150a3a1c0378061107629fc34c8e0f1cee33dc3fb869f0f5a37246ef854301aa38dc072842d14fe1c7467b816d076236f47538a850c863a1c64a81e7013233846778ca7195e1a8405a8ceb1a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x2d467b81e7013233c468186ed0cc629fc6708ceb0fee1a7c3d6800b0a6609dc2288dbd1b9214f422784431d4e05842db828f051238dc01182230bb211ac1288df9128a0cbc41c89a51bbe154c4718e1b1c5e21a41408847108238ac70b8e0313fa37146d9812102be06cc05386848113377c2a14087981629ec0b08d210386325461086330e1e08bc065827f0fd23a3c2ba853b1d3e0cfc22b85c30b8e06fc27d888a810b39dc7438a8513a63a5c74c845713b6017c0ec40839b52124c6d88ddf0a86274a020c00d150e11442248161036a06cc0d486950d4a1a8c3538041001a06d454381610106021429780f702de081c3f7821914f629fc2a8859101110216543800d0892020c22881a90d4e1a94543842d0b0220244438a8502c202144aa404194fe03c44418041010e14bc07b80c480832a1c2168a890b022024443816114fe2a1405b828f051227e4049822314f628d41028331014e16ac02040b7838632545438a5108b202d4768887b1c1e10b473b8a890b0220240b08a7f150a3a9c69080bb14f6030405b40f1950e00d454440c5840e1fbc10c8a7b0aa20222060ce37120603ca05bca7f0aa212bc67b8c9503ce02646708cef1a0634643318ceb001614d413b8dbd1b52124c73b8e87150a01cc1208e971d3237e44ec889b016e075c060865c817734840b0842d14fe12bc67b8c9503ce02646708cef1a0634643318ceb0fee1a7c3d6800b0a6a09dc6de8dc90a7a33fc6d481cb0a861d1411481c70f72308406280bb1c6e303461b825f0229030653f844109f6133c2fd40b7833a1f144594089968a284405c408594fe288c088884f146a110428181d7078e1544377819a810700d454440739b7a33dc6d48898801b01cc00686dd14fd009e3e38818801b1e4c006808300e6009c5428a070436142c05c86df14fd020e3c98073004e003407b8a8702da3484753852f150a281c3268e87192a079c6538caf10f6221c4418b450172021c5448ed10316022404180850d6e051461080c1150e2d14441808701ee02e404180850112062c443816d150a281c05b843507622a1c21a8a85168a2a240a2864d0d6e05b429780f1102e255406e884b0fa617d420c8471150e0a2421a816d14fe0f1c011819b14f608642a882e881e314bc4a78537056a083c26d40b7810602243e38819150a193429780b6818339dc216862b08d6141420c882d1bf228d453f89550182239c257884b067e1f4c09c818901e20a240d08e37004629ec60584930e1e04120a2c16d14fe14bc29b82b5041e079453d41399b52348467b8c9503ce0264005853504d2124c6de8a7f19c2033c677853704020fa41b1812d1c6e1c1a08aca7f19c2050408a4073801a009c5428a0700e62a1444288830bae21c208acda913de0452067c219041e033c3cf40698e1a01a438a41158926377c6de8dc513fa23d470d85590962099c6d48e87150a21a44e988471d2e3a6442089d90816032c4eb811501b101ce0398a86825b1a8437882dc80e701cc3c9411d8f3e02e206ccdbd0926271a039ca89001a009c039890b12062a14503811d0c5501ce006887b1da229fc2578cf7192a079c04c8ce119de340c68c800b0a6a348433182771512221c3d38027150a281c6538caf1c6e0364013807281b330840708265025a10d445a80d9150904b669088cf1d4e2a145038e870c5636a46708ceb14fe16c4257864d19ee36f44aa85110ffa124c16882c30d6e076442f83310212046c366833f145228bc4d688d505d6275451081570d35047653f87a7150a193407941118c9a1c3438a860901be110409640f3885a04a420c829d0446285c38687150c12037c47240d992aa16c43fe81d90662219c049c50503b607744374073950a281c3158a7f150a19343fe882d12aa16c4288885f10b2216c42e844105821adc50e871702121b345148a2f0bbe145c54a815500f101a606f811c80531e1c2d38511080a252c1a240279512009c0a2800c804f009c2238a86804f00340148069004e2a1a034ca0b00d219cc33880b880d3040c034402782da111421f800d1512221c01487871416126428285150a5e07ec0ee81db03de121c44188850bae009c44188850bae1ff453f87870ef201fc3b38551017212d41fc8647027a04e4164402794f630341868df900e614942498dbd1b52221c24c8a7f095e33dc64a81e7013233846778d031a32329c657824d04ca233c67587f7049e1dec6e48ddf11c6002c29a823b0a820cbc43d8e0f1c3615643fe81ef0a2a05b471b80270ffa2d1429780f2804f39dc216847b0a560ecc04980d9004d01ce4d7818b02961d4a014c00d00522a24443852f09321412014c00d151205140148a8912f6076c0ee8a870a4a1d02014c0291b522a24006887b09323b447078e37110e14542828c9503ce329c6578c0d049a09944678cf7013233c468186ed001614cc690866304ee1dec249853f14fe338467587f70d3e36c422d85430ffa24b453d8a0b150e3a9c223843f088a36f46e289fd11ea386c2ac84b110d20a040a88dbd19c229fc64a81e7194e32bc606824d04ca233c67b809919e2340c376800b0a6634843318277092614fc3fe8a7b024204441cd8095061a32e465d86a10e8a37e40e286570f3601cc2ad41518902120c0658841065a0a4473d80f31ced052e05c85130739) (ReplayFast.packedGroup 6 0x80a16ec3b900e6107a16dc86709320e8c37142d983b6258a169c43505a50b5e1dc83b085a70a1421142cb99ee12bc4b042c589320b7c3c042bd890e140a15dc809070d048e0918a888573193c38b42b5966a207a0e6c42d02a9064e53f854b0f4904ce2638340824f217c161412385360a74111825e823f217c3584027925a009a080ce031c3a1564295856f039a14ea061c66f0b9502f605e80c3063103f6003841e80b329ec2cd893f00b220543ed8a7e80b329ec14887fd0b3624fc0808a7f0c421f6c2a8800d0ece023c27d880d085a016452482c502460eec455882f106214bc15c851705d604f415a811f058204240f7819280b329fc3b382910ffa166c02c84c907fe1cdc07a82c501f9048e53f888501ea1b7428b40fd81fa145a080ca7b020229241ff8a7e820311cc53d8291020229fc2a8800d0dce0ae2080ca7b0202154453f410194f6166c14882eb0ec60ad416087fd127e1e7c1658113101a048c09382bb0a5e040408b8516820314bc21681010c7e13343168a7e820302e41dd882f104e20c42b4816502aa040409942bb915611c453f80b9090e1b943168700857329fc3b382c5112d0ade23e80b8856b29ec2a6861302250ab6433849909c10a462cd8a4b12a61eba0bdca87053205ea146ca870892107a117ca8114f6166c49787670aa208bc2624215842a208213fc13b037606620f5c1eb197202640f38c9515b232ea043c0871501027604e8a8081b70a7406d40cf925a033a03dc06100f504e64b2813884eb19cc1c542178702085a12fc97b1511092e05185b880ef003c274406b95120ca4282406780d601da02dc2f103ba026c033405780ae016a00bc01b002e1ed2123c3ad0305090617582c284632a1c14e829b06c215ea117c0ad12d108a6433844c834f27ec0d3421b8a5e219c2824215960e2072103c5a700f3255403c42058ece136c15e84f50a96161a0a6c26f029907b621a89f882ef2a1c0bb841683cb2a1c215858080131e244ff800883bf2a2417687a283af1a1c36e8588839b3a7c74787e910d20d3c71741cb877210620e2c7a7083106f63fe89f2836b131c1cb403980720f8a0d9c43f088a1cb20d6c95b129a0ce20d4c94d05ad066e05682e0832f1e2437141918ffa13da0b8c3fb040a07740b8418d99d634143764171841e162a086ca8514062452047ca7b0aa224bc15e4077868e01dc086808e82a33a7c141815082532a1c0b2842d025105ae74389a31d1105a642f887282af0b0443640dd81ba16220aaca870892107a06ccda901b10546294832504ad052e41a84990a05051654088850b9104e63ec85ba82570b1c3f0412193e2009a08eca7b127e13e426e411590f624ea088c78914850416197855281ef151c41f4087810e0282079c1650c5103c631b8a5881cf24fc27c82fe818b21ec18a40c194f61544167409d85720adc26b40939d4e0a0a043cb45110a02e41d2824a810b3384675835314fd020e52b8a7e809b34541274007800e2a1a011c77b1305003653d85971361001e216800d00e6008c2248a89006a2b5c287809d001a2a240398023006a021c0068ad70a1e10640038129010a29fa003ca89006a221c0268e77001a114456b850f00e6008c53f86dd08923a1c542844f088638dc43d8e0f01061e2400488db0b62255452481d90c120c5c5148a350ada178c2818617109e035c1758333000e0e3c4a240838a1e3a9c2498ed114fe12bc67b8c9503ce02646708cef1a06346400585350dba36f40e18c210f1216c44aa80e103b211640308609016a0cfc51a844d19d6140c03f87f708f63034127812b04ee06c42a0846308ca1eb46e48093010502ee53d893f0239029e3fe86dd0675027653f8a7b0aa21b743b38679088224fc5428883110a0b2c3cf80a709ea02e411e865d0c961f4c3e089d90266138c07a88911015021e441888514fe11245428ad7013a0c3c2eb8197010e0612053ca7f14461f1c36e847d0ece15440c284b510160fc427789891045021e01e84be810b0a7403980230dba2a2401a800d08a2112454289030f1216c40ec86090446285a039c44b150d008e006802308922a1a020c019014d008e5438a890e823b4401a8887001a3a9c53f8a85008221ec011808514f601cc20380b90a1901ce53f800d00822a245438ea7006a3b443a0888710f6008c0428a7b0aa211442498dbd1a42070c64a855d08b202d46708ceb0fee1a7c6d48db11b8a27f47078cf719fe079c04c8cf11a061bb433187ad1b92072c47a8e1b0962002c29982770a7a150c2ac8b45085a12bc7438a8502c239dc13380731c6e04a414e891106c6088c10286851402021a039ce7714fe00340208a89150e3a9c01a8ed10e82221c43d8023010a29ec2a88d21038632542ae8459016a33dc0f3809919e2340c376866319c233ac005853304ee11446de8da90926202421684af1d0e2a140b0824100e637e474b8e99113611fc4ed89d903521de448380b903ae12e438f865d133201ea042cd21038632542ae8459016a33dc0f3809919e2340c376866314fe338467587f70d3e1eb4005853304ee11446de8dc90a7a33fc6d481cb0a8636c443d8e0f101210b45428161041e15f44aa80a7016e38dc0428407017206a421c8782816f0a7407340a7802e006c2bb4023950e383c3a08ed11a42070c64a855d08b2)) (q (ReplayFast.packedGroup 6 0x35c143801903aa002200cca85089212641a883ea802f000461080e10b4602140a0878d02be325400c801b002e00dc092839b036209946068ca70b1a05940df87fd0026253c300802d00e606dc416886100b9025e670818c805b2a1c0b2841f085900063158001150a00b4606824d0b460754004c1410012169c3268511140629fc3c6852f0ffa0ba4053838f105a28a4022885b0d82274452487690ebd01162888a030ce201142eb4013801e05ec0238013044500b60ee81db005901164aa87d9100e212a016ca7f0a5e000454281d50f2632540f385b1005a14bc0008a8503aa1e4c326858d0ece0114088862b140614443608a030f2616c43268a4b149225543fe842f104a1c5442e885b058228a43668a94805b05042d1855d194e32bc05a853901221e9c1028153005902465018870808b14bc0008a8503aa011433a8628808b2554288858d0f2601143ec87d30bae159418b883c808f2a1c2288212808b144450182d0800300040b68a86807b093413240218a5e1fb200fc5110f261784213400194fe00041268c0b181a0c3464a81e7003e025c01e82190ece0ebc43a8ca7195e2554010403d8f2600041268c0b003e30341868c9503ce14bc01e8a87051a10b201ecca70a2232bc4aa80210b1a17841ca80450a2215ac2fb85bf007a1f4419e82d0807b17ec29784010cba00f2022c49905da1ff419e82d1109e035c16083cb066615b4364403d821213ca010c141016a025c107820301f603fc444852f067a1ff43508511104a212c1608859088208842af85f90a9613644eb82b1117a0e9a00fc00112aa0da41268c0d061a32540f387930a22178400f81410aba329c65780b50a7200b4000879306d225541268c0d0a22178400f8141192a079c2ae8ca7195e02d429c830d0041007e000830d150e00f40f0801e807b09346068a870ece1e4c1b489550a22178429787fd126626cc0168629023e0b440de865d026210b414681030212175c2a284f2805b1ff4288807510b206f448d83b1026e0ee410a4021950e0b4c00f8809105a04fc425401f950e10d420c40018b4605040428c95079a329c132839b0de2005c53f878703920c3429785a700020a4c1cb40018a2225545438741101220b442580d7027e275c29c865d003e21842af85e106d60ecc15885f714f6181c0d18445082600840008045053600b432381d3041e011c28e86230122184410b803d01f207c2048ca810a5e1e1c158809103a60fca048c52f0d6a1c5c339867104620dc2016c7870a5e1ad438b86730ce2175c0f18371005a09ac540402194f6255428881410f0e003c29782230122062c14e8021035229ec3238371041e0e920d4c6b50ce20dc454082c50c4606a20f0c289051e088a0d1c52f05620f8c0f082b881f312741ab837901f2068a149ca8705260a64111400f801e005411143cd950e1124543841f08590f2e17688ac876726e438c43ad8452194a0f0c49b03c20f8a1d2c49d15010e8e3548693194e32ec4fb4315862a2a021cec2c113421cd2172c2e5063d0e6654080b908110e3e4ca80a6864f05a442f84f5064d08163548693194e32ec1c5417582ea08120a0cd2102821a7a1c5ccaf01690e0e2cf845303090dc605c88c885970504127408594fe338404281d505950dbe54080810fc103de53d892f0b2a03da1b4c24d0b1e30321b1c7870bc90d7e44382ed0a3508960ea822486bb26a453d42a9951215e415443559512126418843539a06346218aca8909320b7c28a41f78c8222ba012ca85004a05f20bfcdbd092628220beca8905be1e42012ca85150e00940be817f03ee0a8a012c025083210b454342e38b5621ec45b402595122a145438353150200940ed831505c62a2423884870b562024540892d04960d6c53f40258b560094404844900e62a2415181d5044629fc0008043000e24b431087cd0496221405c851106a90d6e53d8a810eaa188401a43558cb610121a9ca87083e10b21a8c0470f150d3618a8a88856f2a0453f8a7b056e08ba035ca89093201aa1a5ca890f6e2bdc03541278a0e049a1a2c48704a1044e3b38112868324cc45840a98152215219eca87052a0e5a0c9c76703250cee288834483f707ec1b1874083fb1eec37341fb83f607f419c8a808227152c089425f80e6107a0fec1fd0e82202410341fd8e8220240fd875708e20ce453f8487150224b419d81fd150e097c315875703f629fc216841f00e60b8c179850510ce0ba219dc24b045d0ce651e8a88866b11ac540425f950a2a243a0880903f6097c4ae8471062a0cd4243847f14fe20d43ab822e866f262c4998a81111a23c219aca8903f616a44ae849914f620cc28241bb83760672194c3c51ced0b564358a868117040c045425988fe273412c82d50276061a12cc25911750c9e59a881a807306f426080731406035c01c42c98cb626f20a8ce8f0ae205420d4c44700e60b242eb880503510c8e20e85ed08210c66542844707b90c5624c846881bf1c5406f870c861b2a1c0b684ac823b29ec31087750aa22c6c08e40c389e20482029c053074a030a0d3c8770daa069a0cbc197136a1b8a183ca87098e186a180c54f09b10bfe2b188e111b90bde2d88609044225c2174c0a70f121822109ca87098e0dc20a0c1d514fe33840a041af842606ba135c26b06860cda170c79b0f0e) (ReplayFast.packedGroup 6 0x1d9c36e836280132a1c6708c0b030202640db8531095e33dc29a8c9503c233ac67f804d04ee169c2168a7b0dba2a247688e7702f2383c3fe8019150237ec1a78355067211fc16f8a851d0e076c0ee800102663a9c0a980c91c6e24cc074800880332a1c54487fd0b4e10b453d87670dba05e40478551125e02b400c874f14962924146862b0e82107c542851100e6001c12e804301062a2414e890f044622aa041c9b30bfa17fc4aa842f02121c9c16184ff10ca08a450e401994f61d9c2a8801909f62a1c2d38a890ffa10b436e81791102020c4338499150a0b6c20f40838a2a141424381ef10fe020a119c7d310b208ca011cda91b7a124c01142db80e6114417442c785da221c4af42bf925a06420aec9f10b7a0afc0ae42b99b6205fa0dfc809040d0156524805482732a2416f837680a7014c09c818481d329ec3b38e971d3203a4206800309ea05a416382da81d320ec38f8a7b08ae20ec0df854b01d213ec187417b841e2a0416f847f02f61bea118ce0f0962017470d42219c1e155c2a98e1b069e37e4162405d84420ae4118400980120dc4197805c866711f41cc424785821fcc0c440f18eca018403a80f080572a1454482ed093200ac107833308de0efc1e383b703ba19b412343719b7a0824249897c86d72a1c2248136862b0c54543436995020b7c23f83c108520ddc24b836e86cf12ec2c1818486bb0ddc12f886705d10d461a885e70371032e065884080ab24c402a40978422025c165404b865e0b142aa852b00950d664348ed10cc90d5e1e2800681531f74054413f90f604fa1a9c3b9051904d643d8a3a805700ac09a4113950e059437f40dd8dba1c7c06e811285b7097416d4351946618221a1c1090ef90a5614a8626854b0a943dd809c867b27f411842cd84120b32162cdb105890cee0ee82b28667126428142c5843e0b12080ca811bf60402190c48b150d0c6e39e8a86862b0acc49b430f8f8a13ca14dc70305350c0e540825b08fe0c8214dca850e0a19743e984e084fb1e342f7424d849a329c6108a7b18161c3c13e829a859b25f4166823480bb386c2aa8e2f0a5621a402e42db86421f8418d8a7b00da251c3b384de84ff10b413f42d3892211e428a418d836e338c0c64193832629fa168c48714460c52167c66910910b264438504853727ac65d8cb91842148c14d40cb9c1e032a00ec1e1003a3252126cca7049900f601e846c858b25f411a82b9906e3712158c2190eca08020ffc79b0f1a07fa0efca89093e077a151c1d5124d0a6e4f5879d04050a1e084834c81932a1c2928740818f0324063828683c3078405a88cf114600f201fc1ed007e1f3a14cc0b909910a4e3e3892d1041047e4a6811e84eb09d454342878f0e1c3213ac43506e502a64048285129a02a2136ccff009909ae4aa826c84cb169c19d424f861e0e62070c0e1016a233c451899c849b072465788cf003a32544ce41d38416084429981b703a505ce0e48172846b378447142319bc223d2117cde10a8508866ef88f480131eb4004421f8f5a372a10bc77b0011085668b824e83d707ac677421383d633c2005c1eb0015026604c8cee84230264678420b8132002a0d8c1b108c108160d88462840706c467641e1849a11620c0c24d08650386070845882bb27c40f0415b82ba056c0c082eb0ffa1a32083c9c3020d07d61178a7e836b06d4543415182a22a0209bc137150d00862c780208227044c53d4055943e16ba029c05500a507c624f82da80f7017c03d411b8ac6046a007c37d001d04e63fd813883c71ffc13a41e18c76161c3e38a23132d00de107803683a7198c0fa41c981c210ca0dbccf7095e0d4a0d4ca1905ed068e53d8a7f0eea154430f84ed07f1068637c8942830f280c3638235031105ee54083430fcd057e5018a5282b32024145892082a3288c4dd413f92a20eea095ca8105be04aa09bc42d02ca12f2098c3b908562082092c9ab151102a6054884a823f1ff40ac411b8a9e1c7c47084d8821f1b743c485b0821320d45444107830a18c416441038b42159408740ff936e26e442a40fb8f86138c4778349150103e616082c3140614242e240e592aa0d6206bca7b0a960b3a042c6c7164e213202ec7e902a100e6540803504ba0f9a010c793004100de0b68366805b088c22a40218a2225542f0401f890e134200ecca709860e2a00dc60509b1006653d859b06b9005e08d81070d75005610f820a802710fc2228a928023005400882a2801f084421e88e8801314f429f88371b91000653f8a870002308407085a3010a05043c68c950012329c13280e50736303465d86a10b1a004c288800f074619c4339878d0c56255416083830ff62092007c511028216343c68019028207e40ee858d197614443c68013001e159400b895500362024186801e80371e341818427080a1a7200cc5eb12a9005e0da8213150a01cc3d540138a5e1c7c3ac855f0d2e075438b400982ca004c0008c2101c2168c0a085a7010a18f43c6810f002e057c64a80090282169c3c6810f0abe2554288894f0ffa1d9c2df873f005a01cc2248617037a2a143ec80210705002660681b10032211400e855f0ada144416f800914062a1424c826b030e0a1c0d08859007100664aa87fd0282169c00c816509590066004883505da2482004c9550a221ff441682d110b2))) (q (q (ReplayFast.packedGroup 6 0xbac16181930d19006e496813910ce02a4496855f0a9e1c7c39285b1115222943c287990222006c4e540a98d1e065c58b860880db288c3e380c30e4a057202dc05b15020b7c235405b80ba2a1c1238a8100b61ff41418955024e05e409c879304e5016e02d8a8105be11aa02dca81150e0174036847f1cee01dc6fd8d21048e06e46708099036e198c01181db03ba149471b880905062554093849319ee12bc0b98da904d236f42a0832f05be0d3c0bc8ea702720d544338e8700b6083410e80ab04aa1f841958e0f0406239c19f405b80ba2a1c5408139092e219c16f824702f2029c02d847f10120a0c4aa852f06de010c054879b0b62182407c40a983b605c2036c80900d9020610182951c1d01b6141805d150e2554093852f1502091c0bc8139014e219c036879b043a0bdc1b4825e80db2a04543805d0272219c0bc80a708fe0a0c4aa81270a5e0b7c123806d041a02ac12a87e1069208cc3c98a1c80db2a0409c849710ce0d5402d847f02622554093852f05be0dbc04083690f1e0954184825f015601b417b82190536070203bca8700ee0a1430d407783ca0aa402e8a8712aa36f40bc829d0fde087411581ef1d0e091c753828303723484147828b15da38dc03b888705be0a5c6fc817708e2097c22181ab1402070c1d5821103a606dc670866319d607344ef832f02020f1c73b8945076a269474b82031c1e15ac51980a880ef2a1c1458e3715da0a241548dbd00ba05e414e87ef043a08ac0f78e87048e3a9c14181b91a4211c4282841704be219c22181a50356280465c838b0422074c0db8663039a0adc70782b908e20a241e3807704890ae673b8945067233844d28df919d60cbc4ef810104063a5c1da807704890ade4aa887b0ad602a60b2829501521a22154ca81053a0b7c235429d950e05e40ee81db10dd09ce297886704e60bda14ac56b1466065a0c9c55f0b621c942ed819282cb28cc0b2428d93ba223a141ca85150e04fa0e4cdbd1232124c0448a85060a39dc74481c884ff1094397838906c90726023818a837307243308c20832f19140dc852f032d09e60ed81dd060d09de4878e3684db07740ed8314848f075434141299c06132c295812883df2a1c0bc83208327227c180418b841236c41108dc50a5627f42b7823103dd05963ee894d05fd04a64348e17025104de38e8500824b062c09241299086023a089c15504ad023e73b819280bb2a1c21681650012091c3fe805d022604dc1b58129083201cc542829d0552023a123c24715122a0416f877c848f2a040048a3906aa2a120e1c1c30715082e0aa88c10fe103560aa80d4816b070c05a41939cf6064a101c553099614ac1ac41ef82c621a40f7825683e73a7c06a828302a907be3338154832739dc0c9872b0506055412b836d0ae606641828e8683c339ec0c941cd9b7a124c2a041b19c5609e20d7c32d0ae106663f4857083271fa474841919c3a38c20bfce1b0aad05ee70d8e3082e7082c29a400b801614d20b3c20b0a65058e768846682b73b4429441559da20c9209fc165039904ce1728a8882630b7c169411182c6056a078c0f114fd03a607481b0821f059c16c4101859a0dc2074c1e10405036e392868e81af28cc1a8408f92b2049c36e8a33011d02d60b980b4810736a415c407d92660e7202ec92d027d014e2cd811506820d0c540404b99ee12bc1364047892636f448c80891d120c1473b8ed11b6205fc02e81010952012c0be8df880570ee420f4009950e00240298a850dba011c5408a2302f21f1c15d892d00561d2414684b50e8e0b04098402b950e002404180471502014c54286dd144600ac39280f1150e05e41a98a81125a0c840c8402b950a05e415d802b040d014e06d8047150201f43ab87490012288c54384b50e8e020c07482c1151214443ad84070eba1ff40a282c301ae240402940f387920662074ca8702f218a203ec07d01b7011c5408a890f6e0b1a03eca870012011c5408a890106051406b87650b0601f42e685ad0221035e0bc842d041e0c6c20f8007078a0f2402184710cda088a023c04705462a22023c04706aa2a12053c4250886107a047c78905ed011e5438a8902f20b7c02386dd085a0d72023ca8702f22a2419c81db03ba011a041c0090dba023c543842d01061602047ca811446003415b4083950e10b40bc808302aa2a12041ca870ffa1b7453d842d001205e4544835506220ce4288819310ce076c0ee84c70566097c499832709ca091c4bc85f080b710a42428381035d006621583b9057d0026544800905461edc54082c680132a1c36e8a8902f21ff43c4805b00122a1c544817901e603c400c8155083e2a1403980a680b72a041aa831106722a1443381db03ba043c304804712aa03e200cc0f10f121b7421583b9057e0b1c1d687248013002436e8a87151205e413f842d00b62a1c2168009041e2a243fe86dd03f605e404187491496292414687410c56107c5428073000e010c4aa842f0a2e04f40cc866d0031020e00487fd040e083c5438295085a05e418d86dd150e2a240bc812301b62a140f9825f142e0ba202dca8102f60d5419c82df00b62a140ed813306b900660d28a5a8013002436e8a87151205e43fe80190e9e0304540835506220ce4542851110ce076c0ee8609008e035c16082c312a9006653d859b0012) (ReplayFast.packedGroup 6 0x1ee2a88a230b8204d2032ce0f069e132a00fc01f1511011625184c7029e09c200fca7f008a007c53d84710672121c54086dd00fd007e022801f14fe01ea006ca7b12661d9c5408551001a131443d80ad0c5e019404e842d01da097433c407b964229ec3b38471090e18ac3fe807b050e240436e8a8500be03e203dc33915020034238848714f622ac0fe81f480e30ccc540405f94f6017c038893c80ef05d453d404586722a1c0228a7f085a05b400f841f0a6e086454080cf14f62a042a88073126611c4243880b00f6243414382c90176221407a80ad150a219c325807680f711c42438a7b15021544499835b00721654055407794f62a042a8880b1266050c25b839f022e1b7c4e1818901761eec0754045803e2a1c0b68a7b12661ff40228337121e29fc4958a810aa20474495842d0636107c1b0834500710116543842d14f6163c499816d14fe0ce42388487008a0bcc1ad841e808b007c54383391bf234846d48c0b0302338404f82690132028c4a08663042e0cbc6108a7b0e1e29fc540811d192a03a42a88471090e383c216893302da33dc257820500ee01ec753862b083e011413b803880f72a041e280fc80ef11c42438339085a29ec2c7893302da0a1c1ad841e80d3280c74c883b133201ea001ca85070a01a413d8003068e0962025c5630e3e204a00fca7b003e012c53f859b0472078c53d859b0ece29143388299150211aa022ce87150a0854520804480cb2a0437282a50dcd012e53f801f0c5629ec3b58505126a219c24c892b04a2121c542864d0dba1e1c06f86090ffa2a1436e80f9120607d200fca7b150e10b40b6850f009601dc543804b02da29ec53f892b1502154449f806505f61e4c00f8a8702da29ec216850f014d007e542864d1466007c3714077929a1d3443d81090669007e23888d1118e007a032c2fd14f5012e543816d085a143c53d82f914f629fc3158a8702da10b4287830d014e2a1419c8df91b7a124c6908da918160604670809f04d215041978a810aa2026423884871c1e01dc73b81df08de02cc0db89df0096219c3c98db10106088448c823104ce01940578537043202d2032ca85095e33dc7438a7b18163084387811d192a081448f80d91d4e019205ac64d0dc6144447385e902322392053c339150224fc1a6835e80cb380c70b8e7700ca12340478929036215cc7118e250df2058c47980a6808b36f40224077950e10b40b6841f06722a042048077110e0bcc1ab82508167302c67580a3015e0072055c7750aa211c445584870f761abc40540a994f613d405f86190569029e46081f2814b27a40d340a394f61c3c6108c0b19d602d412640458106011204fc09902cd020604082d4808b39dc5408df90202380c0bf8e170a560644434808f1252210c2b98e231c4a1be40b188f30416095a014c02902060112040c2f10e7501de3e389f101cd004e1f68013083d01b63268a030a221e4c17a405d804206f202dc25d02d1010628480b2803b060400e403383d606da017c87b02c9006e3fe862b00da017469081b9003632543308c2101c2083c11281d3042206dc331805b1b52085c01781611b7a124c48c8089125a00cc02e801b005e01da019ca0d0a3211c471b82e304960b2402e801b00b636a47538a871a4206e464a866118420384108820f044a06dc331802f02c201042168ce1083e0d5c0194077950e083c1128161063610b420f8007008602ac0f4822280db2a1c542813e80b72a1c0b0805a806739dc69080e119d6277c6d88dc508fe37e4110821f09323a1c41c89fd0462380c43480330502023c0c581a1108500be3fe802e80b709b40f687ef034a105a017c01b00b60174017820f04f21462017c02f0036016e04f8a8105be083c0b0804108fe0ce41118255017a06ec095402f80b6017410782250a3200bc297816110ea16c44aa886701fe097c543842c80b72a0418840339c2e28e4707402f950a2a041aa401b950e05e431487fd00ba2a1c0bc801b0fde1e6c141807700b6091c4aa84bb125a049c01786df0066221c1768a130ee500ce141805d150e091c03b805b02f2006c3f7822b043a029c238879b12aa049c01786df006639dc4968493037233dc25781731a4236a41348dbd0a820ce46fc832f08f628146708099036e198c0118ea7069a3a1c036801b00ba2a1c1418179048e01dc02d87ef0f362554093802f0436239a036c33f0d1e0a547078203141a38da019c92d01860d9a017c92d0b621a3c09b86090562219c164824a80371ff402d807700ba2a1c1418ea702f2091c29781db03ba34840dc8ce1013206dc331849319ee12bc0b98da904d236f42a089190112029420c8375089e028c49684bb1c6e0e1c7438955024e00bc297801a805f37e40118033110e0a5c03680a9049600bc73b833f0d1e278c04040ff824e06a40ec40a382f2028c176861d12da09fa052c95510121494093892d003637e401180a90d1e18dc322871d026e1c2c10c87770066221c2ce80a504961e6c3e48317145e28a42ee8240806724b409380a90d1e04dc3bb82951c1e18dc3858075067e12ec0368e771c6e044450e8a2f145208a4175803301fe1a344508e871c4a080a088c1370eee086431b870b0c8a24b43cd8799162e02940cb871104520bac01988950d1902a638f87250b62288450d87850f32)) (q (ReplayFast.packedGroup 6 0x385c182805880fb01cc544816d041e11fc09c82df0672219c48381dd03b601ec003825d04aa0c2c189818307f60344170816905ed01ee00d806c803315443ba801880b72a141828e8915120b14029806b099605ec70b89dd0dfa36f418c83f703ee234a00cce231c4a23cc3fe892d0956234c1de801900b608f202cc8430332078403e40479c1e08d402c8e0f008e385c24989dc808f14ac707817b10d201ac4948e971d3215cc4ed840d00be195c03d82568013011c19e800881072a0404182a31511024e36e845e810718ac3fe84931b7a2a24540847f0036329c2578cf7001637ec73b8da91c6e0d3c16f835506720c446708907150a3a1c43381eb0c9a280c0db823b0a82020c70781050a5601dc3c3875b011a0cc406f89550b8901de70784931b7a2a246fd8a811b523484331802300ca21a4494857300be095c0aa80770dea210c70b89dd0dfa00040364083950a0e4200dc01b151101e62d58078810316ac44e4071940606f2001c003151100e66de82090105004670b819110d20a0442181af10a601c2004c4cb00d5000e0048003150e10ac0ee81db05660712004c039012600e453d8249150229fc2a882ab00121dd4405863101021af400881d1030a04bc362409395ee024c2438250812729ec0e8801114062bdc326846b14fe29ec3ba8011150202042a8880b0c6202e40c286bd025e1f6443e408f8fb2057a01cc039011e2a1c00181dd03b60acc375408f85be11aa01cca8100722a1c001843502da0c6c20f82a7000d00e6049849f14f629fc540892f011e0bc417788870071024e16f849f03aa1412014c787140600a201cca870ba629ec2a8800304ea105c14780390af20aaa047c49f03aa1412044c05313ba385c0c8806a8107124c0254045808a236402c408194f62a044978551110a13440a38a7b0eea154437080810c6e1c74380408194f624bc2ca819b01ed01fe3c985b111ce14bc50b407180d201c406a404981720122035c869050215bc02f806b04ad01f60348071022501ee42181550dea01da035c92900d20552008c011150a2a24001806b03ba076c0a94011950a2a24543800314f62a044aa858f125e00440ee81db10de0acc39d82ef02990046143834d0022056404040779d42024a038ce9f02b501a674f809280bf3a9c0b14059845e05fa029c32f02fd012e0448552808f08bc2a94045845e155201ec62b00f5004e0098a86803f0114542400d826e29fa004ca7b14fe1dd44978551110e220c44282c9057a14bc40581a30c6228fa001ca8714f6007c01e8003001200345448adf0a5e014c099842d0c1e2a0420c807f11fe149a006c01f007a000c5438a890012011c54081150c1e0c6c21688ff0842149c0064047803e00245448adf05be0c7a006c00314f629fc01e87670c56007c297859b00be047a004c00314fe00f40a48a87000629ec53f8009007a166c0064009861a18ac53f801f0a5e00f40018a8905be11fc3b8804b0292047a001c01f151207543158da91816060453f803d0012007410881671512007c001852f14f60b3c3c380010662011c54080691406016400f8a8900c101663fe8a8700b220b2034ca810aa214bc3c383310ece01a471b807080d30bb4114810a808f219c09c40039512007c0ea8a7b007a023c2cd89330c560a4471b80471512302c0c08a7f0012007410881671c1e1d9c2498dbd003e36a40c6823b05963a9c2a08919011201dc73b807d14f629fc01e8009011e2a1c54480470c560a4403b842d1cee1ff42cd878701ba03e44ad84931b7a36a46058181003a08440b3818d0476150400f82cb12320224753864d1c6e280c707852f05be0d3c09c817d10ce3a1c00180690406062c0118001018237ea03eca811bf215440608023015a00040bf83bd010604a203bc62b14fe00f43fe8a7b0b361e1c06e80f912920b0432689331406078c3b3824f00aa01dc054807d05be06244f487d303ae0ab407d856d0359023e00f8a8900c307740ed80c8808f2a24605818114fe00f4004801d0422059c3158a7b003e36a40238a8100c238dc060800103aa01c60f184931b7a063411d82cb1d4e150403881c880c32a2400f81db03ba0322023ca8502f900f600f8a8903aa018401e8a7f14f60bf429780d7003e2a240ea8061007a29fc53d862b1d4e124c6de8d211b52302c0c08ce1013e09a42a08099036e198c0ed81dd0a5e2a140648e37011e00740a0804705a217c2047ca87027d018601e862b00c201ee543842d02da107c039811e80c32a245438ea7007a18ac2498dbd1a4236a46058181003e338404f82690a8229fc0ea8099036e198c0ed81dd0a5e29ec3a080c9101238dc03d806110f605940e48a85028204fc00e407b803e14bc53f8a8903aa00f4540804b10ce0c42030c93f064e01ea01ec62b092636f46908da91816060400f8a8919c2027c134854114fe075404c81b70cc6246404484af19ee076c0ee852f14f62a1c75380a30aa202ac030806f095632540008db10106088411889911cee032441d82671c6e062c4348e87011e04fc0658ca701b21a8401e40ab94f62a1c0b6862b085a107c039805c81472a04543816d0e8210b40be8809083e2a1403989550272219c05140a78d420172010c0210259028e53f8a89003e0754315852f11ce03fa04ec42d0792065203ec7fd00f9) (q (ReplayFast.packedGroup 6 0x18a200fc01f06ed009e5428354803f280c3fe80550c9a1b743c38867055a117c06f83310fa61c8438d818901f20ea44e480a48013006c326801700221b743c385a70be632540f38a8905be329c2578cf700160d3c7078da91c6e39dc315813906aa11ac6de802910ce338474380010926280c22f80df066207ac37e80410e4606dc04b80670476085c48c87a1001100460088a8506a90046013801f07a236a400d8ca7095e33dc0058d2104d22a1c0b68a890042085c16f834f1c1e005c71b862b0ffa10b41aa846b1b7a107c74380010926246437e8039067a01140084027803601b2010c01b194e00ba00fcda90036329c2578cf7001634841348a8905be2a1c0b6834f1c1e38dc73b862b0ffa10b41aa846b1b7a338420f8a851d0e124c0f58541036e198c48c804b0a5600f403b4019951207541a54017802e00640108017003e2a22010ca81004e24b403a806f150e05b400d8a8903aa089c24f87fd12aa280c010803703fe2c843ad808b04f9009e5428a89125a2a1c0ea828701ca257c2d580368043092c0848504803f0b7c3db4019950e005c00c8021008e007c00c8017150e00840238032803f2a14543816d151207541a6828705e2013400f8026808f2a044968a230942153c480890d02a22a2407180ef044e0c72019c0711512127c54481d5150e05b4282810905ae0132010c021002d00ae4aa838c804f0b740de40219512075424f82df0a09005e00c8027002e2a24540887b00662a1c0b68021009a0ee40158a8702da0ec2015c2dd023d005e00b80470e3a006431c8027150224b4543816d0ffa00ac3e389f5041e2a1c0b68048809b2a043e3892d14461ff4050402b877219044c0802b099a001c36880f280932a1c216809d01f9011e5448017150e00640b680271502288c024804d012a015c10782e10ffa24b402d80470e9200ac00387c702da262404e88d5094d011e5438095150205b41078a87008e00ac11f80070062027202dc7fd15021f1c4968a23014202c414981090e6a11043ca854f02a2038c0f8851d02121c5c2c48647150a02e4137812480af14bc3ab8454809b1ff454087c7125a1e4c4aa8511064603e41608a8505261ccc0154049950e05b43144027804e2a22023c02b0396010c003402786aa009c010804d0c821c745428e87008e1d3c3ab871510ce04e2010ca8702920084024404d950e05b43144027804e0d52024ca390049009e024801900362a14743864d004e04345018063008e1d243a787570eb602340c4865d0f4a03342c440478036329c00b8c9503ce280c0208213031a36f42578cf71b5234843318919008e1bf447e8ce10cb1011e2498dbd1b52006c65384af19ee002c00b8c9503ce280c0208213031a08ec2a0834f1c1e012c3fe801907a22a1c0b68e37067a0194434842d0502011c20f40498036006402487490eae0d5454289650c9a259c0af8979062225fc43380c707f101266908049150e05b4314404986aa124c6d4801b194e12bc67b800b04d236f42a087fd002e2a1c0b68c9503ce006471b8a851d0e04341e88a031c1e01041a78213031a33843318659123223f402586fd067a0194434842d0502107c023c56f00be095c0aa806910a6210c70b804593ba37ec01ec92d00f9009e543816d0c510086107816d08aa0b8432f4017803600843618019139e2a144f887fd004a0d545408145125a009c14980c30d86273c54282d103ee19044b7810700ae20a4415801705ea19ec3cd816f0e8d007e5428a87003e0e4a019ca23125a1f1c062402f9a42198c670803280432a1c00c89f100360084542835505a22a0449687c702da1ff42568121010e19fc4cf4021803601b200cca8700360064041816d00421d6c3158a89044e1ff42568264804324b401b87fd049604243db401980322a1a00ec6410d860e8200cc16d041e006c65384af19ee002c041892d1cee36a471b8a890ffa18ac6de849300422a147448305003221ec2548081022a26341708d2104023384134865f03d6150401e81b70236198c2da8919181a00740a086fd067a01141aa806b1bf20a3200cc021150a0c14744862b092605b4216841f00e636f43fe801b194e12bc67b800b010624b473b8da91c6e383c1aa8ce11bf207ac0db823b0a82011c2498dbd1b52329c2578cf7001633840f581b70476150454283551bf2383c1828e891cee38dc00c8ce10cc60134690865901e2007401740198046016c029806b0996017400e8c0d03a2006436f804880bb196447e8d2101e21d6c04283bc808f325400381e700821964026809900461bf40444041994e00741c58c0d014d00be606805c80432a243fe816d041e020c496802110f60204017811505c2027c01e402180361934544862b092605b4216841f00e636f418d87fd041e329c2578cf70016020c4968e771b5238dc7078ce103d606dc11d854100fa37e4010801b00d9008664a800703ce010c0208ca7003a0e2c60680208083196402689190046026402986fd0a56011c4ee8e871c2e0f840bd810f10d20fec02c82e11c46389437c879711de23cc130826305420a7c018866d033a1ec409e83c30082117432b84710cba1334297816b0e29027e32f820081330974544842d02da083c00088fd08e23484489848707861d243a7875b05ce12d4121815680b3383c02389dd1d0e) (ReplayFast.packedGroup 5 0x14fe000c3158001150e05b400280070e3a2a240ef831b00c202dc50b8092800f006c0028a030c9a2a1c0b6800101222a240ef831b00c202dc03f8809142e19c40e782c1011e264a002c001150e05b4542812306350006002800900022a2416f8a8708d607e4005400595122a1c0028a810012006c3c382270e8218ac0b688090b4e00342888955095a00ac3ad8862800b2a1c544800903f605b400084350076083c00d87870dba2a04007875b0c521d0420f8809051e0a24039822314b609942388015045a0014243847708f6001c5428725002606cc07886c7050e0dec1f2818901a624bc0a3400f80122a04006c1bf0e81001600d864d151207ec0b684350076083c3c386dd0e82107c1478289044611c424380070cd21d943928237030e1b2c3408005033e202c09d82ae800f001c1e182e680130024543400b95120ce402782d480131ff40058001086a05b401d81c7041e00fc0048a81151211fc12d800f06fe0b7c188812b0606125c3e5400b80122a0400d806d06aa2a12004ca890002006c006810900122214441842b0b4a01b432d80b9150a063c4cf800b050d002621d800901360fec159825304d6134a006c92d04962a24004800080170cec210400980a21152000c7fd00122a0400b82071512005c0048a810002075424f82c9125a1ff428d400195122a1c00e8109003236a4690801b194e12bc67b800b04d205b40108217041e00447078009150237e400b8e370ffa18ac216831b1b7a008c20f849300f22464029845500021154297801b041e05b41708a03085a18240068867000e145402183c30cda00b2000c07b000e000402186fd005a27740188e1700921ec40c88e770cae21a42958058803b0024540892d002e1ff428d400d803a19f400640199b52348400d8ca7095e33dc005826902da008410b80111c1e00246fc8a811c6e2a14744802508aa076c0ee81b51b7a008c24980530032000437e89dd1c2e064400f814b085a0c1420f806b0652001a00fc01b004a11540ee816d150a076c0da8493001237e46d48dbd0032000437e89dd0042008c0088e0f1c2e06446908ca7095e33dc0058269042e014c24c8e89041e2a0471b842d060a107c03580351cee0f2430a866d052d006600d802508aa05b4542852f041e0b843fe849900122a04496801f0212220c44282bd0cb61c9439c80db003213da00fc0090ffa2a0449680170a35006616e86c68023005c00480111501002600c800914722a141aa4011929a1ff4496887b1245002654482df0012075424f85048013009c004801115120b7c00f8a8702da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080008000000004000024008000000810200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080008000000004000024008000000810200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080008000000004000024008000000810200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 59, 87, 98, 101, 122, 159, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080008000000004000024008000000810200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
