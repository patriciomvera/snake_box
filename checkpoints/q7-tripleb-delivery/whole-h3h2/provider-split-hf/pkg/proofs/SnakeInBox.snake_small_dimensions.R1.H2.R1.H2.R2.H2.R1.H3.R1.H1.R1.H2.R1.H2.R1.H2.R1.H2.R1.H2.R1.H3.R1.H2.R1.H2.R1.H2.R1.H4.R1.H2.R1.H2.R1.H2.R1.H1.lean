import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20230440841)) (.fork (leaf 0x15a2ac4682d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x16e27c4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd45a1246)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb4d62234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13a2544681d) (leaf 0x144681286))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba24c)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x11f80e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x15222414809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfbdf03de)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635469893)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc5582f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x6a054)) (.fork (leaf 0x16629451883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf4de2258)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43685d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc5d8b3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be2844f897) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xe65c5388)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1aa2644a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121892)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x101dfc260)) (leaf 0x1be33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x107145) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13a2444688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb8d6a236)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5)) (.fork (leaf 0x1822844f891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf0dda256)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021e43b859) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xe3dc024e)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x120810)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xff5f725e)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12681c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11e80c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf8dea25a)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a859)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb0d5a2b2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe95cb252)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2744a815) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd0d9a244)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c45682d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63d479873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd5da4346)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb6d66234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844f89d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xeedd63aa)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758723e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12f82e)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e440879)) (.fork (leaf 0x17e2c45782f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d893) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xbfd782ee)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x1c629c51883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12d8aa)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043f879) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1a233c668cb)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1be27c4d897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe7dc8250)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xced96242)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b45582b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x141852))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd9dac248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbbd702de)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5602c)) (.fork (leaf 0x1822844e891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12c828)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17e2ec578ab)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f89b) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x128820)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c54869)) (.fork (leaf 0x1a62cc49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xcad8e240)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1005f925e)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfadee25c)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23646a859)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb2d5e2ba)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xeb5cf252)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x114a27)) (.fork (leaf 0x1ae2644b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd259d338)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x150870))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x105e04262)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 16 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x132834))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1942a845)) (.fork (leaf 0x1622b45282d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb5d64234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4e891) (leaf 0x1478de))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xee5d5254)) (leaf 0x19e32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12781e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc658523e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xfcdf225c)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e635c698c3)) (.fork (leaf 0x102175) (leaf 0x10d613266))) (.fork (.fork (leaf 0x104147) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2c4578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d88a)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x73066)) (.fork (leaf 0x15629c51883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xf5de4258)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1be35c678c7)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1be2844f81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe75c7250)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xcdd94242)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda19416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd3f8)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xba16c2a853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb9d6c236)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7)) (.fork (leaf 0x1822844e899) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf1ddc256)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1622bc568ab)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe45c124e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23a473869)) (.fork (leaf 0x16626c49883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc9d8c240)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744d895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdf5b724c)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15e27c4788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12e82c)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb1d5c2b6)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x110a1f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xea5cd252)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2644b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd1d9c244)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x10416f) (leaf 0x1318b2)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x124818)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15626c45883) (leaf 0x139842))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb7d68236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c460881)) (.fork (leaf 0x1822844f899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12b8a6)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c69897)) (.fork (leaf 0x106a0b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219431845) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a228448889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc7d8830e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xfedf625e)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba35469855)) (.fork (leaf 0xf21dc39837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d81b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdd5b324a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2444788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc0d7a2f2)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf7de825a)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x20220438841) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x129822)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x122814)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1035ff3fc)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d432855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20238440861)) (.fork (leaf 0x1622bc5588f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbcd722e2)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x5b036)) (.fork (leaf 0x14e29451883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf3de0258)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43a86d) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c4d81f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe5dc4250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcbd9031e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x130830)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe05b924c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e27c4780f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef3dc)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11a804)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12a8a4)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x123816)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2f4568ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x106605262)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc29833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba15426845)) (.fork (leaf 0x1622b45288d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd4da2246)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb5563234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e899) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd4254)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2744a81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba372)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xfc5f13e0)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e635469853)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x101147) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc5388f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744680d) (leaf 0x125643484))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x72064)) (.fork (leaf 0x1c629451883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf55e3258)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba354668c5)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14227c4b81f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe6dc6250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1131ed)) (.fork (leaf 0x16a2744a893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcd593242)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1025fd260)) (leaf 0x1de37c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb215c2a853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd85a9248)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb956b236)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x85)) (.fork (leaf 0x1c22844f891) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf15db256)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e434859) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144858))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x120890)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xff5f73ec)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3544a855)) (.fork (leaf 0xf21dc2b837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d81b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdedb624c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1de39c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11e88c)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf95eb25a)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb155b2b4)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10f1fb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe9dcc252)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd159b244)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x131832)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x15a2944682d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd65a5348)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11b806)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023e460881)) (.fork (leaf 0x14227c4e821) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x12b826)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16228448889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758730c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xfe5f525e)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc39857) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb2362)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee39c71867)) (.fork (leaf 0x15e2444788b) (leaf 0x126645488))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc05792f0)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043f841) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe7dc838e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xcf597242)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde19c17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1035ff260)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d432855) (leaf 0x133836))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12581a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbc5712e0)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x5a034)) (.fork (leaf 0x1c22844e891) (leaf 0x149862))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12c8a8)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x104a07) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1722dc5a8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2844f89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1288a0)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcb58f240)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1005f93f0)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744a81d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc3d802fe)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfb5ef25c)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b23544c859)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb355f2bc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12a824)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd2d9e33a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x105e04406)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b44682d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb6565234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023e478881)) (.fork (leaf 0x1822844f89d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xee5d53a8)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13583a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145683286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xfcdf23e2)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e635c69893)) (.fork (leaf 0x108175) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e638c59873)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x79072)) (.fork (leaf 0x16629c51883) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12d82a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1de39c678c7)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1458da))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe75c738c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xce595242)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x102dfe260)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd95ab248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2744688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xba56d236)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x87)) (.fork (leaf 0x1c22844e899) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf25dd256)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee35c63857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4d897) (leaf 0x148689288))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe45c1380)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239c64869)) (.fork (leaf 0x1a626c49883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xca58d240)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722a452889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdf5b736c)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e27c4788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc357f23c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b452825) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e8ac)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a899)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb255d2b8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1141fb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14685c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xeadce252)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2644b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd1d9c336)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b45582d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105603262)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233464851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x103145) (leaf 0xde1ac2784b)) (.fork (leaf 0x1da2f45682d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x124898)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb8569236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x20238460881)) (.fork (leaf 0x1c22844f899) (leaf 0x148860))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf05d9256)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b869) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc56891) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685286))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe35bf37c)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23a473869)) (.fork (leaf 0x1a22c448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc8589310)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfedf63ea)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc33857) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdd5b3364)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e27c4888f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc157b2f4)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xf85e925a)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc738e3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x10d1fb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1298a2)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x122894)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762b45582b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x103e00260)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2c4578ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f63cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf45e1258)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xe65c5250)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3345686d)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x121812)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b9370)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12223c46889) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfbdf025c)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746689d)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb4561234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xecdd2254)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x123896)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b45582d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x106e06262)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x56a172c7250a4a152a171ca1905dd0b5e412815a85ab1cc44cd42d391be268c19a83b285a30324076815e859f18f452a863e859326744d2895711de1adc3458689051a056c3c588bc858b152c523854885831e444d242bd91120bc215cc73113350ade4cc861314aa184215ac0d102b50ace1b68a0506dd0a7e46f829f14460eca0cecc31033a30ca157c7e914d21f9a14fc8df053e268a143c28713410ab64d2828d041d0aae1c88a0707250aa619a833b041e269a152c7ad0ee61f5a14fc32d076d0a6e0b3867f0b6616b214cc9a70cfe24fc49642978b8618f214ac2d705a60572149c72b0e6626ca148c7eb14ce1fba146c89b113a056a145c7fb0fea057a144c32f081d0a1642f828484ff09f413f8156850f04fc41d828590c6057a141c64104f626941a083e5077509ee3238a510c8109be4a4893f081509a621f840484ab205c40d815a84a709ec13c815684a30cec4d1413f934220dc09f883a849f09bc1358156849b390472841f383e63262125c1f3192d09260f98c94848f07cc649424583e632420c6c18d1749090e0c68ba2848306345d0423f831a2e7a11ec18d173906960d28b96847706945ca4239834a2e4a11bc1a5172108d60d28b8e835706ac5bc423383562dda118c1ab16e908be0d58b72845b06ac5b8422b80162da2114c1eb162d089e0f58b14844b07ac589422383d62c42110c07f15e907460e88ae4842b074457141db83b62b5a0f6c1db15a9066e56381ed03362ae2109c1ed156903e64ca80f8842324fc27786a6841f26944aa878f11790836411831d05d9082617f82ee840f191c51c864483fb09d40ab41fb8b7a19120fcc64b0b6a18620fbc5910b2626ca0faccb10f2232ca0f9cc8d0002323a0f8cb7b0b6e2df20f4caed15de06be278899a80f7142403d899c83572db40b38b6e834b2e2c5c680f78b92172c4ce80f7134906665bd89e716f9065e5d38ba90237046c2f48998831b2e640c08b9a817b2d6c5ac89e11661020605e8b448017002c5aa8b450316002c0d481eb16aa02045838b171652002c0f5807f16aa02045ab8b3d167e2cc45928b1503e22c120c5cb1b13be2c72040cb4515fa274457f400b83e602040f58b1903522c2c0f48afb03a22bac0cb818d033206940d5818b0016393c7268a7a8017002c544418b83162a5a0d5c1ab154106960d28aae8333066455f418d831a2b3a0cbc1af15b902060f581a900fe07440ed8b2d165e2c7458b8b0716122bfc57b8ae515ae07d40cd8197156e2ae45598aa701022a920facac70ace2b0a0f9c1eb035201fc5a08b43166207bc5948b17161207c657a8aed13962bba0f7cb311636276458e41ed83da2a8c0b18aa483db065c55341eb961a05b458741a980fe07a457c407f83d607b40d4819b032e2b245658ac3156e2ae45598aa700fe2a920f6c1db15b107ae0e88ae683d307a40ed81af15b507a60e88ae883b72b440018ad283a32b7c0b28ae0835f06340d48acc831b06640c68abc833306940cc8aac834b06ac0d28a9e835706ac0d78e4d1c9629e20d7c00b150d06ae0c58a94835306340cd8aba831b06640c68aaa833306940cc8a9c834b06940d48e4b1c9229da0d4c00b150906960c58a92833706340cb8aa8831b06640c68a9a833306640cd8e491c8e29d20cdc00b150506660c58a90832f063454c8197033239147218a708333002c53f419783162a320c6c18d032e391c7228a72832f002c540418d951e062e4ca8a8a8017264453e4009801228b40054189801228ac0054187801228a400541858012289c0054183801228740054007801228040054005800a270c0034181800a2704003416d800a26fc0034003800a26f40034001800226ec0014167800226e40014165800226dc0014163800226d4001415f932e264c4d7415d932a26444d6415b9326265c4d54157932226544d4415391fa002a0a7c8fb0015052e3d4800682931e9c00341478f4a001a0a0c7a3000d04fe3d08006827b1e7c00341318f3a001a094c79b000d047e3cc8006823b1e5c00341138ed6000a085c765000504263b18002820f1d7c00141058eb6002a081c5df000d04062ee800681ff176c00340fd8bb2001a076c5d7000d03ae2ea800681d3174c00340e18ba2001a06dc5cf000d035e2e6800681ab16a400140d38b4e000a068c5a30005033e2ce8002819b147400340cb8a36001a064c519000d031e28b8006818b145400340c38a26001a060c511000d02fe2878006816f143400340b18a16001a056c4d3000502ae26780068153132c00340a78992001a04fc4c7000d025626180068107130400340818912000a03fc487000501f60038485000901d60038483000901ce0038481000901be003847f000901ae003847d000901a6003847b0009019e00184790001019600184770001018e00184750001018600184730001017e001847100010176001846f00010166230800880af1154004405587f20022029c325001101460f88008809f041c002404d81fe001201fc0fd000900f606b800080570354000402981a60002013c0d1000100960658000804701340024021804a000200fc023000100760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x134c04481db166e2c7c111807b03d208540f6848d04262ac44e38ab283172cc459a818b03b5022658d8089163913ce0ef81c2826704cc4cc44f1934e255c3438452812f026c04b815689c31c7c277854e861b0c34178436f89420dba26ecbdd0ca62f7a26cc33902ad123e0b187af0972123a0fdc64b03f5135e13d80db0c9e057a246c48d158908961128b4c86570cac70a44d58656384a269c225169d07a60f48af080f701ec58044cf933613b4266c99b0d921a8212ecd0304ba3412265cc310d9a30ca264c3c9071e0cb41dc44c79aa621946aa44c58e9212bc32344c38cc205a40af84c1800a057225fcc7303c631c2255cc3f188230c46198c2513fe3072254cd030ffa3412249c871136511e635b899c87cb0bb44eb82f4871f23c41f289a4845713b44428227851611e40af4221927a24e44d941ef84c60bca0f5c3eb02220ef20f1c1e30eaa26720d5c1c9037506a60bf817d02ad069628385748333171c31e418d871e2692040c163091d01fe4ce85bf0d8e1aea005c199092606340d281d1171206ac1138221001601fc0d481eb16d22d645b58b1b03de020458e8b5b0a6a2bba040caf51612020458e8b5b0aae2bfa040cb17160a2c545958b3d01022d42110c221164a08ac05e8b38844f08ac05e8227167a2d4c0058b6a8927065c5d94199978e2f142498bb503322eda249c1d1170a08ec1218233832e2ec20e8c233092608945a981d1044e2cfa249cb67044a2d345a28b6516b6278c5ac422583a22cec59c81ef03b7066c59041d183360884593419b844a124c25481d103b612340cd44a983d22bca249c07b1605123656084bd1585001e63f80071901122e65f8005198112266c188971b0910664d18de50796379a195c9a30656384420c8e0e86570cac4d344879c62062471942299c72002471d422784422cac114807b03522c1a110c227090e07a4110448780f62c120faccb303ea269410f8cb0831f063c4ce4485933a171c3a186be80f72bf403d8afe890733f46888d131a06341467b8a1119dd12060af847f82da057223ec21703fd11ee2de864288f31dd43ef44778fb21f7c24f811d02bd11d6440887d136511ce36486c7051511b6000846c88e3201c4d9446f8fce1fc4258846902be20044d944698ffe11a2236c20303fd11ae351899a874737241d18dca88d320140af44678a461254247446581ee01ec358818e88c31484291815a81d7266c49f869e81af266c07080d70d3d02ae4cd80ab02be03ac07f869e88bf190406d80ab02bd032e06080cb0aed117641a89a088b71a6c4cd40db8c7a036c320445984c2097c0ae44578ea2170431e44559aa6355416c88791341114e4d3892b14d624ca0fec27103f911461f083ba883310644d144098812269a227c6151331112606b80eb0c7d110e2bc80b7073f16140af4309860e0c242a8439d82e204ac0ef81b8811f0e741cf815c8117022c047815688830d241a38156879f0f0c1e789b0887b203c40a815e816f15e405b8574886b20dc4d04433882e0cd4207443190ea21ec0af442d83ca04340de425184a20eca0d1cc31034630ca214c4e50a95109e3348667136510964d2899d07ea171c4ab828d1179108e70b844b1c310cae7078e11065625044d044218516057c3b787dc86f3171c4d242bd8c8a28d43214035919623444d9403189d60eb44d0402f97c62fe2010c5870b120de200fc031003e00bc01a802113320ae415e82c508420eb44d0442189de266a20ec4fb0d79106e4d285c507e5104e4cd84ef13410ffe1f083b087fb20fc4d043fb91e60d921fcc78f11de0aba1bbc32f06ed0fde1a083e307610fd64ce87510a021a2c18b43a5874a26c21f9c9a512ae0a341bac8c114ce23121b3c55f0ace15321b2c3b1143e0ed21a8c3e106c906162af85670aa500ce6fc81851bf5008600f80210062266415c8033006a058c1fa8999000612ec44b836711be0a7c1da89a511ee096415787830f160d44274899a86a3057c1a884e313350d460ad85e306a10d9e1ba889709760fdc0af836707e50fd601889990572007c0178035058a2864187436786ce23dc1fa43f789d2266a1faca1906320c3c1b682ae87e7225c25d89a511de057c3c18319055d0fc64fd81ba87df0cd420642d99aa60b646aa43ed9b92372c46b88d902bd0f760af8775107d0ede19789a285930b244ce43af925e298449a43ad85e2285417642c9934a171c16443ab9a4e34ea0c1cd8f030636421bfce1b06fd0e5e13982ec87170d0420243858d8226721c1c335080d0e063c1815e830f061c712437f830e388a150c2a113410df62f185c305350de64a8894b13650dde20b840c856b044c15a437593320ae44cd85b5056d0da61b4857a86e705040a487d486df1c94292854c86db047408f87d486d328d42be420b8416268a1b3c9a306cb0cb41d8436392d625443a6898286c3266430a80eb0c250d764d288bf14de230a18bc31713390d6e29084da861f222417742a392be0c3a150c2a1140a0a8a1abc15f05161eb43b787da86a3266432585af0c350d36326865113650cce6e483a11b950cae707841f1c210ca647b83b0864f1fc451c87ee864b1f5c53487d4830f387c0c38e208647171c45e43218d1e1a340ad431792ae0c3e2e386b685af209c16b42eb8b8a2692174c575148e15da173c68b0d12)) (q (ReplayFast.packedGroup 6 0x4d44f2813a8c6304ac09681fc8c5f0cec314462d892e0202315c5f30be2056a314c5f50765189e18e808705ed188e47486510c810dd61ba89a488bf1f9c3f5811f08bd18862f685eb02b5187e24c80808c3b0e3c1f5861b82be0a2c3c187f08c3326842768541019a146230bc3c70c21185627d86c9070a294c29e45fd812617f2309c17101b118461d989f50775136619b84d88c1f26944ab899c840308040ff460d843607fa1bbc377134d05e60bd817902ad182610281fe82ab05440aa815c8c0f027418e82f68bff105c20745fd83ba072408681c2883f107c4d145f784a20f1c4d143118a5e062a089c311110a2682085c1130216147a2f7cd5f1ac20b642f4cd471a5234ca228c3c7065a11422f0c9a5088a03cc1c645919b5636f2120cd9f1af609022b5cd571ad1159e6978d488acb34bc6a145639a12347a2b0c00719e5130e66f8cf28917337c67c4245848a122a25fcc371899123661b8c52890f08f4610448198163082238cc0b184d08d611a8bf8809301245e9444d97762f4a20dc049179908be5dd8bcc842707d42b58d0a83eb001c25f8cf4800f07d4109822f000e328a0fac1f519c1084e20d82130ace319220dc4190aca313a20cc2610ac630e2130c23d0ac2308a11ec23d091a303211ec235090e2fea11ac197047a2f920cbc049046a2f3a024c22d032e2ef2016c163009200b212fc2611006202412f848086b719640b084c282cb209c27181650d02140c1ad432b80c6017c20d40fb889a03ea0cdc19b0b2107a60cd8b4903d211c45b0422d833608b420c8b4a806700cc195456f8ade0caa2bfc0330afd177e2b7857e8bbb371c6eb45db9b8a375a2eccdc71ba9175e6e28dd48bab36946db45d39b4a36d22e8cd730491173e6a88d648b9b353c6b245cb9aa2358a2e4cd4f1ac516c66938d3c8b5b33fc68a45ab9a0234522d4cd011a2d169e11f8cea83e731640f945a598b607ca2d1cc2f188516866168c428b3f30bc622459d9802305a005c00b17e1164e0058bee8b232d24116419b8b22066c5914591963e2cda114ce290451090e7138228847738a471642339c4e38b2044c08917ad07b60448bd4801702240058bda83a307b45df40898b2208cc121823b011207445c3459183da2f0a2c0c1ed178108a67158228830f38740c3432b9c1a0caa2bfce0b0655135670484d48ae3381c26a40339bc600ca2b7cde1006511be6ef846e89133774237424b9bb6092a124cd810491091e6bf8246830735f40c184891b11060e0c18d948ad733c425fc1f519b908fe656823e847332a411c4237994a08da245cca1045d07d600384bf0916327c0fa8cb48917122c66144bf999a33420f9cc6d03e5088e6358222842b319c10a424598c6084a003c567048a001c63084bf18e9001e0038c828acf312c2b2cc350ac7307c2b0cc09091b2fdc243cbe1047b2f2c11ac197177108b65af81e8832f11c40cb823d046a2dfc5ae822c832f065c5d54471968e106658f8b3280f72acc03d424d956201ea114c24d0452121c71b4229845238fa126c24d0832121c71a4419845238f2019c0331bee10646f6403380663802237c46f1bea10646f5446f806637fa125c24b1be610646f4424b806637f2124c24909123632124c1831b31091e12384891b15091e0c18d96848309042448d868483060c6c9423f847e09040fa8cbc8483122c665423f999a336211cc239047e07d465d423f8916332211ccccd19ad08de11b823903ea32e211cc48b198d08de6668cd4845f08bc11b81f5196d08de2458cc4845f333466941f383e608bc25f8c7c845f001c64542238496088c25f8c7a8447001c64442158492085425f8c78842b001c6434213848e084c25f8c768427001c64241ed83da09040448b83047107b60cb8bae83d307a411f8237045e2e020f4c197175901ee111807b03d208540f6821309190cee19d89a288d337bc1c78df081df1b1436486cb0d8e11bc3c1815f09621fac2348470806300c416240d982ce048c07780d88927354c6aa8455092506ae08c81aa88f7192c23d447d800211f21f7c9a7082e0fba206c9a704ce105c206446782c6119a02dc16500ee016a214c5290851157e44b839686c705941ad42a9865a0aa2004c00906c507e60fc89988ab72d6c2c58b588ab3153451e85528aaf266c3528a3f0d45151e3ab800911ea22544c142b38566268a1bec89d06f9102e20589a6880b10144d34545881a269a1c6c38d1349150e35f899c8a831a844cd453f8d3e266a29ec6bd133914ee35c899c8a73186c4cc429d853a268229bc0010ed914d646389a48a5b23044d24521800a1eaa28fc8bd1349118e46289a483130624231451d907a268228dc839134103e607b80f883ff00040ff451990762682268c00309a1145e0b380d88a2b06042f0451382c600b21b8c37113450dae1b589a2872b0e544d24393872626921c8c391134904ee09d8998826b04d44cc4137826e266209cc139133114460b385ac8327064c4ce4195832a26720c8c1911339143e30b89988a1b18644cc450b8c262662284c18912f913e649789a689ef24cc4d344db8012260a269c92b134d129e34e899a880f24d44d342319262269a112c92d134d076e20389a68317059426d40418082129c4cc4089846202245b18b590b162d6a044c4d3044a2d140c58225168a) (ReplayFast.packedGroup 6 0x225c1d6400b83e2164c3d08bc90df61c4c00547a183da002a37dc645176909366cd833b1b3907c64d18b7b16fa09340f8899a849b03944cc407b80f6129412646e78dce1bec4d0479f9af222246bb471383a20222353c6a71341079604281e50e251e7608c83e107791e6e26e8bb68eff024c3724377934e10e41bb442d810a10b23b7c76f0efe14da3b6c76d08c51e6618182f68f2f00dc28947958b66142a3c9c585093a1aa43c8ca3b0a991ae64ce84fb0d711e362c3858913651e1e51e83fc8f0b051c09e851a8ef7057c25884428af7160c27d857a8dbf0c6444b828b0dbe186a3bcc3e307790d8e28083628ee31cc425082c48e5b1e3c46443cb8796268a38bc5870e5a154a10cc20504311c463ec813d0fad1ba625284a10a261b5608b89988d6f1cdc39881bd021a2662076c4a701da1502356c99b0e621ada10cc21903fd163e01c851285d3266c4ce80d70d5906ae28382e880b301640d5809305de0c0c4d0893f13350e363c5815a839f192c2de863e81c3038431f41ab81260e342c786eb0d0606ac4cc876507ca0bbc3748897063a0c4c18d830706060c2c4d084bb02261c5c115871101ee16f407089a5088a073c0dd811b08be0e3c1c986d513450aae04782aa8edb04c428f472b88561876208840e8b1f024c02c82ef060626842c7893f1335163e30e80588b1b163c2c689b28e2f1d6438b438d8eca0164049872b13f6266c1f282ef112e0c7418383031342044c49f876b13321ba43b68125023604b439a84bb0aee117c115838f11de1c444d280f707191db605d81bc871b11141c6476b839204640de476982321d9e1e483b28e570164395809305de0c0c4d0893f13351ba604983e50dd20bba3b2c31907c91d8e32585bb040d08ae145822a8db3348c69c8d4b0db11d863b0899c8e57016430ec99b133a024c1f282ef112e0c6418189a10226187408c83b30792268a30ec9990d921ba4395899d0d7a1a6c4d287610c391cae25d87630516057c39583268ec716ec388476192ae18da374c307112e1ba2399c7fb0e651d7e21d840e83f3266432585b503f228cc29c45778eb215dc20e475d877e26c2375c1dd0dd515de05f80c90aed1b5e325815e8c9b193432045dd9b86177436b875b9ba2374c1998db91b7d1d6606180b10aed1d566df8dcc8d93266c36484ed08391d4e699853f9a8e356a20ec99b0a7e29342a041e9933a0a2c239841c8337140423c40bd833602f40f4474f99c633da108c5b50e620842322cbdd02b22f7a170cd5305c2355201dc99902ba055401d8632820316f423181010c891d366d68dbe8e8f08cc12140958332171c04a473f97ba19845ef4431980e303a1cdc0f71176087c1cd40cd9aa610c46aa40c5819a031428c47398a7a038423c40c787fa031c21a438d84360e32217c7730a6d0e6e4d2842f0736063239ac17102e6055a0ecc1d903791cce24f88df0d811c862d9815a8e27072408681bc8e1f266c36381ce8e1b2f7432c8bde8df7326c1058c9c8dcf326c3bb8c9c8dab0e6c36a41cd839a071c4d845af8b5e144202cc09300b20c6417640598dce016404983e505de225c3744095812a191236fc89709620a4236cc5cf0bde17446b785d3048e1b62306c6c50df50166049805906320bb202cc09300b20c1c17740599336269c02c8405087e267421c89a512c2076c049841f0c6e183404981ab133218dc4ce83030226268438785c70a861b24115460d85e6225c30a88ef0c3508ae0af82270eea28cc3ee4059934e024c0ba899b133a016438983e505de0c0c089822b083e151421c870d134a23bc399422b9342266c39088f711de0ca41dd89a5023204b44cc81a911be183411586de8e67267439784730c711c3e4ce847305161c3c29e472f912e12ec3f5472b8eea04a41fe4721912e0c7425d87eb051613b438bc0cb0a311c4e4d38175133a16ec25d8711133204641d983c913451c4632586470c7e046c194470f934213b4060851880b3269c04981250d220ec41d983e505de0fa41ed8059062626c421585450822268a31bc99d0d8e18da386c43912c226920e7c99b039e072423585b513311c2e288815a8e1303f423546fd82be0a143c0885a8df71b2c4d946f39a96357a378cd5f1add1bbe0f286eb824a06e2374c11308ed1b9e049830705dd1b9618182ee8dc7142c053850c8dbf1ddc21a46db949a113a36cc5d71b461b5c6d88dc11ba11b5e2ef8489030e15c4119837f04851b561cc89b0885b072421646d38d92057a368c5e30bce056a367cc0f184911de3fd806900d60c9c25987eb11ee0ca41dd81191332237c23b46c18fb2298c3ed46bf89ce062a35ec3e30d351aee25d83f88d731b2429e46b78b6a129a35ac8930a0e12ec2ba46b389c6062a358c1b913de06fa357c99d0b761ab636385428d57040c074854287bb2684143828509da0f72354c49d0b0a1542353c28502be1dd428e46a582321a8e1e483b283d70f240f546a19106128434e469f8b0a0b4234ec4ef0e62152a34dc12507611a460e381d703791a2609283eb07611a0e0e381d5037d18d63928634883f252420f89a08cd3129c062846a8ccf160c274854e8c2b18544ce4665880a10fc4ce4653811a02440ab463b871e0ed20cac19313d2065231cc99d0a8614f42dd84fb051518de2df85428c6b179438a46339332))) (q (q (ReplayFast.packedGroup 6 0x11dc115484b8a72211e519850c81cb03944cd46a780de01d435348459336139c34084a690831c6439389b289d712cc3278640850f26842758286907f1864253483d87a204641d9464b8cfe1a040ad443d9a0610f468245158b6a1b1c32585148b33171428845958b2a16641f646e798be186462e40898dce022441d8bd0811302245f5483b97ba2f7c4fc8bc89073346c13b8d1881e337240788dca8c5b14ac3164837933619ec49f84ef01ca1c7c253483584da1b92419c2f706160bf44d848318a5e14c40ad482f89ca062a19fc99b127e1cc433f881c835306a419f85168f2b098c18c879490232edc226899917ce2fa43228bc9045d1fde04981c907e30fc40de451f92c210e428f47d1933a255c33986370da6150a3c3c4bb0f0d1f3e0f181dd0a791f266ad8d5d098e34fc2b24797860a26c23cac2ff05e91e1e3a881988b47024c389434386860d1436a41ab912606aa2cfc5a30b3e30c46198c29183a27fc60d40c38a9a030c2a5473d968a1ec405e45d584e21ef22e9c7971332058c289815b00821e52125c24b0ba9092612485d4846f09242e94215842a08da0f6c1ed17d51b9e0448bec8bab1f3c2ea423f8f9e36ca0c1c1831aae35b211cc2390dce08fc6764737847233a2397c23919cd060e0c187d0848f35c412346d58142204232dc2d91342033432f865b0925186639b899a891f018c3fb426b82ae136424741018202269210cc6191335009e1358218804b009c012444380d6110a35bc8f711de1f241dd451b8f5a146a33ec71f0d6d199638f87370e621b540de458786321cba2bcc5250e7a161c2bc447d8cf6269c33e866d0cc90c4633c84e7062111661c783ba84030d0c10043a5896a0e920c0c80308b220240c044678932119a078c3a901e1099619b8265040a11f228cc51913411e160b980a104ea016a0cdc19b133904f609e89a1028e1e1c3c2446d866209c410d846c89eb19e427a84df062111360f8844c905b078c3a281bc8a7714ec4ce482b83be2672203c955080d0ade4cc84a1056e0f2c4d184d9076520a633d8224904b028c1774823888207fa40ec5b3094d205e1e383b2902b35bc1234813897618f2025c04b0a2520460518156901f1db40af46438c9e190a323c0a90106191a3afc1750ebd0cfe19e833f02ad1fce4cd87f3094d203612585d29017065c11a802f0c8a2f22403cd5b100b1f446b58182832b06544ce48018a9e28bc2a846d78c9e1b5a3ffcd4b0de31bc412347fd86660fb44d2456b9a06284468242418ad609023dfc7bf19b5102e4d381db1436102a3f5c4bb0fd5107e20f899a8ff319c428286b28fef095435f47f394b6116a3f7c99d1836132c3f3cc25187506fe4cc84a1037d1f960d1819d13611f8e2de88ef0c7e296432142a3854626723aec3c50eb912ae62084ab183630923f0c99b127e13b422d47db84ce10fc21945e7838227540dc448f842e099430444678bce123a1d2c5e708cd0e8e6e48dcb07460e9236ecc310dba30ca2dbc999039204d2072c0e50b6e2662078c3a1074e26940ae88d701e11f663e78db089d713ac0af4393934a0f8c1c947d58e8a11e2296c9a50a6a2944296479f8e3e13bc2a5460f80060b740ae420f927e129a078c00302bd0366477820e804b009406c80f10c1d1dae4cc80e5026d1c8e38e87230269039607289a28ceb12a468641778cea05dc4ce474181261daa326c7410c991e664d3817504d11b6644188891342098c17a416984c6024c18c879882c32f745ef816102d205721cfc583073d15f62bc8a410af9187e07b85c7031917b625d85788403099410d82008707269c20b83828bbb093c37245d18a6217b425b861e8b0323bc14b838d055d06060c0815e8a6f21fc44389b28417082c3d0853688d3268c23485dc849b11a43cf824d1a26349468686d88adf11a42b7424b8f3e1742120c24d0f3e0902122c4690495060e3cf818283e307c42c0407b8dce0912003c1f10dce01ec0038cf8846f1b9c11b441983e201ec20c8c5284731b9c11c45a78dce169a0f6c1f103d907460f881d0809301ec0f88048811307c404441f583e21b9c03d81f48ac301ec0f886e70ac1121e0f8807b090d09860f8807b04c1084e03d81f10dce084c68f441b80f607c420d47d380f607c420c8c4c846b07c403d8234832f07c403d8196845b07c403d822c817b07c403d80bc847b07c403d823d184d1676005859c8bbf11a42ef403388d200ca2bfc4690afd11be234846e891311a424445d5849a17522e9c24d0ba5091e3cf824684931e7c6ba82488fa309346d047cf849a368a3bbc5290a56056a105c77704162682079c0f30a2d1f2e0ab81fd04360b0a3e4c32d13491f1e4d0815b0f761dcc21a47c3825604b40ab47c189563014607444380de12bc22146dd8dc21b740af47bd86320bb2160c8f10761087e10f82c08a371e2c21745198a36298c28c47bb903e20840ad42959342098c14a82a084bf340c12f8d0483df0c0c0f747b9933a255c2e385428b172d6c2c58b588f632c6c2938b1c8ea7268469582d90ea51eae3a486468f5304940ee81c0837f1cc4285408583be02140df47a780f607c40cb84dd005d1e961e881190f470ecc51183b48a7714ec52d847883371d14342819a8f431eb43d7815a8ceb19d44cd414f829e054c2314713860e0b8e17182f08b27) (ReplayFast.packedGroup 6 0x93667b824c92df314410a496d805e3044612448796622d142c5848692cf085c0ff45618e3e1582080c101101d089e1458226920b1d0c3b147c99a6a351c3e489051ab52596273813e8ce3056c281c503062107d648081f50ac6097466d44ed8986158a08ec129023a0ff220ec99b09da031420e466f8cde19c40ad48a186262282414c9a7127e20a23a5cc31034230ca028c1b900a206ea26dc74b09b520ae0bb8673105606e24b1c0a90a911ab64cd87310d5a257610c815e92a313bc49f813e929f1e0c3f4492f926a2864497494d83be02740dc4627893616142ac430784e60c1c31349498b82144226bc1fb02be12bc26b4947813a084a377c09d0ddd09a61398268905f1a14417494583c6179a4a1c9990c9e126c227477b97921dea04fc09f0a9d2506339899a926b222417749338072163c0a18136905f14144174931912e0c742bd477b88361dea497c88905e120e601984d5107124b6170815d05bb354c16e8d548ef700bc3cd87a68af715ec3bd460f80de1dea272cd531aaa0b8430780cc86c713941b147ed8c320702098c1310fd9196632c866102bd24ae6188c3a924f0e7c2a746c1810602a432042278d821274113492584c60822070c0ff01c1246e0fe82ec8f7b09dc3de4919827e03140af48f191061f1a400c8010aa21294099479791e2057a33fc67f0d021f1a022c3e90f2d007e00f8044922f07140ea81c0921f24042b147f1919e23544d944578976115a3f6c7ed146e1fc2486c67106c5242e0e2890783ae06f20ecc1c503b1241616c8d289073061c1bf874690171cc434e87df8c16129a23bcdb91b7e11da2b8c57106fd1046208841513611ec613987648ac313bc35088f7026511a63ef87b116622d142c585608847108c23447a78fbe1ec4405424d9072108c12646e78fbe1ec43d345639072158a003c7df0f621b9c00344198f621f7c20c45b1907216c21d5c839075501263d8804892031ec43ef8560890f1ec43ef848684c31ec43ef826088371ec420d47d38f621f7c3e942358f621f7c11a41978f62065a05ec7b1017900be3ef802e847b1f7c3d8823c8b3b1f7c2ce400b8fbe002c6008c18830f108c0c3437f88460dfa47fc8391a4523f63ef8bfe91f71f7c5fe48f9907234923cbc79713620c4c17a406d80da064247bc883094a152a478c7830c3628dc3f6442b934e1044215854491d31e3c29a4045808a144a473c9a70a8a27f40ed48e58a9614cc17648e38a4a0e7c2aa48e1827e22ba46fc2ef13ba0bd2469c13f05a1231e18f809d05d91b4e36386d2805b00e401640478072011a109c31d072d07d63ef88390f6207d42b1856b042517f639a85fc88bf12ec05b845e891b123410a456b8ad633ba211c423118e269470b89611c31108e211899c918f385c2238e18895730ac25548c58c561d2438a47098a9e28c42a946cd82061c220d0c6cd03422672168c69509c2152c04f82d08e43125439048af894e0b442a0445d93421dd422e47df97e605dc5fa47c187a2184225fc99d183a30a43e04409934e105c13681da8707024c18382ee859b269c139843f023d05064d3826d0705047e4d384090809034e0a080d3118e11744cd40df8f060b32069c26301a6231417640d3828222bc05180a1118a12fc08f8177134a23bc3c184bb0eda03dc06989a30f421fb426c826504d61b643e187dd0fbe145c51980de918b12ec46244bf897e266a457c2ff04c612ec46282f4897f050434088af134d128e3ec8dc0811712fc03d40438946010c4cc405b82ae022c129805a919703dc3b6452d89b21f0c1d942cd89721fb2165c2cb13a60b3208fc11f029214b20cfcc31033e30ca3f3c1a1180a30cc60787e69193077c04e86b0918f04a40a5852c918b269444b831911de1e0c29681490fd1037e06f899891870cd430b48c191120bd245fc09d0dd522ee3d88b450b16065a116c7b1045922ce6088c25109d050608e81410a5922be4cd88b3115e22ec296814b08b922f63978cfa88bb268444184ef08b922ee4d187db02ed22de04382f28dff312437f42c382ae01dc16148b38f062692204ca21081122be4d2899d0b8e23bc3b6422d8b1608b2456c9a105e20bb4442827707f922ae19a86a491530f1c19a83ba914f0464190c3d107690b9e1738321013626723d9c7b30f6e152a451c123024e09fa450c2fd05e11e5e17d8796901303943f948039a22120c6818d051012338c40186dd113f085461d8c508303340c0c08d0491331d4c402488d81ca04ca445c6590c7d221e4d084ef10f90856373821480f71b9c03d42238dce088a2d2c6e70b4907ce37381f283eb1b9c0fa45618dce1582109c6e7042521f64d0893f086921e60d7818b0d02266a43bc0a505dd11a611f84691b5236b219fc99b09de0cfa04dc1dd0371011e04d80470a2521be4d289570b8a1db2435c3cb07921c44250899890d3220c250854a90cf269c49f881909f121961f5836490bf149438f871490b3131c69f4431987e12ac265843085d710fc21c82eb1339023e17080cd0006023a42bc9a70d0e25ac4a9823090ab0a2c113849f0d81190e259864290a70f4408c83b28f531ea44ea86ea8cd72f743358bde90a312ec3a480da9013340c4048d04909f30f460284808d6b1d4435a484d8ea2171c36144779b9e36a42c840f19b92372c46c80f08457)) (q (ReplayFast.packedGroup 6 0x20ac6a585cf0bde08dc66d8db9134a205412684231b92372c40288d7074e045c0b689c301bf33bc25484ec805f00bc08d89990ba20ecc19a89a2815702fc231402f910e269c1c78dd90236206469f8d67133a26fc4d2895704ee29ac7018c490b8e2edc0e88bc917a2306c044800b1332266c60284cb182616846148c3f131e08e4017874707a2214c2d18b45132e094459887510c2a162c47d876d051e13bc45d88ad095e112c31f88b3015625bc682873719ca16ac24180070b62261c4158d4b0b9e17bc40a82490846268c40289bd0672045c36a85630f7a33bc480402f9336221c4d3838f133a26fc4d2895704ee171c4cc802f0eca1ef444187510a4e0c5c3dc80bf0f26118c4d1833b0d4900be44389a710420e3c6ec811b103234fc4ce89bf134a255c13b8e0301be12a46778cdb110e269c1c78dd90236206469f899d137e26944ab82771c06171c48e876d0ea200ba06fc453051a1d443d784a919de336c4cd89a5133a1ee4017847301bd00be4ce899b0996306c5db81d1011230146098c29187e002c2d08c49131e08e42d6872f19f634442d88d67134a171c5e48bd113321f4439f84b3131618fc60786610fde25bc6718cf7130e20ac6a585cf0bde20541248423134620141e481170ac6130c47d802f045e02f41168b451662074c45b49c580d203324e1c02f11f5270660787ee937f268c4cc8a230ed1250634384f88d57269c339886688c7118c3b686ab02bd221e4048887133226744d289a7023225044d183c912ae266c49f84f904a126f619b83b291f7306c47d899c910f266451189a30ed108a64418886830f061c1144253887e094c20744d58fb2351c6e08d5b09a926264c4899a901326644d188aa8173266c05c8808911b26743a1866d111926ee29386190e11267e3d086de8eb314042ba46bb91261aea316c48d133e085225cc4b90c59032e06587590a311cf624e873c8c370a2c30d84b10521091e6ad82469373045c12349818e9226023fbc1190fed26de39b8cfa931313bc38f80ec911b26742dd86c713111c2e315870a870b29141c24511911a14424dac66d0da6155a4d7c4ef0e3e1fca4d5c4710831202605d84ef0e3e202409941998c56056c25c8743033123a62e3876c848726944aa88e8846708cc12149918ed6129a495c6d50abd0f4e1e9892a8d831b040af4989870a291435749778fde25ba32ac6550cae26ca4b0c883092e1e7a4adc8770f2524ce05e822e921b33ec47ecd110f9110161398439080906ae25d8751035523ee4cd8c05099625da47cccdb0915234e4028563022d213e6a68d5e8917122c254898680db0684036899c8a3b28fc28e43d3983a26744c883d3109d0a1e0398069050d20be294882e919f26245ee48ad97ba19645ef486b86320e5a349c9a10d26234a2d2c999021e24ca0d4c013002206a211cc5a5047107ce0f982388b4f16942d3423b83e6169a0c3c187047508ce0c382328b6323e42d8482b91f234e23e4c8f91a6d07b60f688fc8113022447e422398ae088a225cbe911f5111e22389a512c2112c4ce46ad827e1ab23bcc3ad11590a0e1e5828285a31a4c168405b8e6a016a20ec41d13410b9e0bb82e68ea70cec1d946a78cf620aa342c07d0d4d17461e489a2891f0f1c435405d80ba123a105c06500ce082a282c32d02220f243bc433189c62432013c331004d00a63d785d0804b00a401241178f921d4a016c117005901ee4d5807a8547267434285050e860a8a3eac5c50fa91fc63f88dca8fab267428387d48fa71f4c03d4047821e011a3eec8cf1b95136e4ad84da8de330ec246460d9a9a1bc220cc7dd1165085620c82148a6b18342ab4035806a14d2021c043058926b60178470935730143e94981896a18f24aec815130120e62448245107123fe4ce895f0a0e1d442e3853a8a7f14fc12341398272271409b4811902223ea407cd0f11fd1fd613987468fcf338c16f47dd933e30ea33fc99b027e19fc076895c8e7b0e7c23085508e1b1cf411681e5166113564028dd1082b36b42448dbf006637340c384d487a700bc00287e702c10dae1b589a286e304d43b5870c86d70dc44f2836a805b026401641d3817216da0c4c3d3082a0c2c0e981888623140418842cb8eea1fd43ee428f934a18dc4074103883e105c47040fd8c2a18dc0af40eb851e0b2a06bc99b127e035c23180fd020603aa4d4ca4100fd047e4d38273023d020e05480830c7d267e2658c1c88ff37246e583ed07520e9c23f451f843e147a098c9a50f0604c429a499796622edc4cc8b450b161e9a4cac9a702ea047a4c8cc1d1876213c4c886dc916f0c7445b4993847e3702077c60d111e03ba386c6190fe5097e386825e93231cfc017409f813e152a33ac67511fd0b7e67b898685b7354c6aa82db05be26c2126ccef095209320a4c14d179104c60a48130931f3154111498d863a02740fe82ec93172f9c47d42c383fa0b0a4c4c35b17bd261e68688fe8d03269c49f868104492616117802e844f220c1134097863a025c1764195805e3042038c0710329260e5a2858b047926061248805084525fe3a4881292fb00bc2404747863a027417644d58e8e09141bfc4d506fd25ee26181810ac5095e12b8cda92f3098c17a49778902022a4bacd4712e7343447f8d3292e30254080416d97ba2f7c0b0816d0cb1) (q (ReplayFast.packedGroup 6 0x80c4b3428988720a221c5c4390715132608c84c89083049443245ff84da17fa417c093014a1a82414c09d0419206e350873109de291c3e84811871e087c12c447582a611d20aec4cb0dba2674001819f02b91e5e257864f04f518de40e89450a7507a630a863703d21e5a401c175133630144e04385933a17043a186d3070916064cd893f09de1502298c3cb071e0ee21bcc99d088e10e41bc853a8a5f225c298852f09761602256c3db07d226c2148c7fb05210aae4d2832d055502062568080885f1e84217480192aa006452e84d28f6b0cec35289a28f4f16543ee477b8a4a1a82161c44505851d560938998868b0d141d84151897623bc14b400991d6225400440e39332038c0a881388dcf269c3dd88288bc3269410e85e08d2f08b43bd41fd8dce1e9c4cc409783fa025a349c4a10e4a155231ac3351345096644b8259055d18b630c871f037507b60f68bdd011207445db8bb513ee2f7a213c427133114e63da87750f6e14e22f9c6970d251476316899a80bf017c401423d8a3a268210ac215046b08d411e45b980be1d522a1c235108101be035806e81ff03fc4cc44f78a4a18d206ec00f01b912e62f984b8880b10144d342298452268226dc8ed09b50a1e03a8286844b269c27b8a6d04490ebe1d789a6870b26741c2854281cf23740734487903e121a281c81b105d101e40d8502803b16e44084019880e269a00ac019002a058200dc01d003605822a7c54f0c322002437c7350dd520fe2d9883e899323bc26489a490c30ec44f883ba90b70cdc30b4483878e14b21ffc9a7090608944d2833b07fd1dee3bd885a872b120c4d34391934a0e544f6839090471fec26844cd899a266a304c0a101461b5426c8608837f26642d981be8f3b0cb43ce44cd89d213320abc82302ad154e4d389571281051e4d38273132904a609481470fd115361e583b2853b15642a9854d035e222414e485d82360eca42dcbc913322ed426e8984908f0e3c4544841847a25ba41fc71d041d20166ae8804841f083c4cd416d82da01ea40ec99d0e8a14ea401c5c30e151fce30c81c90a9510c660784bf185610c220cc52705d908f611681f117a2262c608823d0832266a0fcc111079226f2060c9990bca07e2058c0b1018214623f8c11107b60f0e1e183b48fdf0f6c1da406f80de1274471462d84c218b23e9cc1d0fa51f763f88dc889fb224c27e885a827304e44cc47d586760cd427c4429910610a206fccdb01bd14364cc834d0bca143442088468a1b26642f2834d0a1905860b084dd13310646329830304c60bba027c04d009e064204dc6d50e6a026a27dc95709f61b0a3cec3c90f391f4644184a10a911d9609283b48c6b1d2431a4755851a16623a3c27112cd1c9e1d585c881cf1c9c07345578ca60bba29cc6d7089d049e29c89a310ca049c09181fc8a1f193c28745398eca1494350899a87bb24fc1ee450d908214e2213c861084d03fe4cd85b50a1a03fc2ab470d8b6a26d21c9c9a70cf624fc24140f5934a03d41c943bd824a0ef2073c88101cd109e42e8285093e109a0d4c80512ea356a073c9691276142206ec0dd01ce06a2343c9a51b760ccc3aa46718cee2072319c3cb077514761ee82850a390d661ac83948c5309543384563824e158a2e7cdd90911109e213844e8643044419045b9889a13744c541a58e8a06922d7c5b90b5d15ee3ee8dc88ac7048c0ab42f786320bda295c2770ec9146e6028c0f1356266a243c89b0a35120e1188a6f04490bf64d7899a85e730ec11142d1933a257c3ea41d38e5e24320a6c49d0b0a15320a4c52b12c1045e116848281731d142bd404385fa0c4c179402f933200bc1e489a2805f268c0218335005e27d41d940439346269c08b802f07c626944cd893f133a0e3c0218687029213c43768707029a267402189a7133624fc017811704ee26644fa83c9012602e4177414d92c213bc44187bb0fe6150443782d0829327d44cc83c906760eca08bc99d134e010c343802f07c626944ab899b127e13e44cc833b13ea268c1e483b2808700bc1f180428077005c00a80190075010e40489a3090e00bc624899d1336132c60d8bb703a202246028c13185230fc4c789990c8a1c34226898b181e1fbc4b787370016168411c810d10ca33bc67d85a91bb230944d38673103234fc53582771ace380c6d48043133205343a040439662074c4cd84ef133204341e489bd10ca1f0408b833902921b540a2867d126a010c23c41d399b6338c40185b103a622ec04e820c891734442d84487933226744d289a712ae266c339893f09f2268c19d876888d3121c211c08b0996266a08bc9990c8a2edc4ce899b0996376446189a71c06206413b87470706265c2548116849b336c2548ce31a2216c4126411783a22f444c5899d1836022460a8c290862002c2cf8c49131e08e467785ad116625bc39b8cfb1a2216c469f8d67180a23ec6728cf7130e20ac6a585cf0bde045c40a85a3049211a44698422822f336c24580df1056045c6a585ef12b9120e226898a88f318cc3b5883e851f0ce436a402f933200bc4d1899d133619cc4d388aa805f00bc4df89a5133a23cc3c3402f805e221c4cc828e88c70cd4351428f8be617c43dd89a3134e0f2419a8628815711e40558542805f26fc4d288f3133a00bc3c341d3895234446778cf7130e) (ReplayFast.packedGroup 6 0x1e6c226444b89de1294162422d845a262c225883b045d1a56602899b113e1a542658c1d12f911e6391899087ab26641ea84788f932d142c5841a86c30b5c1b0477b860622243b8475592fa1bec2404391934a0f841c8474b8cee12fa39dc09d0426269a39cc22f12f91cde25d81208e5f3094179472591e2268205ec0bd1316112c41d89328e4316ac5e8844b0dba2edc499411793322ed426e81168e3311340ca84dd176d16e62ce85b883e711c433b859f097e07ca024c5ab00911c5e68987c88e2b344c41545b19a2616c2361cd11105516a639b85a88d831cdc67e469d8e5e16a234cc72f19f9088e61e82228d2b30f44b741ed83da304a346c1ed1829002e0f6800a81130224609467781123052238c089001507f60fe8470890307f4240444d83fa3042116c22d089907c611681f0817b02f4226452f92e2269211ac3190a5d06fe11a81be8a7314e44cc45f38d2a17ca074c33b01d119be33b873882f319bc0bc40c7818e2682217c067085d0e1633b83848a3b08d428e405f80ce017a335c5e50e761c6438a45c3913a170a2f1c68d0ef50de62f1872484d30f8c134418584ce061206cc0d91349026621f8378803f0264096801e86c70e3c34c425990420d8a090c38f04b1037609080dc89731ebc25c40b7816e1b022fdc8270ff116e62cf85b88bd7072438b41f3931e07ca2dcc6c303e516ae05e81f0833f267460d84cb0a2900563a580150cd6067a2aac66d00c617ac2d985b881eb087c07a44ad911e16aa0a8c5f10e92054224cc9a903d10b2e44184970fe5020604082cb066a268a165c2cb02320eca16ac99b09de083a165c3c913450206040833f133109861c7869a844f1cac256415987be0eea040c7bb10421e8440f84610101032613081588103266424c892914d6220c34e85a305960b544cd858109de155407684a7019222bc11385fb01011a764cc881f104229ac494888313361cc4277869d0e42129a154c2730ebd090e425899881d30cb415480e90485170e2e180d883d707ac3aa442391de13ac0fd815e82b3108c3e9413981ca04440ac8605079204e2256c4ad0eba0ee20f7c31d03dd066647781989003121c0ad4791934210cc4d1477b907e266a144c27305111b461e4811107710d661ac81fe8a8b267433687450c2911064d382730a89093e1f18880801b0044006824f041105e60ad85b30da1004e009800f0022269c22081788eb30d0420744c3930e203c2b584c28e7317c442f468b8a6e1e4a1b1c68b06c51ca620f8417075d124644b82f48103124404046a389b21a8a2a8c7910aa1190e2758a4f0c851c962e0829a87b3354c4388d5485030a0440c81da87870f641e1471b822209441e489a284e30c7413882ec8e2f04641f846dd9792137432846c38862263a27ec86309f91ace44482ee8d3312f412d82ae87bf0f5c1ef89b08d2f1a5c24045ab8e361ca44d945a98b5216ac2b58cfa8ccf23bc3c34663912e09cc1f2422f845a08ba1e9c3d312dd1976624880312dd19465e8898a8c8320c43ac815a86d3088c40140bf817e03241b4463d82320274353899a8c270e3c1f185e50c8106360ea81e1136103d607a8391031a03dc134460f8976225447a82ae84d30e3c4094179934e05e4134451b934e10e4197840c8a2b30a461f450b8b76145216fccef09520b7a1bbc9a704ce0dda27fcbdd17be197433189b281731e0c05c434386860d5a26fc181130d1306034806b0c1d0fae16c89a083370e7c0cd432187d60c821c5c38b134d123601089a286cf09a44d3429189620a421b0c801134d066e38f819a86af0f841d842e582be1b4c27f86c2842b26743a285070e71082e4cd867b08d506fe602851c833f067c26086dc8043008419b83390da906de44d878b0415066e2748708830b105c144410b882e099c21f840e806b0c6436c402193361da44cc80210ef626840da84090cf613da012c9990bd606fa010c1b7102e1da44cc809309421c943bd89a1036a0d941c7854d0a661c1437c850b06c2039410a899b037e0404460810b0d7a269438281b70a9a1da44cd81bf1332008401481b50ef60d941c789a10812298439284a106c2142c07282150df225ac4b48533118221fc44b8025134a024c36a86090002087c0ad82af09c6061438487170d660e7c489891d0069042e25d82590c7a087c07b85170c11040601484a10e4a199c172814d09c60d5c0ad40258a2e184c07b80250c2a066c4cf402193361c143b4809313321c940db854d0d12250c1a881b50ef60d941c789a1081212841b0850b01ca1be429981bf0042244c48e83670a2e03dc4c0810b0eda04040ad839f09be1c221b3c0a1014609aa010c705036e15343b4809313321c94250844f0d1219441a881b50ef60d941c780a313421024530850b042a1be44b480a104d6269407284a10e4a102428b80f713020b3c18c86d911ca0dbc1b384e30d32008440e828d0fb613e210ac263134100760fe8c05090208b400e851b1336123410a874b0dba00140b046718ce2266a3bdc0930ed226643bd899a90d30c6417a413391ee21a409946c190a21b02370c15b0f4212e21adcbdf17ba30c4619874b0dc20d6a454c8e913491b463688948910f022c0aec74b02b9220619683b88f9711143e54399934a0f5c1cc839090e7224c0d240c7818e0ff4439815e8407))))) (q (q (q (ReplayFast.packedGroup 6 0x51401489a109de268449f867b0bc61eec0374145934626643b4407d8b2a1c7c035867b134604940a289a30042049425d840d00f905164d0893f0d4213bc4cc88f707921b440a2847880fb2664014826305c60bb42a683650ef6009403e8120881b268c09283c907650b7e17984cb0ad501ae4d18147134e103413987ff024a1fe41d989a3133a103428d83c9134e0084171871302261ab409282d30cc600a40358745134a151442a87ad05bd1ffe4d0877e8ff3269c1fb46ad824a26641e483b28a37269c4a3440d8d5a206c4d389a3004221ac139871f133a19b409289a10a3610344d284bb088e157c1608525061e1d140a680fd0f060aba356c9a3024a26641e483b285ef24fc19f84ef0e49048e132826310ca048c17b406f8e3a13bc441806f0d5907b6005859f180a07b227dc6d309f51fb63ff81d399b633bc25481d28e4315543f0802910010b7e25d80250c8107be67182de810f021c0f746c38a4a01cc39045ef9a7e17bc0258d4a87b334fc2e685c91a960b64694859a80971b0c0258714871b11541ec838c8e1b08bc08a4655910e037a1c6c6550cb501f6271838c80d71c74035807d0e191fae67789b70f21144613982770725043e4cc8163021e00dc28887ba8fc32084188467599ca33dc33a47dd8952243a158c2b107c90a8615882a08f2312a447e476787c60cb4368432f933a132c60d8195184a1bc4602897c84db0cbc136475f934e255443344218f4210840ad474786320eb20f4c99d12ae07a20cdcdc91b96066c1f642f78606194c17b4723935a1a520cdc8d711b2066a390c0750335113e46d844e8e2f153401246dd8daa0b8a08acc1d02291a7e5a280bd0b1622ec2d5874b0ce219144cc8bb5089a15aa349c67109960bca338c1950ab509b613684170ebd18e64c387148bf3169c2d683aa87bb268440c83dc8ab73074612855b0445005644f80150d29166e671859a8bdb162c2264115832a04522f0c1951359175617680208b371b04059459584c61dfa2bbc9a70f760e4a2b5cc1d184a26741798223002a156e602897c8a670bfc303437f866a1d9a122c37f1bb20912266c7490bd9106e5e480b508361c8a253c0b503d5114e2298081126d07ae5e48b451662162c20d81ea892f193c2624473895213b2217c5950ffa166c3ee4115984a1a52008c011001e045435143dd87ba2682071c9990792038a209c19f180e10c2154c71d005219c40ad406180c20aa44ce804d134a0a240bb84130f5a0d04000842f02fa266c194894709761d4449587eb08e618e4481876913320b3c2bb85bb05150aa602689a506820aa2209c04d134a0d0435e406780ce2662060c5e51209019e38e80c080cb0494298406180c20194033841f082e104c392444b8a660bba217c17f0f8510764cd867b05a90e460ba875f0d0610421b9c08b002a01ea1b6c1e30e8a06e2191c7ed09990136000804d06da05f436a855f06450db613984870f21013621c804c864712ec477878b055d04de4ab8322809b23bc3c58061084a268c44d878b00ca1f4c4d08081085d00fe026803f026d0d7619a876886ab162c24043518a82129c34f870885731e8436f40b7897602dc2f641eb968a156c39140f38916012c2d840c5845a1b745db40b597921c82059c8fd0e2e012e2b58cf6806300c40258319091a0eb2018c99b0096123418c82ed0062266408c8147009612344d087bd125e1c7c277893f04ea1a8c0b1806f0cfd012e0a38031133204643fb804b07e218644cd80b300960c641d640b393421ef449784ef058a02964cd89a109de24fc24e84970cfd012e01889990232028c05086a28063029401883b301e6012c4d0882f1335012e318831905d900c610e833706721b54059878509b203cc4d087c303d6012c01883fb028e1ef419a899b134224fc1c987070e9217940fd8889134213bc09f839f0d2500c619b80b30f0a1f0c10e80f313420ce436a84d903d6012c1fd8889028e1ef418c83f10572078c05a803112a2266a05ac0bb0c3226840e784bd0a26129416284ef133500c61f880bb0c3208744d0803107e202d4277899a8063057c01884a50a2612f44cd893f018a1f8430185f904f50ae607989a1133613bc0a3833706721b5405987850f8606e40bb80f313421ef44cd893f03d622241f88619043204fc076815f016b186405d849b0589012e444804b024e0fc44cd8619016a112a0f5c33706721b5417140b3866e0ce436a82e3016622240d782b909420b12079c265063203cc19c86d5075903ce13280a506320ecc09586d5075902960a3821d078e0f2450f83cb133207ac05180a50126028401a835104ca09ac3e1873513361dc43c984e913321cc425083fb056e03942da851701e6057c07b837306da0d721a8c1eb079226644d0882f133507ae1e48999143e0c6417882ed0baa0eb431889a106a207ac43783f10096266c05a881a86a30c641d689a105da18c413b82f111120f244cc8147043a0fec1a88177133624fc40d841d06aa13bc4d04355827e0d5405d83f086a30c641d689a106a213bc4cd43558e92179426b435186320bb431883c913320ae425083ad134209dc1788889028e0b1405d899b037624fc037867b0d59051e4d3843f028d08764d2821d07c20cb42f0839106320eec1a883550c621d1c36a82ec8fa705d43ed4723832a) (ReplayFast.packedGroup 6 0x8564d3895910cd07f634684be83af206411840fd9a7e0b6407e41c79b7626944d18da9066613c20c3c93f0ce6255c229417b99de336c45e80ff0219055e15882328297074c3794123838e241a086cce307b217bc28d40fd8b92048a03fc07f133204341bf89a280ff1ec4009812513460cd403f85e703ce075c1d980fd078a09cc11340fd812609cc021407f82f6168c10a89a3066a004c092807d0952061c0ab8c1b133a132c1da8c4919b608ec67785ad1bb205dc3318c050112067c4c788bd091607f44ab8403127e1b241fb836506fe0ecc1608db907d22ed41e2822114d2359c4a3877f07ca024c5a28d2906260b8c34880bd03a60e8c44282db0cba172c07f8d33109e205412485d700fe12c43f4878f1b5234fc26a407f933a020403f893f0eea052c09f407f92ae03f43d7893f010226744ab8a41105a01fc30c815f0cfe1dd40a541fd8026268c19a812506ca0ecc1f481fc8297139c1fe87a102960caa110c2910442186a0fec335024a024c1398691085607f210ac9a1042909f61e087ee844312644ce4215812620d20ffc191113d07f61df875d062620ca0fbc1f702bd061e0e885ab176a10b45a2417b934a04941fb407f933a16fc03f81770c6d055e0ba87a8824f0f6c1de40419b520102091c80d030d04162d982428173172c427851a811b02f437d8048808336b42bf4013934600142468123002626641e480410cf6255440c893f0faa1842020c013133204444d189a706fd004e0028123080e12344d1878f0026023433d8029051a121c3af88a3008102360098273134d0106014827d11261c7420386290c42059c13f865306ca0b4c1b185d28027123400281230f1e1c7420389a3002619ec4aa8819127e002427e87d500520a3424380e70c5218840b385b30b5e0a2c110820b035e0104181872903fa08542ab40418c220f241e58243084e1b8c05c810507ba1dd429088d108e9004e24680050246049c3c7871d080e02344d189a7066a230c4738367002605ec1f2861105760f2c1af81ff02ae155c47786530ac6221407784bd0082144a10ac205054d010602082a50c42174a091c2151346048c4d04215891a1aec00241f989b2185a0d2cdad047e10bc3ad830109bd024625880ee811b268c046886502490236002899d0cda12344d1808d133204441e481f906fe184419d83390ebe194c4d082630dc902362468005133a257c336821505a2141c2a289a3011a101c0488893066a230c30887a10e6600a42c440918e42269a046c005112612344ce854512be19b410a82d10a0e268c4d0830304c60bd4372844b11be02340488125034a136416084b70c361e8415f82d710f20a8215fc2bf07dd162612a86fc830f1bcc0c34581856208ca2bfcda9134610bc3ad8489049a08cc019c0330afb176c22683331b7115e640384891b5a1d6a2b8cdad085d15ae67784a90b5912364d289a3065a1af20c3c5d7102a0c0425181871ba212322aac1d30b92154e379851b901a2054278c5d709460c046e884df8466123624482b08307356c0c144798b22373a11fc23f0bb111c611f8dc2889b1f642ec442f8fb2370a210cd4d1ac110366a585cc87e7352c6b043b588e21682005c00b0b410dbe2ce85a086c311c42cf43518016167a180ce030bbd0bde701857e8563380c2b842a99c0a177a126ce050ae1048609083ac84430aa44cd41fd94260ac2052ca31014907be1b089a680bb19e402e41a1817a17b209bc1371349018e3a4866e80bf018c02f4191829e07f20aac5c31349053e116844c809301244c541398756172a087c4df1a6503fe66d81ee81df224c15740b98dc619a407f815e80e3170c370406f933a306c265872e80bb14a402e406b8f4e165c217400580d6001419689a2800b268c20680b9000a00a44d0893f0cf60bdc410806e800b00140358337143e024c092899900e2064420689a500d602e44d0893f000a00244cc81c9066e287c31a867b0676255c3a287e109e2154c38289690992171c25d810f0c9217f409c814f090a16643d080ee80e326742fe80370a2616dc0a183b4800b268c05c89a11036103405c89a1133220dc292806b143e13bc38f893f0cf60cec0928149110623dc2b0879f08f2069c052841d0b020d443dd8821000a11740678155029606841f98375133a111c0384191824a219205cc9a300d60cdc19c819100d6287c01080b9081a19ec4d2833b024a12ec110803104c600a4171877b1112138c1b782ed0c76225c15787830f160e7c0ad86210b5d088601080b9081a19ec4d2899d0aaa249425085450a4a1d14014876105c61dec44484e30f26108205cc0b9134508262468208833712343a340b9976e0744238899901721654598822d0cee167c25d82631ace146c7018525081a36e44d2806b024a34fc0108031124a33bc66d8c05095210c460785a70b5a162c1108c1d184a376417682e3061e1fc418e831306360c043c987e5168a1a7c45d819b0eaa22f43788da9049908864d2800900421c7c33d833b12ae0bb42b58897063a16fc2bc857d06ea162436688cd044102e64d184bb081a19ec4d2899d0e8a1d841318525024a00844d280b905d915ae17680b986ca225c18e80b90241146e0358335134510364d3806b066a268a0a2c78d0aa101f61df83db077101ae292806b134a1af2035c06b00fa)) (q (ReplayFast.packedGroup 6 0xa04ac3350e3e0014139847d012a24244b58921123e2454032810b134208a405284ef1106052416a84290ee615242a5867f0c56056c37a84b6812b001419a827308fa1c7c0a082cd023e0e2c20589a1133a111c4d2841f09de220c0a484cf05fa1d0c242809911de02b44d285c70e8614a438080950a5e0ad448c40ad813e17cc056848880cb0cd4139847d133a1d0c25c806505122022032c9a50912149424285c711de127425986cb0d8a0dd4041863f02a614dc2a84051874e235c0b640039336000c4d187d306d9000e4cd899d00061b1c164834f122a248c490890900ca268c08c838500a101964cc87310b6a11aa028c1c11349000e4a3899d0356266c164834f12422674198891f052a266440d89a104ce000c4d183350e56061421989a5086e1e841508261024a18441778051063d000e14a8999134601942c280031336206c4d08185134a099c2508731133a042444486b30a4e03741504109859206144d2834f04ce10cc48a899b0f260d1c030829108c215b42b482eb0a750196164899b052a266440d89a11346061419a834f122a247c49180650592266c14a8999103626844d181851b72269416c8d3f19b634ac4ce84cb166207c45da822d0cee067c60d8b450b16053c61282f3189225dc67180b30de60ed411d869d0d8203cc2468dd9069e248c01a8d6701fe205444c82a10492264c09285db050a1ff46e88da9082901964d284a1133a1dc4274815f0e22123c032884108b20422032c13100ca0a8214ac9a30232118a102c99d02be1b4c058853c81bb09cc20b8709053a06bc10280dd052907061918185134208a427788830eea134c35482cb02be07040f182e889a7268444184ef0a4e291c31680a50a910c8e4ce86b903c60c8a15fc4e9057d0d3e4d1834f133626640a0881b1341026604c811e869f268c455434b81160d6c03d406b9b9201ac1a5834f0a9d07fe39184dd06b62edc0ff428989421c7c1448185083e2684277888308520cfc3e3410593321c7c4d084ad09de220c0a4893f0fa21f1c054810485930b2421f827309a610cc4d144d393360db64d0881b10110b264ce836d134a0b2426989a3066a04641e483b289a70a844cc44ad9342220c1ee436d9336268c0c289a106da206c4cc436d868204641e483b28593134c4cd899d0ce612b43a889a300c20cd4164899b06da268a164c9a5070a1ee426a84170ed226641be82c889ab26842778883010224fc0c38919027e227439e42cb8c3226842778883010224fc165867e88bb02941624385933a19cc4ab89a90ec10db63b381851332206c4d042e59ba620e2142c583133a13a430a81e306da26ec0e04281883e262212ac95f0b8e1d0c172423d93420a1411e825505020e1420f845c847b268427788830d0a267444683850a0608f43b986e089a7134c4cd89991346050440d89a089a7268c08c833507920eca260cd3f05b214fa25ecb31181e0d2437780c4895b266c25684bd134622aa25ec81b133112de06786468963171c3a884fa815b02b415a44ad934212b43ed89a2895b12b44d0834786320d1c34484b11332268c0c2810689631a944d144ad934205044d1449985b2213a246c2d90b9512264ce89a50e86171c47780aa8693162c5a28b31181e02342534347868e0d2436a83ac859326743a8806108c2119c144815b0a020b2223acb31168a0fe43aa40b38d3202ca229c0cd07d717241f5444f866e205a1f5cda913461ff421e83ea834b0ea419981a488971a3c41384d2804f009c18c86d5075906966d481a5134503f60e980fc829b14946e48dcb0af60fb446a84c1095a0532130c273066a059c2e2860904c2147a132c2650daa1d1a217c4b1104510b617f897881bb037436a426b86320eb4051826a8033206400c442581120d8218fc2f90eb904264ce8751134a171c16784af0155041e4d287470142028c4ce875107ea12842e382650f2a0c6436c826b0f86059c1fd82cf096a10940ad8109020e15343eb4315813a0c7c1d642f1862a0bc2215c3df0115109e46386311299101e1a6844f1365100e19683e110c10f7e5e483de826f2cc409b435597922cc45db822f06a90fe659887c887d723f42a943bd85c20ef21d4cda9134636e440a84a30492176c1808233056212243ad8dad134a0ea41f58806879f36e44d28d3f1b520f3c4d1435592fa1e6c1aa4137968a162c34b40718972269409b80708333269409b815103310fbe44884da87bf26645da84dd0e710f3e2f78d331a8e0ea21e5c6751a650a5e47782971001073e47781ce868b04ac1a243bd85ba05821d4c80d102a128c2ed851b060237246e582330752236415884e50af10ee640a8da90b96201c11b803286c716f4445409784e2025a1aacb3106a90d7e13185328413098c104432b92a6151a189c3cf07be0ee2169cd3301710b4667787dc857f160c3844137934a1e2c09b42ad9a660a9a09bc9a5051a04da113cda9044e268209bc9a511de04da153cce31b5234fc1ec85ef05b2351c4068815100e00ce6d489a31b5a11c43ad8489056200cc11942a5900e2014170897b0ac90a862e388ef09761d44167427f8d7636ec05c424789660fe42c9422785b2172c1134231933a26942e388ef05460ab20d2c5cb100e20340d24227846e091c0e340b985b202e2062c1f10189075e4d3895903ad) (q (ReplayFast.packedGroup 6 0x2cc40f8867706c208ec34e8cef117a122c26e811f0d76206c67180ff134a36ec4d08d2b01660262013c9a30282266401a80510006269c0138165134a0a342918466806b05044cc8131006a12a46248cdb166207c40a081170cee0d8411d899909ba2ed4086898f0d3a33bc45e848b1a7e36a46ec8d6700062d1445d881b0342268469582d903a61724379880d102a00cc44c80ff180a1c8a01acc4919b62cc40f88141022e19dc1b0823b133213745da8083021a263c34e8d3f0e623764028833b1ace268c00189a7108200d410e842701b20c645e4889b113a2d141d682d904ca11842c5881b0a86028c050812b057e1e4c6958ce3056e0d5c1d586c10b6a36e41f540839892336c59881f10282045c33b8361047636a44cc84dd176a37646b389a3000626740cf898f0d3a02546248cdb166207c40a081170cee0d8411d819f131e1a7400189a7133a19cc60d899909ba1cc45da8dd900a20cec6b389a3108200d45e4822f032a25dc67186c101e6054c04e8315118e268413b863109de24fc3e883ff027e0d5c1d881b9122226941c781e30d5e08142e38082812b33bc25488bd091602543778bc9045e06544bb8ce301fe0f642f7880d102a0a840e34095966222ec04a415399b6338c3608c4908d2206c47c89a11a560ab20a0c0510676268c35241158b1607fa084c14f184901c608a874e80a301442548cef1892336c59881f100e2045c33b8361047616b45da899909ba04344c788bd091604246ec8da91ace268c00186bb103626946dd89a11a560ccc0e980b91a6603fc08f8131813a206c4d08263063a0bb208fcb31035622ec08a4109989201c45da8b31022e266426e8109021a263c69f8051095233bc66d81f10cee0d8411d85ad1bb236a46b380030b16206c4d08d2b05b20eac2e4880d03a61bcc40a8033038e226407f811f117e2f24150870c823f31245988b451176053c6028722821b2cc40f88677180a10c2084c051095233bc6248cdb166207c403881170cee0d8411d85ad133237646b38003134e26740cf8379131e22f4245899d1a7e36a44d3881b0ea2268469582d903a6172c379880d102a071c47780ab87ea1e8408f407180a2268c08c83c900e21aec4d287a280e304644d183c9137a376402884a919de36a46b38c490006336c59881f11a7e02ac4648071122e2d142538bc9018a162c1fc867706c212ac11d898f0b5a22f424581091b720ecc19c86d50d6206ec17181e1180a072c0ff8ce301fe0f6408685ef07460ea417c85e8821304641e487a2815701442548cef1892336c60d8b3103e2267426583b5047616b43a88003134e19cc08c89a3079226f42648dd91ace04241fa85c712ae047c3d087a302ce0df405586d5176e127431682e3045a30144448677097a10c41628977131e13bc67180ff117a268469580f30559042602884a919de312466d8c1b166207c44ce84cb076a08ec2d689a31bb236a46b38003134a36ec0848333018a19dc0cf898f117a122c0bd8977180a303a08fc99d0ce61ee436586c50ec218541458957062e12ec0f48221093a161426888950ad2197c34541099346269428240518212268c0288003134e009c4d28955134a266440d89a10e620c6413180350e8e099420c8793014602840958339057e0adc1fd80e50b6a145c465815e804f266440d89a107c20d140134109823e268c00189a700221a9419b86d50e8e042208fc0510006269c4ce8673042a268418a81aa81330ccc1694051934600c402889991346000c4d38099023e21041328339020d047e02889991036268206cc9991036268204cc9a3013209941f08344813301444cc881b134101464d1805100220992028c003134603643ce8c4919b62cc40f88099018a19dc1b0823b119207ac255898f0d3a2f241fc8b451ace34a41d5811f183a30941e98dd900a1042608c89a1110613bc3de83f10c5a134c05287f280a3336c67186c107b2268440d8bb71a5236e44d2858b1b522cc408483cf1b92372c02888f8823f269c4d2867312ae02b2085c7bd08b9042666d83d919c61b04086851b11f2162c69f8cdb16622684694881b0b362edc37983bd00f503664d18003134e267433980d90806268a06cc9a512ae02b600886a504ca0cdc4d086d5127e1ef43ea40999346210204ac4a919b62cc40f8867706c208ec0cf898f0d3a33bc45e848b1a7e2d142c5881b0e322684695897705b2166c07f83d90de634cc40a8d47034901d64d08d2909de220c354845280e304641e489bd0ed20a3c375406580ea19cc2584003934601c44cd800305920264032888d012a2424530891f015a10ec4c485ff134102b64d285bd01b102564cd82c9000601c44d1809900ca0d9c4464065800a09cc23e8095121225ac48f891500ca1f6c4c489a0812b102404a89a081330cd44d140958502076a038c99b00061c7c16489a3066a02540568099021203742ff807108761aec4d240719336000c16489a3012a02b4084899d0bf601c44d182c91336000c38f8095015a04240c280dc8213149400140998006268c04c802106320eb206ec9a1095a13bc441809e815b268c166899b0592000c4d18095028226840a4888309de0cd438f899d0e8608f4259849d013e152438080a9015a10144d240ad8b8e23bc32440999336268c4d080990d4222ac4cc40998a4a) (ReplayFast.packedGroup 6 0x5c44fd81191bb2269c4cd800109de220c0bb83490b16206c2558bb7137a263c02087a30a5a1b5445e8db90cca122c162820f094a1274374876b004611fc6b3817a80bb26944d1832d0ed1012608c80011346266c40d8365005d0106598822d181e2d1445d81fe80670c7410680d90149000600089a1063a0362000c99b0002162c5a28d2b1892003c59881f1006630140448041001e000408c89a307921e8c35d89a4808326645da822d1176053c0c8843105be00540e980ff1a6601246ec89a31342126469584a919de312466d81f1084a08ec2d683ab065a1af45e486bb09ba032406f804080931aec4d240418ace089a019c00103562672000c9a100020c7406c4001934234ac00784a919de312466d8b3103e200045db822d0cee0d8411d85ad075626644cd8b451176162c38c84ab131e22f46ec8c0500a203fc6998d67054d000600089a1063a0362000c003008205c44d08263133612ec4d1800109c61dc436c830f03621824408836480032684001804102e2269c0078dd905b234fc69584a919de312466d8b3103e23014212823b0b5a0eac2e480890b162d1426e80490862263c0e986f3133636a411b89a3181e12ec6b388150066071c44c837d01fe1e8439183a507f2056c5e48001024a1b541b2878b024101064d082d91a7e003c6958c49166207c40208bb5045a19dc209898f03a61bcc2548cef19b6306c4cd899d09960ed411d85ad075637646028c0f12ee03fc6998d471ace0ee2020cd2b13420b646ec8041013a098c18e82ec8083003c4d184c91b52269c26e8d3f095233bc6248cdb18362cc40f8899b133a132c1da823b0b5a0eac2e48b450b16012433b8413131e074c37982370082071c6b388148083266c1be899d0ea2003c055899a801f003c4cd804110362662020c05d0232000c0208175001e266c0bb89a307921e743a9875f13490176001804102e205cc08c8175134e27ec4cd800f09de220c02e89a3079226f435186d50cca042a02ec003008205c40078319075a098c36a82f5042e03aa020c0411156268a020c99b000605dc02089a5133a269c4ab80ad134501063ce89a2807b2684015848d1a5634cc26082491a7e2264020400f801e000c0be817f134209ac4d1402b9a7e0b64379400f9342268c4d3800304ca003c01e802b02e2026442086a5020e2662013cb31168a162c2404003804e14944cd80f3004e01d400189a70166018c02e8005134213bc49f8883097219ec38f809f09c21be438284bb11c2208414b405d934e268424384ef127e220c25c867b0e3e1e3c3af8819113a0a3421a85190eee03bc02e87b30f8a210c193406380c60274131831d05d903f625c899906fa0b5c033867b0042091c12a810d0bf60a3407e86e0821b14a43bb828d01fb1e843b740ef890e10a437040db865a1af2059c9a3134a036c4cd8063133204c203ac0b3004e000c4cd8075097203bc4d081510aed03be0318263063a027417640b3934a02cc4d180db87920cb408c83b28167266400189a7004e266c33d84f680eb009c25c8003134e266c4d1800501b625541f780b300ea04444d183c9049d01d60aa81ef051a01d206dc9a3134a0cb435e40b3934e19ec38f8999094217941be81ef05ae226c14683950eee138c49e89390cd6152c43f840680eb269c225833b0ed1018e0798003134e009c4cd867b0e3e36a44d18d670a4a018c03a84b91bb202cc1e480db1346000c6b38da9133603cc031802700ea3764059832d0ed1036e4d2819912ae171c33388ef09c614042fa8709109a1614369876d06760eca059c4a919de336c59881f1018a19dc1b08b450b16106c25585a70b5a06ac69f8bc907f226645da84dd10360a844c189a11a5626946dd82df05b20eac199855480eb149400284bb10e5018e4d1810d0792009c4cd8003134e3764292874901e612ec36184a919de359c66d8b31022a1adc5e480c503d607b40fe83f90b4e02cc2d688bd091602dc69f80630ed20cb44d28db902320084382836501b601d4131830f02421e4c1c040638006269c013899b01e6268c0868749022a0f2435b80b7095233bc66d8bc903da2cc406281fd0b4e16b41fc81eb016622f42458dd909721b0c33d8da91ace0464031885f0f46008431789a51b720b8c373800911122684695814d01f902de25d87490a4a059444980ef0f021e2431580b6821b336c59881f1022e19dc1b0874b0b4e2ed445d899909ba19c434e899b103634ac1d580f303a633bc45e8b450b162684001802713461d2401085251bb21b0c6d48d67075a043444b8bc9088606fc3fe80ff1a6609fc153411582220f240028505134a12ec3c7863b01dd04364cd80f3004e00144d1810d134a12ec3c780ef071e0d94092410d87c60d9409240f381e6000c4d38027133619ec4d1810d1036266420189a512ae02b2086c0271342066a079c99d134600c206cc09d075902ce60e8c2505e60d6c2ad401d803a1cfc0df4027804e266a04cc3e106860d140414095865a1a92041c319123501465988114806b12a447e4027934631240018cdb166207c46b38dd9028226645da811709ba36a433b8361047600d4086898f0d3a009c67784a9117a122c02886ef179208bc0ca80830282206c4cc4083934234ac0e986bb1b5231244d28dbb066602e469980ff180a1c8a028c4a919b6)))) (q (q (ReplayFast.packedGroup 6 0x354c6aa82dd0aca21d40ae80aa80e7047c0398116824333bc1e5411f9a52268440389c5022f33bc1524115827e249a061c47b146a07ea020c021027a1e0c3f48490806b2edc59881f1045a19dc061898f19de22f44cc8d29006a26840208000817f0edc1374063804202fc0af813d129d006e67780011662018c00d84ec821b3734122410983e2009433b84bf183a065c084867106b60bca034c24d0e9a041a003c51d01923394003406580d20192085cdd305ed041e6e985ce820b374c23741019ba20bda07fcdd10b9d03f66d78dbe81e7339436040ef9bb20aa2075cdd9060103a66ec856e81c3122c20640dd8b62103206dc3ab0819036624585c881a316c42e440cf8b62172a061c14f095502e60ca84aa816f130c38a40b3898634d2056c33b076502ae0fa82d0815311d409b40198032269a04cc2390ad502362dc856a80a330145988bb7045a303c4cc8051133501ee053896280eb246422d406f8ce61b1c108406399de01ec239405f88da1b7202ec2fb05e1012e14388ac801b02840064049934e24fc33981d680831bcc1f98d531aaa0b846a3887b0302233c69985430fcd00f64108680804b02340624021933600044d280210f4a206c4cc4023912e117a010c9a50002268c23689a105fe0f1c3d1812b0daa0b8a00dc01b04bd003e131800105fe10b443b893080070d1449282010da90006010800302ea003c011899b0002269c01289a311de019c0748768804b00044cd800f00ce268c4d2832d0ed1003e00780230d7600840018175134a008c4cd80010e3e000c0bb89a7097200944d2800f1336268c19680010046269c00181b503661af41d68329063a02da012c9a1095a037444184ef127e268c24e85290a921f1c05485f1020a1d9c10780d1019e089437a8206804300040118025134626740d58021042500ce030891f02f100964ce80231336000438f800302ee269c01e89a70002003c01184b9046226744cd89a3065a25640018177004a23bc2e382a3051a03f439683c907420acc072805f0e160b5c019403d9342220c27782150292140c49f87c701a21072019c1b70e520daa012c9a70002008c25c823113460cb40198525133626742658b3103e2306c1da800f095233bc66d802513461da2012c999022e1a8401240339b76000429289a7001e008c000899b134612e411883331b52359c59881f11bb200cc4d38001004612e411889a3065a1da2019c999176a045c06d84dd0d4219dc2098bc91a5608bc0ca806f03a602e4699804101fd009633b84131a5617e2011c003004a05d44cd8023133201244cd8001000a008c4cc899d0bca00f4598899b00020014062800303e219dc011899909ba2f245da822f032a12ac0128369001e12a46778cdb06c2169c2d688bd09160cbc1ec8da919c603fc2f78237134626742f28d3f1ace376440a8033001e00944cd80010046268c4cc80610d420cfc3bb4033913236b4238875b0afa20e40198686807b00f447787868093206c4d040259336008c4cc8049004a266c00089a7004626641be88ef04c61284033871f000606d4292830f05da030c2a584e30571012640d89a0804b26944cd8001004626641318067000606d40d98525061e0a7c01281008083266426e80c517922ed41178195183630944ce84cb0de230141ef402380460d744d1403d934a0ddc4d140238002266c38f800302ee269c011803d134213bc49f80ec807b00044d38023007a268c1e48003036a069c0d985251336000400288ef0e3e1d2425d800906c6038413181cf08921f8c09a820b061e195c2528939127a051201ec9a51346000400181b307921e8a011c001000606cc0d381b5134e003c4cd80050e3e008c01e8a690082268420e89a301ca0f242b087070e061bdc28882350ba900f6001899b000223bc0d981a7036a1c7c4d183c9007a01240018001036a23bc01e83ac80932684277883705da04cc3838510808323bc29283ad112e0c74266839f0976253a01ec00113361b0c36f40338b8e1d0c47788128047000400181b3134a1e8c1e489a280030004011800302ea26744a381aa8047266c0198999103631244cd8003000205d459881f1180a02240cf898f001e12a46778cdb084a08ec2d688bd091600cc5da822d0cba03fc671804b004637646b3803c806700041ae89a2804700044a380230066376466d800f19de31244cd8003000205d459881f1180a02240cf898f117a2ed4116865d19c603fc2f784a9084a08ec2d6848b07b2266469f899d0996306c013881b0542022c4d08d2b024a0fdc06f82d91a6636e44dc85670aca359c12488070482264c6d784770bb636fc172403380020d744d1402399b6003c6778c491336000c0008175166207c46028089033e263c45e8023176a08b432e8ce301fe17bc2548425047616b424583d9133a266420084cb1836268c6d4881b134a0ccc6ec8dbb1a7e268469582d91a66351c2608249094611346e888390d0e36b40c1856501be1af4215402380020d744d140018002266c011881b1331008e00180010046266c0bb81190ba200cc2e881190f4500ce4d2875f04a1008e4cd80010046206c4cc4023934e266c00084ef110604640248023013a0fc430c80330589008e4d183c91b52003c02e84a919de312466d8b3103e2000c0248c05084a08ec2d6808902e6) (ReplayFast.packedGroup 6 0x36e419989a2800700145da802d133200041048003000a0004016899b133220bc49240039a56266c4ce8b3100020d7c45d8c05045a30743678c49002a07c40448431131e1fac015808d19de26dc06c8d67102a09242c58027168a098c16c8d3f0006201c6a3812106e6022c5e481a3033a04cc022400380820084000806b1b72000c00f837b1b4e372400d402d800a26644cd881b1341007e00083c7133a0084196846d088a1e8c1dd812d02561f0c3188389070e0f5c39a805f058601dc163819300a60c140c780570319007640a81a900d5006e2b8800e800b000400289a11346249405180a109b2214a007c23f024d001602089a7001e00144cd86730042255c49f800107a2269c08c8829015a13e2002c00513460044000800f005a2632002c99d001e266c00089a30036001445f804710b61cd200dc02111de268c007803d097601044d3800107a20464056863d133624fc41484f9088e0d7c277809d125e214c19c8d29114e1e944ce81df180a307459880c50d9e07c404484311ace263400f80390cca03b42a08219123236a404f807b0e0e31240ec808d131e00d46dc8b31018a2f244ce80790082269c49f84ef00020f4469f8021176e0f541178055009e05ac1e984e502de1fac39386f301f6203440a803f094601b42be80f1024d003e02089a71336006c339802112ae003c00083210c8a001408c893f07a21f043b287a5015a09f41f48db909f2359c13b881f1346216c19c80630daa34a4485892f05de0bec18283a305b6007419f846100e9007669f8b3103e230142128089168a162c012843113360014624898f01321c9c0208bb71176064434a87eb0de6205412585d701d608cc15880ff1b52128a00dc00f133a07744cd8005023201044d3893f09de00041e887c10eca268c42d83390daa026c497867d0dd600e42c782c502ee050c3ef83d4801f2f241fc84bb004223bc08c8b3103e230140448b450b1600942188041134e00f44cd893f09de00041e88d3f015a006c4ab84cb0ce61d4403282a10cce171c27c8d670c7e2edc382827703221e9462482f31b7222a406b85b900a2003c456865902be0e7c21e85a91a5203241b880a701e623f4070801d00e60c644348419061101d64cd84ef101501ce69481211a8e108440a824b00e601ae4c985db01d608cc15881071b521d3200ec2571106256a00dc00102320f4442988a70036096c4d189bd06721b542c78082803701044d380010f4a214c4ce84bb004223bc08c899b09de0f444d189bd00c60ce436a892f006a006c00e86190e3e0fc200ec041134e000416280a50f7e1f3413b858705d9006e6dc89a31ace301460e81371792008408c8b31168a162c0128041134e00f44cd84ef176e007400d8c490e0e00244b4806b1b52041201ac99b127e13bc0108731067e0b1424d84950c02182c3dd847b00e9006e69f8cef180a2cc45a2858b004a307436781f1011210c409b8223117a2f245db801d0e9e109404c8d290fd603744cd80410042000401a834b0036205412480730aca264c2ed80fd01d609041198d531aaa0b84158887b01e203fa082cb3103e2301421280890862307436782230132359c0208d3f000204140998d28820b33bc45e874f0fd6037440685d701d608cc15880ff0946043c40a40638002003449280a300c500f601e899b0082269c49f810481f303e41584105934e008431e8829072900f64cd881b133600f400280210082269c000871b030e26740ee8111127e13bc1e887c10eca121c4d189bd0672026c36a8163007216941f8867d05ce04bc4c84063820a000201ec99b10362edc02089a7133604645a2800107a2301401080ad030e30741aa8041134e266c000802107a204640568187133a30745988b450b1604240318795007a04c413a82770532268c08586a280c700044298063001a249405184d91345018e020899b00020f444d38119015a00f44298b31168a2f242c5801d19de26dc0f88c05011200942188425047216a449f84ef1a7e34a43c880db00c609d413b8299134613640b1872480c701044cd800107a20464056803d19de2cc45a28bc90b1600746b38d3f022e31241a581211a8e108440a824900021e946dc88530232359c2c58b4507a201045988c4900c60432099c001001a249405184d9134501ce69481211a8e01ca098c11906320bb405180a10d46268a093c0eb01fe160208bc041134e008429283930e3e19ec40f88c4821b264c4d185db137a0ce407586d504660bbc17683f105620bec182831b038a0e8c07f410b8082269c49f84ef02c61c92082c4d9102d018e6028063133503f607e810b04660ac40828da908f103e625180fe81571d340864063900e0ef4055403f807e03e2022c0630002184434d83cd00890456346835080c700041e0812680830004020812513460cd440b404180021fd44d1899b00c6010443581170142028c241406393460cd40008853133101060108001108e0cd41e3885d01861cc413982a1097626740ba843f0f321f4c207804d06fa268420f846109de189c0408115110a12440208063073e15042ac84950c95043e37983f31aa635541708d4710f6043a08fc5e10d29036669f82d901b101ce694807281b312a406c403d807a269a08bc33d04f2080a038c07112e5033e067885901b902ae69f8807100a)) (q (ReplayFast.packedGroup 6 0x15cc28c81290845003667784a919b62f240f681d109ba19440fe85a70b5a269c073837d0bca359c4778b450e9212ec00487970052193449982970c46124c3dd867109ea1c9c0e9800c80232694008811913460cb41e483b2802300b44d280351a7e269c00f89a11a52001c00189a30076268c67784a919b62f240f68bb503a2266426e865103fa169c2d689a701ce17940338c1d168a1d2400889330d2622f40e980e1004a005c06688f509d500ee001800713321794049831d09761d24311832d1342039c38e8067127e19ec18682ed041a18c41b2854d0432184c00e815f0eea04743bc8325018e183c43686030a1900d60498712805b1aec00f89a7134a00b44d1832d0ed100b64d2800713460cb44cc85e500ce024c3a484bb05c6044c1ee864f003a184c319402583fa13746dd89a5168a24cc6b386710fda009200fc09306060b8a00ac5db1b52007a007c807100a354c0228d54800f2674049800f000e0fc2007c093025604b4041899d000600ec35d803f1a52312404985eb176a07445e4899909ba19440f981fd131e15ac69f85a303a6036c4d089a30c62010c66d88ef097612a4677812b025a046c6b382e305da0c2c44b831b063a0abc5a2878312660054016874f102a25cc1248d471b52003c4778999018612ec22a80cd0c9e127c3fd8797003a13443ab88db11ba00d2007c807001e15c40ba8335087e1874129857d0d0610441d1875d01fe0eec07483d7046636e4055403b933a00fc6948c49012617ac5da81d100062f244cc84dd0ca207cc0fe898f0ad6168c0e980411a7e036c318804319b6269422284a919de359c17182ed00760c2c18d8b45126600b440a89a3065a011c0ba861d0d0600f2023cd670055011616e856510ea1952020cc4900062f244ce80930bd62ed40e8899909ba19440fe898f0b4600fc69481d3134218c40f9856b19de131c09c89a3134a0cb44d084c71a52024c02185a319b612a46b3899d0bd6312400182ed06360c7415d8b45073200543a78973109e20541c8802a807f04ac09680930bb900f63ae8158807701e418e8093073a04b401d87cb02e61e140578084807718c430340398dae135c15e81e308c900d62c681f6805b34fc37983f305c20b746a3816100e100ae01589a4803334a447e801913410036406800c8033033c4b98019000a131c306402b9b76009200acc1d133a2f244cc8bb5002224cc00a4017934a0b8427280cd0cb6005c25982070c2603dc1554027934a025200ec999093e193c36d801d133100964d18da906660012010c0cd071a131200ec49f0a1d006e3a88762803334fc31c80e1000a205401583f31a5225d2009c3a10a16023a005c99d0996306c00581d10ca219dc20985a7131e1a74068880d0bae24cc4be808b016e1bcc40a84a301fe03a411982451b9a1d344038d47016613b4037843c802302d45e48999176a1374499896c8007000c4ce8013024a024c0ee81bd000f02ec1714005901a006a001c00301261c4a001c9a31ace21042548cef19b636a4602807f134e19cc26580071a52268409280131892004419d832d042a36e469f80190126268c03f89a7002219cc00389a1127e0cb44d289570faa09dc021833b042a34fc50f8013024a359c60286c900060fc405d82e2800736e400981250126048c4d18841095233bc66d8da90996001c6948c4900fe306c1b7823b0b5a00145da81e50e822d140f385ab0112067c4c781d301b620340498da913460bbc3f8830b05b60e8c0014005802604940498123134621046d482ef05da0d9431d830b06360f6c16d83a3000900664cc8bb701c607240f287f703a200ec5a28c1b0112109449680bd0a2a1b3c4c78099113e074c393874f0de6203400e40119346001c4d0801300221af44d28125134601f400980930246359c4208da9180a01fc4d38673000e268449f86c907660b8c45083650ed20b041e283e9176a0b6c1d1800501760fc2008c9990fee1b44017400599de12a466d801318920744212823b0b5a02246dc89a5000e34a403f819f131e074c09c880d003620543798d3f0f1e0244002400d9b7226941f680cd0005001603f89a70ce6001c4d0893f024a004c4ac88191126141c37e86c70e1e0012003c09306060b8a002c7cf0379000e379800c8003000c00287950001000e00186bb004100164cd8005000e268404e8011025a04ac04b4011934e000c01080010bee1a9c3af40078fea00164cd8005000e000c4d089a7103224fc0108955024a00042fb875f0d560ebc0bb899d0dd6028c05089a303f20002003c0050002230c4d140059342266c40d89a30002009c2288db91ace000c4d0802d134e20644cd893f004225546d4825d17920fe447f8b310b162d1401284c71a5207c4602808913322edc08c80110d4a229c3da83c3000a1b543ea83e700321aac1d7805d07e205dc06986ff183a042448b81cb0b72014405485a907461f941a580f311fa04e4406801b102a213c4b9892f0096001a016c9a3066a00044cd89a1107a206c4cc402780421aec001401f81de01a4119401b8946113400d400d8bae0032002c44f0001000e00080030f2a00144d089991036266a007c571001d0036075881501f208ca001c021000600144cc82a1005a000413182ff001a20944d183c710b614b200dc0ff0202055a007c06b001e) (q (ReplayFast.packedGroup 6 0xc00587b1134d000e4cc800700061ec44d3400b8012268c00380310709000e00387b1000a000c0048065000e05a44d0893f0a56255c33987510632171c04984f91346002c0038093025a04ac041400b87f60b3c18684af096a057c4b2828c8013001c4d283e1068a024c4d18365025a020a003c9a3000e046400689a3000a002400182a10016268433380050012001c1e4811901260d9405681870e0a17ac017400d934e0dfa005c09306060b8a004c0071346009a003c005000626641508009133200140498003134a0d04003866d0e86179438e80c10872002c4d0800d080a110439d81b3072e0ca41d8841f099e004444b84570e6e12ec014815f0efa1902006c005133200244d280070016268449f800d0102024c38980e70006030438e85e50e860d0417183971346222444b822b097600a418887a10a72005c01985c107fa057c063832b0f5621b41a6400d8cda1b22005c093001209cc3724007801226941a08dbb00062f245da81d113321374328811519de001426580931892001c4c782390ad6002c13984050f3219746028c1b136e359c39d88350e262d144d08d2919b6074c49984a90e9e25f44b980cf0116037c2b38421102a0924006800f10b2201a006c9930029002e00480930426000c5e48bb5133213740038c49131e33bc04989a5001a002400c871319b622f413980431ace001433989a1127e1b240408c0508720d046dd81d10ca22d143a884bb1266016408f83b305da1d3c4d183290abe0efc18d8333059e0abc2e0821f073636a43d0861f039a139c00983f10a32002c4248d3e803300240498834801b002400289a51332024c001811b001a084c00d809300122684040893f04e6001433983411332000c3a884bb0c4601643d782ed05c6268c2af88890196005c0af8775023a04fc06383fd0c1e1cdc273886d0c661e8401982930a1216cc29a40179332193c141801c801b002404988348013266400280030542266400689a7002e268449f89a5000a002401489a3065a13bc12c87250e2d00460088998802f024c18182e28023190c298801c801b18c4006831d07c900364d389990012024c3898003000a00344d080e71a5212a466d8d67018217945e48bb503a2137432881150d1a33bc2658b45005224cc05c85a70b5a004469f80170f76115c2e088f500421c9c01588150de6074c1798c050bc1005e0018005134e00244cc80c101261c4c3a1800d1342268c0088d3f095233bc66d8bc9176a074426e8651022a1a345a289330172169c2d680e7127e34a46b385e50996215c00b87270056205437981d305e630142f040118d6a1c1c024400d812604ac09685dc801300140018999054226644d389a5134600240068011010e268449f80050ce61b22008c32d102e000c04389a1063a001404983290a9a083418689a1127e19cc3a884bb059e16ec2e088550f421404273818b027e21f42ae86d702be1edc217400d9ace31240018bc9176a266426e8007131e33bc4d189a5065a002440b8cdb117a12a41998dbb03a2194408a82390ad62d14499800d0126098c372400d980a047c3a78da900310026049863100120c741764009800626645a2800d1ace31245e48bb509ba001c4c78cef134a268c0048cdb117a12a41998dbb03a2194408a82390ad600443a78da9003100465e48bb5126631240e8899909ba1944602811e801b04ac09680930bb900263188382800f0744328868d180a10c2002c005000e04644d1837e800f001c4ce81471345001e4ce80070062268a003c003001226641be8005000e149433d85e5133a05d4049804d08ce056c00687d3134500364d0893f0102139c35f8519016210fc47784bb0abe04a401c4009933a00140ba80090232024c0e481c303c207544d2834104e6010c4d181890e560c4a004c99d001200c44d14009800a26744d2817506820d9c0068009134a268c01d83070009003625d8999000e1d2400485e5133a00144d2843b068205d4049855f04e61d644d1800d04e62664001809305c6268c03089a5087605d44d080bf0102157c3a484bb019600a43ac81130e3a17941a0812d025606b400885e3003e06bc06a805b04d2086c1ac401f933216cc14d82430c4a1b5c08e82ae802312ec3a480810cf61c742f2883102b615d426684e708ca125c081400d8f460ca41a980f5055d0026002899d134a09b44d14005800a267401889a2800b001c4d3899d0126000c00f89a1127e004400681c90232001418e827109e612ec39a83e502c600dc13b88830a221bb437c870504f60a5c27388450cfe03943028661027500160128db9001a046400389a70cf6007c4d08011006a000c0168d3f127e34a45e48093168a268c1e48da9007a2edc4998b45016a269c243815110621d246b388ef0766001413b882105da1e843158022800b33bc2548cdb179207b40fe85a70b5a269c00484bb0e9223bc1ca87d50e0a25a44a5885112fe09ec45288b50cb6372c1578727111e001427f88150ce2052a01ec00309761d2449f85e50e3a00a413d82970c0a2112012c00d0232268c1e487a2801b001c4d3801f1342004401a802d1a7e24fc694800313322ed4033837d1b5200342f288ef134e00a44bf87bb116222e41d7400d801a12ec1be85e51342121c477893f0cf61d240148831052e1eec35f84e709ea) (ReplayFast.packedGroup 1 0x99b0002001c00187b1134d000e001800702d2268400480050ce6255c3da852b127e1ec427c4003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4100400a00000008000a000000004000800088004000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4100400a00000008000a000000004000800088004000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4100400a00000008000a000000004000800088004000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 74, 87, 91, 107, 122, 157, 159, 175, 205, 207, 218, 228, 234] 0x4100400a00000008000a000000004000800088004000810000000000000 hsat ?_ (by rfl)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j10.mp hpred)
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
