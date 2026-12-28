import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15787e)) (leaf 0x1e22c457831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be35c6789f)) (.fork (leaf 0x2022043e871) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba3344684d)) (.fork (leaf 0xd618c2582b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c32863) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1da39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c234467891)) (.fork (leaf 0x1de1bc35867) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16629c51883) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x19e31c61847)) (.fork (leaf 0x1d21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422644a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a839) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1141b3)) (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f891) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e23a472869)) (.fork (leaf 0x115195) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee35c63857)) (.fork (leaf 0xf21dc33857) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2bc4780f) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61d439853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ba2744681d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021f43d875) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 24 1 3 (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b9)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642b819) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023846e8a1)) (.fork (leaf 0x14622c41803) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de33c658c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc34867) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ea1d439865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e2444788b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c43786d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b232463889)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x114a27)) (.fork (leaf 0x1422744a81d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x20230440841)) (.fork (leaf 0x1de2fc578a7) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da39471865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b42682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca35462845)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x10d197) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33857) (leaf 0x105603262))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2b45288d) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1a432845) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16228448889) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61dc39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x7506a)) (.fork (leaf 0x15229c52889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61b43584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4b88f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021fc3785f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56831) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18ff1862e)) (leaf 0x1e22c456891)) (.fork (leaf 0xc21642b819) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x116a2b)) (.fork (leaf 0x20220438861) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a233c6588f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023045e8b1)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16a2744a893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe61ac32863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xf21a433849) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2c45782f) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 63 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x16a2cc4a835)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ce19c23827) (leaf 0xced96242))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239454869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xea19431845) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a224447889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1b43584b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021f43a83d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc568a9) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x63e)) (leaf 0x1e62ec59893)) (.fork (leaf 0x104159) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f899) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0x130830))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15e27c4788b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1021c434831) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d232462889)) (.fork (leaf 0xf21a432829) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(finish h)⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842e821) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2744688b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1a233c66891)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110a1f)) (.fork (leaf 0x1141a1) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea1941a825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ca1b432825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee39c53867)) (.fork (leaf 0x12e25449883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2402803004003004)) (.fork (leaf 0x1622a452889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3446684d)) (.fork (leaf 0xf61bc3584b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e25c4781f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043f879) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c457891) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18bf102ae)) (leaf 0x1622b454831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a233c658c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x118a2f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2644a893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xce19431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744680d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e234467851)) (.fork (leaf 0xfe1bc3582f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x101147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1662ac51883) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21a433829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1101d9)) (.fork (leaf 0x1021e434839) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2c45788f) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(conC h 11 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722d459835)) (.fork (leaf 0xc217c2781f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x104131) (leaf 0x1e639471863)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844f821) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2644b893) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2f4588ad) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61cc35863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc31853) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021f43d83d) (leaf 0x134838))) (.fork (.fork (leaf 0x101153) (leaf 0x20238440861)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bd)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b21642b819) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x820c416811) (leaf 0x2023846c8a1)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1a433827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2644a815) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21d432835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc5582b) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac33863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19e27c4888f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c437851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1a232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1422744681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe15c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1722d44c839)) (.fork (leaf 0x1021842f851) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2444688b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc3584f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x340380600a113826048020) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3946686d)) (.fork (leaf 0x114197) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1a432825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a22c448889) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1722a453889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc35863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b5)) (leaf 0x1762d4598a3)) (.fork (leaf 0xf21642b849) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8d9)) (.fork (leaf 0x20220430841) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be344678c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x202304588a1)) (.fork (leaf 0xee1bc34867) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619431823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2444788b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x19231c62889)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1722d41c835)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2d452835)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d239471865)) (.fork (leaf 0x19623c45883) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x10c145) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122814))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2c45682d) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xea1b434865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16224446889) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x72064)) (.fork (leaf 0x1131a7) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac3184b) (leaf 0x12689c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56891) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3642e85b0b416628849032)) (.fork (leaf 0xc21742681d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce394718a3)) (.fork (leaf 0x15224444809) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4c821) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1d239c64869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21dc39857) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2b45588d) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3a473867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc3a873) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a432849) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2544681d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x104a07) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842c821) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629451883) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1131ed)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0x106a0b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xde19c17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ca19422825) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722c454889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xde1ac2582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be27c4b81f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x2022043f861) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c457891) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1578fe)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2022043e841) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c234467851)) (.fork (leaf 0xfe1bc3584f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c629c51883) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21a433849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644a889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021e434859) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1161b3)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c48821) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c23827) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2644b893) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf21dc2b837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2c45688d) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac31823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c71867)) (.fork (leaf 0x12223c46889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x87)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x19e334658c3)) (.fork (leaf 0x104169) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43d85d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 24 1 4 (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bb)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c6388f)) (.fork (leaf 0xe21b435865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433847) (leaf 0x120890))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619431823) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15e27c4888f) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c437869) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e470881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d232463889)) (.fork (leaf 0xe21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1722d454839)) (.fork (leaf 0x1021842f859) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ea39471865)) (.fork (leaf 0x15a2444688b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc35867) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227448821) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394668ad)) (.fork (leaf 0x110197) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219422825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c53867)) (.fork (leaf 0x1a228448889) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61dc39853) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x79072)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3346584d)) (.fork (leaf 0xf61b43582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2844f897) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3783f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x2023f44087d)) (.fork (leaf 0x1822c4578a9) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b3)) (leaf 0x1622b448831)) (.fork (leaf 0x1b21842c857) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023846f8dd)) (.fork (leaf 0x20220438841) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1a233c6584f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023045e8a1)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619431843) (leaf 0x11b806))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11318d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1151c7)) (.fork (leaf 0xf21a433829) (leaf 0x124818))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2bc558a7) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17a2e45a835)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1d2394718c5)) (.fork (leaf 0x15623c45883) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0x129822))) (.fork (.fork (leaf 0x107145) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844e899) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc33857) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622b44682d) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca19431845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce38c53867)) (.fork (leaf 0x14224446889) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e636c69893)) (.fork (leaf 0xf61dc39853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5d03a)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b63346588b)) (.fork (leaf 0xde1b43582b) (leaf 0x12681c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619268))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c4578ad) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0x105159) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f899) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1dc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee35c69897)) (.fork (leaf 0xf21dc39867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2b45582d) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x20238460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x102a03) (leaf 0x10d613424))) (.fork (.fork (leaf 0x104151) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(bitC h 43 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842c851) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1da3a472865)) (.fork (leaf 0x13a2344580d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc35867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14e29451883) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433865) (leaf 0x123816))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1ca1d432845) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce31c53867)) (.fork (leaf 0x16625449883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a452889) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1a23344684d)) (.fork (leaf 0xf61bc3582b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043f871) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c457831) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18c7112ae)) (leaf 0x1822c456891)) (.fork (leaf 0xc21642b849) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2022043c861) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de344678cb)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023045f8bd)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2644a893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xce19431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x109147) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c62cc51883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21c434867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722844c889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021e42c839) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16a2cc52895)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1e639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f821) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce1bc33827) (leaf 0xce595242))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39857) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c45682d) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xd219431845) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x19e3346588b)) (.fork (leaf 0xf61bc3686b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021f43a86d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xd219c32863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bf)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x202384688a1)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1a631c61883)) (.fork (leaf 0xee1bc33863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1d432835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde14427847) (leaf 0xda1341680d)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31843) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a473867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b635469893)) (.fork (leaf 0x1021c436851) (leaf 0x12c828))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b232462889)) (.fork (leaf 0xf21a432849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ba2f45089d) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1021842e859) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2744688b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21bc3582f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10ea1b)) (.fork (leaf 0x10e1a1) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3945686d)) (.fork (leaf 0x117197) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xee19c2b837) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee39c63867)) (.fork (leaf 0x340580a012223846010) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61ec39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22a453889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1da3446688d)) (.fork (leaf 0xde1ac3182b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043f87d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc54831) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b7)) (leaf 0x1762d459893)) (.fork (leaf 0x1b21642b849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be3446788f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1a433827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa25449815) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3646b857)) (.fork (leaf 0xea1cc32835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c61ac32863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e2444788b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae35469893)) (.fork (leaf 0x108a0f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a88d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da394718c5)) (.fork (leaf 0x1962ac45883) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1181f7)) (.fork (leaf 0x1822844e891) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x122894))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc2b837) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1422741081d)) (.fork (leaf 0x17a2b45282d) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xda1a432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1a224446889) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xee1cc31853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x73066)) (.fork (leaf 0x1161a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1ac3182b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(filled h 50 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10f1b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ce39471863)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e31c4784f)) (.fork (leaf 0x1da1b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f891) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc33847) (leaf 0x121812))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c54869)) (.fork (leaf 0x114195) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be35c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x85)) (.fork (leaf 0x1131a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2744a81d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x10a17b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 24 1 1 (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4561234))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3382f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15629c51883) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ce33c638c3)) (.fork (leaf 0xd219c32829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b22644b889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a859) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xee19c1b827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a625c49883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3746a895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22c454889) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3746684d)) (.fork (leaf 0xf61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043f841) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc48831) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe761818e4687330c0c72243878606390a1c2c3031c810af615e8d6287030af46b0437d857a357a1bcc2bd1ab90dd615e8d5a85c30b846aa437385c2354a1b8c2e11aa10dbe1708d4e86db0b846a642e385c634da1b5c2e31a690d6e1718d3286b30b8c698435785c634ba1aac00b1a4d0bee17d8cd486a70bec669435185f633421a7c2fb199d04ae0958cb485cf0b9c652434d85ce328a174c2e9192d0b461748c94858b321c16282d118f10d2e1628c7486932d8c464434796c61daa1a2cb630d5d0d0e5af869c866b2d7c324432596ba0c92191c32311622db2195c9cb1842273a18ccb0f0d2e20ba18bcb6f164e231453e431586be143a189c961062327cc4e4430f8fca2ff43f1430d8eca1f8a185c71f0e422dfa183c2690d1a255c34143059cb6231c72e43039c7a000471f4301871600cc1c942ff96d21ef45fb87ba85ef32b434c8cae85c734ac13a8d2c85c335246a581858ed206145b742d99a722edc69d42cd9aca359c0d9c1b30f122da215ecd5704f63562150cd171a2a33ac5d78cec8017336400582db05f634441508cc519aa339400582fb025634441508d1319f233ec6758ced19c2334c17f8cc28543340465d8ba51979002e180830305f6335c16d8cc905ee32e41738cab05c60af416682d905c20a840059017202a30ea005c00b18910a861508c5685c30b8463042d985b231ba166c2cd18fd0af615e8c8e85c70b8c64e430399b233a2180c2fb05b604ac67e8cff19d633b466c8ce519aa331c17fccb5195a2e7c65742c5858a318c12f8c64858b0b1463342fb999609dc66642db82560bdc65b412b85f60bfc16d82d1058a32246458c8318ee31e46398c670256319217fc2e919310bee1738ca685ef0bdc17482e319350bde1738ca885d332440018c9285cf327c1348ca085c70af416d8c8c857b0b3415e8c7c859b0b641668c6c85b30b8416c8c5e85c30b841719015202630e2171c00b188d0b861508c5485b70af41688c7a857b0b3415e8c6a859b0b641668c5c85b30b6416d9013202230da16dc00b18890b661508c5285a30af41628c68857b0b3415e8c5a859b0b341689011201e30d2168c00b18850b361508c50858b0af462c82c5059a40348058c30859b002c61f42c58542313215ec2bd058a403c8068c32858b002c62042bd989e0a865b08c4a80172d7461e400980122fd4005429d80122fcc005428180122fc4005427f80122fbc005427d80122f94005400780122f440054005800a2e3c003427b800a2e340034277800a2e2c0034003800a2e24003400180022e1c001427580022e14001426980022e0c001425f80022e04001425396c62d7c5bd424796c22d745bc424396be2d8c5bb424196ba2d845ba423f80162d6c004423b80162d5c004423980162d3c004423180162d34004422f80162d2c004422b80162d24004422980162d1c00442239682002a110cb3f00150836599800a84132cc4005420595aa002a100ca15001507fe509800a83fb284400541fb91be001a0fcc8dd000d07de46d800683eb236400341f391ae001a0f6c8d5000d07a6469800683cb234400341e1919e001a0eac8cd000d074e44c800283a3225400141cf9122000a0e6c88d0015072e3bf800683931dec00341c78eee001a0e2c773000d06be3a2800283571d0c00141a78e82000a0d1c73d0005067e39d8002833b1b2c003419b8d92001a0ccc6c7000d065e3628006832b1b0c00341938d82001a0c8c6bf000d063e35e8006831b1aec003418b8d72001a0c4c6810005061e33f800282ff19f400141798cf6000a0aac6790005054e33a800682a319cc003414f8ce2001a0a6c66f000d04de3368006826b19ac00341338cd2001a098c665000d04be3178002825b18b4001412b8c4e000a094c0070c4a001208ec0070c46001208dc0070c42001208cc0070c3e001208bc0070c3a001208ac0070c360012089c0030c320002088c0030c2e0002087c0030c2a0002086c0030c260002084c0030c220002082c0030c1e000207fc0090c1a002a07ec0090bfe002a07cc0090bfa002a07bc0090bf2002a073c0090bee002a072c5ed0011038e2e3800881c3170c00440df8aae002206ec5550011036e21e800881af10ec00440d5886a0022069c433001103461ad8004819f0d6400240cd86ae0012062c3550009030e1a9800481830d4400240bf869e0012057c34d000902ae1a5800481530d2400240a7862e0002052c3110001028e187800081430c34000409f8616000204ec3030011026e18080088133067c002408b833a0012041c19b000901ee0cc800480eb065c0024073832a0012038c193000901be0c8800480db063c002406b831a0012034c1550001019e0a9800080cb05440004063829e0002030c14d0001017e055800480bb02a4002405b814e001202cc0a50009015e051800480ab02840024051813e0012027c09d0009013604d800480970264002404980de0002023c06b000900e6034800480670194002402f80c60012016c061000900ae0178000805300b4000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x14e45be46819d5a0f0c757467f9dfa26c477f40c1871603041c6467d8ffe086c1298005048d19ee71182f11c4119e6756893b1d5d19d64db8b7e8ce72d940758ba901d119c64ef89d906be0e2a337c87b108519b642b88448cd723c44e44541959615045b74669867e12d21c7c39317260e3a286c53f0a0b14345ed85048ccf10144e74665935a26a45bf46638d2e1a6c330cb6501e62e4c07746518b6e0972327c26b04c918c65b581b105820ada178c87f05e22daa2ffcb6b058e155a257c1b10aad0d560b785a085c72da40b782cf03b10b865b684490a36120216dc4af16dd0b662a685fe82e3097c318416f82de05c45b442bd92ae254c121412b939a308c4e4400b85b2193c15e82e105ce351c171800b19b204ac6708355054233d2005c35505420b6c67c8d0f001634a2327c1b71ae10b666c28d830c9e35cc16c8d748c9f0b9c6a1837307020dae0db8d6e85cf0dac32783511a1e0b9c16d8cfa8c9f34941a88d0b1a02348c68b8bb11a290d461738cf719b20ba61628cdc85cf0b140958ce2858b0d44327865105ce0ba432482c48ca30b34659464f8c563302324cc810cc2320a323ce2f000e38c2321ce69000a39aa31cce7711e239e2298cf37140e3ce21a9c53106a62db47d68ab71f5d14c65b48fad0a623eba1a9cfad0a3e3eba17dcff9053a3fea17bd0010012400a16dc12b19ce0bec31582db198904ae1a982f7059a04aa17bc62b19850b3665682f716ca020465741b79aca06dc6b282cd16d61e3c6b341b796d2359c0db8b70860b39741828b6f0682396a31ac26f049a01fc317c9dd16c918b6239824311da2722149cde50526379a315ccbb012e32f2314c2530c4f09dc123436986720da418d462592aa17c2311c7650fc118865b681f903da292230fcb6d115a293c0f481f9124d18763b78a091195186e0c2809704b918663ef81c502a6094a30bcb6d1496305c52646158322066c38141c58fb607143ef461387ae0f3412346118a620c02307c5b70c1618362dc808d048d182e0bd85be8c133bf44df8efe8c0f1f6c3ef8185038a0d1a18acb710a7a0c52302cb0d16d9180e43d87008c0306141d3876716de17fe19f84aa8bfb2da40d8852503b517ee3dc8b68836706cc3c78b6a8bf3211c5b545f78e0a17142f9c71104a5178e135826d04e2091c1e485e316f901ee1c9830116da122424080cf00f517c65848a1915f901ee03d82468bdf218c1698b688bdb2c245b645e98a2a14845be45e78dd62d9207ac11f048e00f407a45e5830209722f1c51507960e4a2f0cb6d0a3a112c24044bf897a12fc12345df816a02dc12045d988c6118412045c9915e27644aa8b091305171e4c38c1713111716382818d0e01170e1d1838c8b83291c5b645bf84da09922dcc25d04c601bc2d9c26f048d16c616182d7108916a67c68a931f1d16964dd89c104a516861258b9d049d147e28f8b708b3f2dc42868bdd0a0d05a65b684bf02d2121a2cec9ed13f22dfa2c9c5af0b090eae1d585068b2325ac4e442839bca0a0c6f3447392d611ca2c3c5d716d6217c3c2887f108d160e47482428aff25a42bf45819fbe16ec7f0457f91d2272a2b5cb6b10be15aa2becfd716223f621dcc53d077115ee3f18bfb0fc115ce5b7853d0a1515be42f88448ad72dac3c2887b108d154e4fe85528acb367c6d945619bca09cc6f3455d8f0610ca1dcc33f0771156e5b58785109915665b884550a7a153a0d1c1790346090a2abc2b316d515563c5874f0e91154e4418b448aa32dc42828be90a11153e2828b708a933f0413f8fc28a5f1d94129452b91ca2742291cf8d1f1e2a7454f82528a33094c454898a8a2f3b4477245139e8a09f47a344ff9fc613fa280c8b904a512a62548fec89ff12a47f544f7951a2a2c5bf443d8f061d9c21e44f196462c745bf44ef95062dba276c70717f61c22274cb2311022d12271cb6f14fe30bc54144e18eaa094a26cc44916d9135e406874889a72da43f4874b0f7d132e3c288750fd61f8a264c7eb0fde2dfa262cf8d09823e3a261cacf0a0912de4978bfd125912a67f382811fd1129e29e8b6e8943197c25044a59032205c121449f92ce127a250c87b0e01127e4b2824289331f6c60587dc892f231c5b7449596d21edc60587b489272c7c5928b7e892322f449242799bca09e46f3448b915e2c2452342b185622daa241c4b117b212ca23cc87b108d11ce4b4824288e30a042e4417182e21d6c5b6446f85722daa236c4410a150d861b0835d048111965b68481091201ec25e824687db0d941f644438a7e15043ed443d84ea204c3a687488877204c21ccb0f15e910de401880707ed10d65b582c3056910ce3b387da886300245628b23168910be4948c19125910b65138a29048510ae49c893304a51096221858488471ba45b2440d93d627d45bf43f793560fda202c9db13ae2dfa200c1f3130e0fde4d7825287eb1bb45b243f18fbe0fac5b784550a82143a1f6c3630481023e2d6808f04b90fae3f28c090fbd0fa622a8b6f089211945b68b19078d047e08f8121048d0f9e2d7809304b90f865e6882e878f22b41e2ca8f14910ed64a5894f04850ec61ef83dd04810eb61338bbf04c50eae2278a2516d907ce4c181f3130d0e9e3b385ad16dd0c464a48310874b25244e743a387760f04123439fa0124062181c3031c91) (ReplayFast.packedGroup 6 0x19246da437586da0dd46d0436d836e0db46c641b786ae06dc6bd41bf83762dac0d481bf0cda2da2018c00f001a097c029836100610f5e1eb893f128e0f3431445dd8fee084c33e45db96d61e4c43d884289af1e4450e82750ece1d4426b455584ea288c40b85548b7b2b44325454995a21db220dcad115790bf659c89c4818f0bf406344198b7a106a1edc5dd08310e7e2ee83da844b177411243278bb60c9a162c2c50eed0b461628d0705a2152468e4357858a0d5c1cf8d088afb19142be435386a61dca3e0c6450ee51efe7c48f9c8f7b3e2c7cd47bb9f123e6a3dccf611eed1ede7b08f748f6b3c8c1ce47b19df23c423d7cefb1e1d1eb677c8f0e8f533b4477347a59d523afa3d1ceab1d7d1e3e7558ec08f130df474a43039c1a0c0a3c0ce0f06051dfe6f08df68efb378c6fc477b9b763732005c00b1b591de60058daa8eef341c1ab42c58eee0b1466f477799b633ca17bcff105ed0e067f782f686e73fc47fa436b9fde3fd2173c2e71b290d2e1738d9280170b9c0058d9685d30d2c6be42e78eee0dac1c0837305d20b9c6a24777869636023bac34b1afd0bde7f982f689533f94254457d9faa15f23b9cfd30af91a867e886a08ee33f3c35043539f560d4a322cfa906a518ae7d286448a633e84315439d9e6a0e721cccf330731144e79885130a623cfa289c5131e991dbe775876b9dae1da676387639d6219ee74d8643860a3a1a1bece5906f90de672b837886e339541b846399ca20dba182c3850c72190c72783051cbd190e3218e6c8c7318e473d43039c3e0c0a1acce1d06b10d3e70d834e8c8f385c1a643858ebe0e143238e150cf63892323c6471c651d7e6ff875d9bd21d6e6e987539b7e1d266d886499b3a0dd66c4836d836e35da1abcd1b05a106de2a481b706ea0db469e8d1906ad06de0db8d688a9334141cfccdb19dd0b3663982cc85f731c416642f7873e0bdc17d8ffe85ef0bdc803439f873e152417d8ffc8a930bdc80243538a923efc1a98fb48a9315247e446458c8a3ef41a98fb28c8b15247e3462b8c563eec1a98fb08c5715247e2439d873a14c47a1439d8a263d421ccc3990a623d021ccc5131e9d0e1e1c385311e790e1e2898f4a86fb0df41c383051ccd0e1e3218e7486fb18e4741437986f20df41828e6486fb190c73943798c723a021b8c37106f20c1473143798c8639c21b8c6391cfd0dbe1b78371060a39821b8c6431cdd0dbe31c8e7c86070c0c1b7867b1c590dbe3238e3a86b30e741ac867b1c550d663238e38869f0e641a7867b1c510d3e3238e36869b0e1c1a6867b1c4d0d363238e3486970d2c1be82e91a820dc21a5c1b71ad90b46168837906de0d6469f42d1836e35aa166c34f0c560b341a682d10696192222dc64500862d92227c45b16de113c50f8b6c8ceb3edc2a08fb88c3b288c3a888130dc1178e79489df1e4d0d2613785e2868f061453d8341068e18741a441cd90f21c140e687dc82af09d40dc817d02ad182677e8eff0c1219d23a3c00111da22fc44d474596d606c42ff468384d21a1c341468f84d21a3c34146238fd2188a03bc26900fa01da3a1cb6b10f6210a3a0cb6f0b5619a21b4c00106d11cfe4218b6a8bdb0c8c18f85ed13091cf6134809300ed16fe13480768aa705dc2df431b80020c7c222831a801300242a944e9801213a239dc00916890d9e1b3831285732dac16182b88dcf2c2c5108af48a0b14145b843f5901e0c1a0eecb650dce30041fa41db96d2076c5d981dc8e6f220c0048acd140a2d1221eca2908791cce4238b6a815b09dc05644ab89562dba398c007111d1cbe3df8b688e5b000444d472b84fe2b6a394ca4916d91c865438b6e8e2b2a045b74713800a2382386ca7d16dd17ae5428b6e853b0a742f540ef81de2d92372c6e516c91bfe4248b6a8dfb21145b5443193f210c237cc00106350d1604b83448cef000c33b448189022db237bc27502ad10fe13e843e8deb09ec3c046f184d201da074c0e916c903ce0798b6481d703ac5b240ed81da2d92078c0f116c91bbe12f8030891312245b6447f88fe2db2242c48516d9121e2438b6c8ddb12b45b744b5896a2dba259c4b316dd12c62588b6e834309ec0d046eb83b62da20ebc1d716d11ba60ee8b6883bf077c5b445078a0e2dc2285c50b16e114262848b708dc706141a346e184ea1d22184c0070611143e2878b708dbf292c5b646dd949a2db2367c7bb16d11b363da8b688d971ef45b446c98f6e2da2363ca4f16d91b1614e8b3c8d8729145b642b5856a2daa15bc2b716d51b0613486828beb211c5b5435b90862daa1a8c0090be90ba61ad83511a3e348468b8d1505420ba41a88d1f1a2a345c38b42e996ca049c6808d0719e23364174435186a21b04361835119b20ba46798cdb069e18ac166834d05a219241a58c71172a31ca361c35119da33c466c82e88d8333ac6788cd905d11afe17682ba8d7b2dac4228c0f109107660ec8b688d77277419546b996de16dc5b7818305b11ade4e48c1f139d1ace5b8866b0a151ac66cc87f11b35122e2458b6c8d5f1134120430d8fd20c32356c3eb038a1fb412946ab936a26f45bf46a58072091a324c649190915f62be8fdc8d4315f47ed435186a23432166c2cd196118ae3158cbe8d3b00fc023838c8d3709bc13682470642178c1c94689849a2ee412845398a96))) (q (ReplayFast.packedGroup 6 0xb341ba436d88b60b341b6435788b60b341ab42a188b60b34150477b80161dea3e0c2fb0f810d4e17d83528c570bec31547b98cea1ee23dbc6750f6d0e662f18398873b178c792839c93f319d47ae49f58cea3d7a4f6c1810ded0ae65b582ed057127ae4b589c893d30cf41fc402f83b200bc0ef466f8cde2daa4f3c44116dd27960d98b6903622dc24f1c1c1038609024f0c50b178e143a4e2c5611be520d608c86530bed20ce41a883304a526f65b78253101222e427749b192ce10fc5be449796d20b1c0d881d886830d0424b40ef81e22e4407749ad930a304c4c3495b92b625741214409881226ae06182468bf72da43978c070bf5075e5b48041059e075a4d4cead07ae3aba4d1cb710a8e06f42a7490d93ba24324cfc0371059267632f8ac9124910461788262881310242088b7c93370f0401e83908e2f345c38b8d14932705bc3ac8250931f21ec3f2497f9432202436e47798f961de4121497b96d606ec17582b692f322b412949779f1a24747c7497596d60bb405982b492e70b3422d836d0d6215924b8c525036225be2838beb0a1125b64ef89d092cf0ef41df8b7c8d330c8c34c898292c702044c1495f91d625464ec89ca8c9b2d940768b9d01e118ce326863302e1253e5b885250352142a4a5c07f04de09424a1c16d008214b40f1494185d611ba49dca9309a22dba3bccb6d161222942e0400b88b61de44a08d87127a24ec00549418696002a49ec20b1ae519d65b88f53089e3d5222dcd3902de34ea17dc67516e10b3649e82cd08b60bea49ecb6905f60114166493b85d20b9a49cc1b1126f14f428849358cb218f201acb65016e0b1c01a80ea92671ac46ba492f96de0cfc496c53d0955247e0b681d8830f061c38042d985b22dba48ecaa9154e094a489c65902e1049e68b81271a29228e45185c0921f1c1c0988700921b1a5c4c149099802262a481c1f703da261228fc51f16d90cee19d86f892031fa43b287dc810f12fc2414079810e01e238dc71b0e322dfa47dcb7103621474283408b8116091a47cc541125123de2d68584917b2dac17588bc913b1fa412942d18fd61f7a162c89d0e590a8616282a105a123d67468ea0900b36644028d9a863321ac18c48f39f1a2aa47c7402d81de00b4075420b9b32082c6cd48e99dfa105477f48e796de0b6c5eb84b291c73db47c048e19b321ffc6cd48df918e100a46ec58f0b09169677e85a51dfd062e0c8818b130d236e0b68486832f262c0cb898291b30cf425548d79b321fdc6cd470389761c0a46ac11f01d91d2e3a586e091a7345c68a88d1827a050c12348cf8dc2090a466c1b316d1232e77a8f0a80f301e437848c99e163c7a460ce4b0646393245ec1bb056122ee29e850e826f1b2409b86ca8e0712e45be41338266054438148b38f061e1c12148b19b8a37623fcc7f916e122ae34686c091532dc429f8898839317040e486c68a3310041fb86930a31229e5b881b1113f2dc428e859e912f225c5b8489b8d521b0244ccb710376153a44bc1bb0a8e153a15fcb6b057e0b7c15a487f90be21fa302c31f048116662cc86048d231a4c3484895928a250c5bf489396da14945b48759156e1b722adc8570ab522462a08508911f016c02b80f0911b229c3a3488b8a4a01041c5488984c22eec1314887848621340b8488590ae21fe3c2884e80772d9401d814301d903ee04b80fb0e0121c62a0853d124905160a3814516f921be3ca81b106b521961ad8c0d0dfd21565b4852502da21540da81d890ab2da4292816d063e21240ec417784da05dc3fe484d8f261e44121484b8f2a141a424c1ad0481211e04b80950e011b7e5b68b7f09ee2ab436f4845913e22cc396484395861fbc3ef483d85d60aea30cc9251252078430c48318f1a1e2c121463d8c7a05c2222c447088a0902417c2f1012e1c02416c38d17a60e42415c26f011a0982414c68d16321a42308c3010c22209655b8b688d2322bc3e1442396ca2774348870f10be108a411c6dd03ea17023fdca1b0ff5208616a8b7c903716bc2dd8af290132a3c54882528d071a8c341456f837606a45b481b30add201e227844108aa2db45858af490071a645b2480185e20bac37f47fd84ca2e9c13347fb914a1d1a3fcc507178a143a357c44b0d5d1fd643b88530e651fce04b86a907f91f6619e86f888bf0bc4175835a85bb0b1c16e86fe88bb05f437b420788be117412041d796d214b40b681d717820762101c203040e091a3ebc87710a6213a3e7c8fd11fe17022dfc09300fa16fa3e6cb69059e057c0ec43ab94320eac28d8b6c8f97288451182428f8f288445e872c8f8b277c4ec89dd16ca1494020838c8f8727644c147778a360d7c285477396de16dc0c084aa8edf3da47be43879eb23cb41c3476d9e063c5a3b5ced91de51da676c8eec8ec73acc764475f860a3a723aece891d39191e7448ea28c73191c31c475b9bd638023a9cdeb1c0d18a63148dd48e9337046ea467d9b82376a1bac3751b6506de0db8d908cf735e46c8466d836e362a325cd791b15190e1c2876f1e090e161c2876b1ddd0e161c287691db50e161b787631d950dbe1a6867b1d690d3618286431d3d0c16182834d06de0e147294305860a3a2a1a6c649069a1d7c70c46498c8a1d7470146458c8a1d6c6f646458c521d4c6eb46298c521d246e1462986ea) (q (ReplayFast.packedGroup 6 0x2dbc56484e3118a231c1fc8a0701a627245be88f107a60e3206bc0c70bae15d42b180e1025a172c2e880d709e61bdc50f81730b42091c071803d01be0e2206bc0d70a060c045228a6f048d035e37b8173048e00f452283890b4209ac06b83d306590fbe35d8b6487b72dac0d68b6910be1af21c8cb6d16122864541432d81c62df206fc26b01bd031e2eb856301c204b44aa85d1018e287c2d080e304d6101c2f4412d96d206b402085250f9903862eb80e116d6219443d40e182be2da2063ca6311e227244fd40af90be057c5b4404592aa0cac2eb8a7b015e2bbc2b685750ac62b7c022816516da031c05785d716d62bbc432887a818f2da429280c701862dac4ec89dd16ca277c0308a19065a21940ad8247007a038427c838d00721af40968908865b057c5b440c793b215d42b185d714f602bc56f8aef008a0cb41c880af143215b42ba85630bae29ec56f8aef008a01845b58865150a13e406384aa8723057c5b4432d82ca2db2070c4ab018f0fbc5264045808a031c0d9866e818f01144aa8b6b0dee27b45b78c2b16da146c240848701860c8c0388a9f153a091c0018253138226142be869301021a1c5b28249106216c2022cb6b16d206b437b804505a61af2022c0c701c22da4292831703b22d940228390818f2554124824f010201bc1968a2b13062774063439190b21a5c37240e193ba0c5c5b240c7862e2d92057c39112aa02bc47887b4815f175c5b585cb0ba2158c2ba80af00c2019c4f68b6f07b6277c4ee89d913b6275c5b280e100c2061453d89550bae2dac2b1856d0aee204457584a50b42096406340e190ca05cc52285a101c2038c06680d7048e0f4c1358b7c81c321f443a84f701c22db21edc95506550e464aa8227065502060408802865b2da45b6851d005e26ac240431796d2149453e422796d206b44ee8b65008214943e64205923a000c123412d845a218a070c51b01a320b401e869a818f2dbc564831711de1c344e488c7140e0fe2057c0c70bae15d405786f7148a13cc2e585d10ac6277c4ee89d916ca168453180e30b0e09ac123803d071a035c1e98b7c818f255419540af815e29ec4aa85d716d615b40638aeb1646219443b832b13b6275c27b816516d9031e4aa8b6b02ca057c0ad8b6d16122bfc40c84a5106225544af8b6d151a2a2c0b78b6b01a225545b68a8d1516000c40480c70655034612380c3019a0cac4ef89dd07260e445b2882500861b2441b885308621012063c9df13ba2d9401e80c7149608b41138672818f25545b587f5080a27f444089c9025a171205ec811161e2bfa057c5630aea15b45b78a6916de25542eb85630aea15b405e8323115e2a1437b84f309f612ac25980af09a2091c18089df065502f64aa85f90656056c0b7806316122dbc5b580bd138226ec4df8165081e17041238825040a000c28582530a8214fc0e581c709961e14202887d061d02f64ec89dd16ca277c5848955002e003c0098985010202f40b780d101c211d412385c1007a2094308838d064a035c1ed8328817b12cc16d84e7015e091c01e8301071a11f41928039065a193407480c714ae02f22fccb0916de25545b586f709f606cc25584b3148a02bc2688aa1154a091c001891d138215f44c5898516ca1a5451e85f5150e2dac43e85f8950f21d42024a6996da130425984fb09ce05945344a8592aa175c2e585d10aea15b40ad8a85095612cc05780e115422a94123832b16d6277c4ee89db06022d9401e838901be001c202859d159a21f439d8aeb10c92a16273832b0d76277c5b2830114c6091a1edc3db082d161e2b1856d04da29bc132858716c92a0e3948c070d8d2a065228b6894ff000c207824694fb01040ec4a7b91da25544e489fa94e700f42e1c35f0b8529be0ad826d0b4126265b68989064605942404a6b82ca0922534c6f7091e121a533c00304a5298e06180cd071d295e1138a4a94a32c2c57f4313862627cc527c8ef0c592936178825c949709945d0826094930b3c1244a478366142a522cb6b1022215c35e4a3d85ae092251dc03d0719218e431885f01d200f45b240df81ae037c5be4a3995920c5a51acb6b15e211cc3c686fc94672dac517c78508f1289601e824691472db412187cb1145287e5b5881110ae1af250dcb271435287650c8b2715fd285e5b485ef142d286e4f68b6e942f057c0174a1582de1ba2509c85710ba1baa24fcb27093e2bfa508ce991d6e3ae433c8e850eb90b46075805501d9086e43c82d0842736646cd82130436091a2f9c70f0be5283e0ec80730dd52096292882480eb092403a824c824b197c3824123824604945be417582b605d437b4a0d90f62212505cab706be1422504c2f105da1c1a501c5d715e9049e1508357024e3402484c2f104c90e261c48bdb07211ed64fd89c88ceb09ec129457d9212261217dc2fb0af9178e2f187b4870f19d42f183868a630bec29845138bc6144a3bac45b0ee918e64608638860b116c46082cd060a3a8a1b8c8c106e1191622d82cd0c8a381a1bcc8c106f11e2646087888697116c1a542e988b60ba20dbc2cd08b606da173c45b05cd0d3622d88c1059a0d323afc2cd08b623043af462988b60b343144385859a230422d838486df0b3422d88c106de3b22336c2cd08b619b2324c45b059a19224ffc2cd08b61914700437588b6) (ReplayFast.packedGroup 6 0x272a1f7c5b70bc90e560af81e285c30b5c161821988f22daa10acde51066379a0e9cb69058e1baa077ca4f1391035e209847081a3146c2e1406f8a360342019c033007203a2031c21504322df2022c5750ac617442e585d7008a018c03780d701dd058e26084dd16de091c54e8a66820710745be40ef92aa2db428d8b6b01de20442fc839502ca0b8424385a10642135426d826b048e2df401e841d079e050421f838d140e19aa077c95516da146c5b580ef02ca2db2077c2e1090e0c8426084df048e2dbc0018a9d152e2a7c54d82530d7a103451e8081173a0fbc432886110a621f435584051311035e13a85d701ae2bc42ed847281af15b42eb806f03a6058c0778b6b04ea035c17889fb0c5a206423a40ef81ae018412e80970656277c13a8b6b13f618b440c86c10e86020435e865f10f6303430180fb16d2040c07743db81820f6a23ac86502be2da21edc69d048d0cb64f784f6844f27d47b8416380de0f6c03180450bae172c2e885770ac615d42b6847515de2bac578849f16d620442d0826b04e217e40b1806709e6140c27d8227099e2dac19644cf96de12cc26380c716fa091c20e83cf1475127e5b482cf07dd11d65b586bd0bde0fbc432887a82c72dac3c288110b42206413a86f713da09645b78a8b151a058c2fa887510fa199c503831307fd058e41b885310c2058c3338ac70e75058e5038162881b215c42e83ef96d206b418b43db92aa2764195439595e227641a4c57f139623ac252406f8aea158c0318b650bae01bc57886ba865b223406b84a4815f24744048b6f0302239a037c0af16da05940578b6b16ca0f6c03786bc8443151c3bb406f8dee2db442c886710be093c5b4806f0a3a121c50b84dd048d074e4aa89dd065502be5b289dd0d7a2d940578b6b07b61bdc13a885910ce217c124808103020cac5b78473151e2a442f98b6916ca179c31d852503b1058e20683fe815f02bc5b2416196de14fc25540af96d602bc35d8275146a057c5b4412f96de14fc25940c7899e2a4c5b740638bae2dac2b18575018e2bbc0318b65025e02bc35e412f96ca2bbc5768adf04ea05845b582e1064624344ee86991396260c12481d30d1617bc121812f0df905861ed8a1913da2dba0acc16f0d85018e0638aef15da2b7c2eb857502c2018c35e816502de058c5b481590a4a010416986eb044213e419589df0692011c34e839506460cb21a4c247018223f4196416182c2031c57680d6865b23fc36142218a1623c43da416396d61e143a14161818e175c5b581610f2a2bbc3a14161818e01142eb85630aea15b42bb86f7030a2bbc5768b6b02c227b45b78ac909c60d043f983f50d1e0fbc51e8a3282c310b44f68b6e818f031c5b28275065a11cc35d40d587fe2f541fe40c788ea0354063832302c22da40b280e0818f035434a80c708ea0cb402283ef04ea11cc2eb8b6b0b9617442b185750ada15dc0b18503036629142d08221094a073a110caff10ca1bf41108875147a0c8c04080e112c62614104858682c709d45b586f713da06145b78a45069216820b0c16102c61ca21f7cb69035a0b3c18b41cf91da1ed206ac0c708ea09d41968473008a175c5b585cb0ba2158c2ba856d0aee03540e7806108ea09d419684730bae2dac2b6816516da038445284a504862194178825d012e1b044be832a839f057c5b440d581aa29142d081cf044e1bdc4f6818516de0d2612c83ff1436127c38a83ef0949089e03385030d92277c19541cf84ea11cc4ec832a81ab09d423982270655031e23a8275065a11cc02285d716d6172c2e885630aea15b42bb8a070d6e27244e788f113be1a544458b690d36031c4458b69148a1684138826b039e00f4180838901aa17a20e7cb6b0f0a0d241c9851b01c2073c252866e818f01844458b6904ea05bc0b280c70dba2db40708611039e25f412384a504861b0405580cf15fe025c1fe8b2705b51b2637b84f307260c041a4469b8bae2dac2b185750bf205cc537885702b61bf40d986f68d2b175c23a85630aea0c8c34d8a6f02e61a5437b81ad15011a6e2eb8b6b04ea0cb423986b70646273c4ef89c911e211d434d86c9103218b2364c5d704ea0cb4239847515fe1adc19189cf13be2724478856301c2146c1908247007a0e341e983cf02ca1b242eb8b6b139e21944e488f10b9617441358b7d0502088c5b588750b0d1b2652285a08d372da40d680410a4a0304123869d0dd228540b087288d2b05640ae80e116d117e64088a6e88eb0cb42eb85cb0ba2158c2ba8ae315ba1a545878b0916da05942d085f916d609d42398b0f16122db40b285a11606219443e88750d3623c428189cb0dee27b4202818508ea2dba34dc587065517e65b481ad0a3a0b3c37b8487005e01bc2fc46958ac62c245b6816505c117e606282468b0f09ac13889df13b2101413f851b16fa1a6c1e780d088eb2b042f543ef9186237a196c95501ad04b64ef89ca81c32a0c5b640df96de1c84604871481af23bc3da40458bae2dac4aa8a7b008a129447787b4818f05940b78b6d0e521b741918825071d01164aa83ef12aa01144ec832a808b255402289df0655011606385d70ada15d42b180e1025a01142e585d10aee035c19180df0bae04b40d9866e81bf29144aa812d0dee05cc123803d13da2dbc1c8851b0b42038c0c2825904d6)))) (q (q (ReplayFast.packedGroup 6 0x2d0e35789e30a0d2d063b485e6967f2b2445c88ef0cba24aa59ecb6d151e03820fcc1e103f2037a34bc6970e2d0f161e28b6c96770bb40d882c70166175c15d4b3782da2cda46dc4490b1e236a59cc1e503f6037a59bc2cf12951c9e08e811902de05ac394880916d91c960b7872886af345c68a87270e4a2dfa0abc16502ad099e2798266824f33641ab81268d97371c6ec86ca83eb07540fa80de949f02545274b3587323a9246dcb6d0a3a236a599c09307f12606406880f04850a1e1d1828712cd1c5e4c08c2313090d5e1ab8716926b27644c548eb91d624d2598cb710a3611244324b2f8a4a1422596c123028a1c12595c1bb10792ca60408984964313bc60d85ea8ceb103c4dd867496372dac42c86bc962f2dac40886bc8c273ab43098eae962b0d3c6f78e0496273ab44868eae9623277c19546778cee094a586c06904b92c1e2898f6c960b016c12340f396ca19340798af793be258a574c7f70fb90d3e4c4834e8c73262431c435993120d623c0c9890f010c0e4c48302869b26241a6475f93121d7a1b7c98906dd23565b28a0f11a92b8e2db808d07f919d633a824695bf146c5b848f98a7a23e2197c32f0df101b6036806b03bd2b6e5b7833f0e8201c42554ad993f6186256bcb6b0bae22f256acb6b0f221d0a569cb71088214742854ad1880601441fc4acb961e253457b443992aa10e2562cb690082125a560c67f1dd1031e063893b048d113e2278b709007277c4aa89ca8caf195c4014abf8a4e146c30b4abd96e214940d88506917b2dac4bd8bab1179202e6cc880b1b352ae632f887b0389212e75689471d5d1b2e2b08dee840b2dc43c28a4d1095072e49d8204826f04dc0e586ca956b163414e4aaf8cd60bfa555c8ef0cba2492554c9d911ca274a54fc657128e249a0b1cf8d1f1e2a7c0b14a9996122872549cb71015a2f0c2ac4a8990a621845bf4a8780ae0982542c6570fda1f7a541c9df13b2222a540c109020a0c4a53ec81114190816063820480ab01543644a7b8a4e146c292897116d124b65b7892d0a7a01c425a4a6f92ce0e3a534ca150b3d299e354870094af2dc429281b10b3d293e176825c925b24b45b74a4d8a4a2da2525c1850aa91a3e044868e917709bc03f824d117505865b7818302c128f6138826b16f928ee40a8306946b09b40bd8a4a9467204c40a82428deb1fa437a4103883e040a50fc7fd04da18324c4ce1305a63842173c98905ce286c6c742e785ce369a50dcd991b362f2c6c34a179d8a256476141639f1a058c7c748cf8f96233a50ac9e510962daa391c71d0e46094a45dc78505c11b9622c89ec86630cc437c454d8a360c7c1c540ad88aa22ea02fc05500be1b9405642d996de0b642a6833f17ce1bb24fccd750cf62da46d18da50416361c32549f585e2197c3ef42b385662daa4c3c9df130d279e23989c893c33c1c784867f1dd21da24bccb6b0586177c2ab497196da2c24404897107221d544bc49d596d6155c5d682b68efb1df46e88ddc93572db458585c0928327644aa89d48f730b0c15d455d959215723dbcb6b037625022f1c5e30f710e761ce87b886e30e743db434f869e0dc21a5c34b1b4d26261738da88f7327d43dc437d93ea3dca1bcc37911820df474b487386f23a4a1ccc3791d210b5e790839885a70b4c5b482d710e62d923abc1170ead0cee00a833a876b043c1da497f96d60b0c15a497192fe2db23bcc77916d9226e4a4868d113508861108b70926b1e1c49a4835822e20d24a1c2cf128525965b88acf1592279c287495f92e22dc2449c51b1125156e2ad8b6a8f8f25943e34953901e1a3436047f58fea2daa4a8cb0914322bd23bbc77716e10f1e1e38b6c921b24fc30989470ce9058e26f816285630ac45b5486593c22dc2256c86516d502ae5b780ab019e12b2484c80f0d461a1436047fb92a61fea1a1c08106850c9619183248cf71dd433d48ff93ba273a47eca0316e1239e5938afc91bf2db4584882291932c3c57c48c788ae116412048ab90222bd244ecb0f10262bea446c5d90df1219e22a8b6e90c72dc41f6885d8a36141a419cf1f0731209632f87da8eaf1d5c5b6433b840e0cea3abc8090eae1ca2401c7ed0fc11db617683ac8e971d843a5473b85860932229c0f1175603a21d2c45108a6090205dc9dd074902e605c80bb04811c562f187b68e1b16a45b7470387a20f545be46ef86da0dd42b2820b1b0d1ba64ee89ce8dcb012c027824c8d932d9403f86608d373c1c289c9f91e36144a34cc4f70c2d1a565508f8e80bf016402f824c80ab015402d824c8d1f008400c82ed0b7119ae3f6889c8397072c129463b8042007c4698b650e2d184658a86c48bf323241cc43d59d5a0f5475743d19d5e0f4475645ef9d5a2f7c75745e78eda0e1a2f2cb710a4a17922c1c8eb0b0517963ca850a8b6727ec32f89288b0f27ec38043b5876a22aa09dc7030276050425f40cd819a091a2bac24900ae093a281cdd91bdd049e5b28ced024d0a0e587890c84f30a0c13c8b7c89e709b42d944db96ca010416780e8817f12ac05f84b288eb1d9456487dd181e1f82006c1c3001a0d9401b847485630adc5d582b089ab2dbc50c88090bd5133e4b089f70d6d130659385f0893f0bb413885a3012a098a23cc95512a111d612085df0ddd11c632e87870c6e05c2206c95513ba) (q (ReplayFast.packedGroup 6 0x22fc4ce45ff96d6177c2ff4a1194e617bc5084b8b9dfa3bfc205c40b08262df207dcb69008203ea09fc13f02752e26704835895a33e340638f8e8ceb105433a4607946a181a4f4c5ab04820ec44f440cd95a2011c0664b879b4624725c1c82b07450d861b08b8281230f7c0484b8582be27b2599c3df16652e0e1d8833b04812e0675b8a7296f72c3c40a8af483a701040e94b7984f61c8a5bbc9d906552dd65468a8b10f6197c38285c516e70c2c404412d825a0e2a1d4c3a107520e3a1e4c3c914792d9e3258564857327644e5424d96d602cc15c40639dfa3bfc54c84130816018a048c09107f1092e1258bb304992d8e2b28dc69483025c4444a3f948228fc4c14b6190f620925afc5650e911a8677e8eff11d219d227fc6a109fd2d762d783a496b71d74589876296b33a3c7504675938219d25abc341124d27164e282608e1f3bc4385ceb714e63b720c5c70f03161c2a5aac6530fb92d4e6cc8d9b042609dc53d4b519de21a6a5a7ce05069d2d362b28dc71bb12d2e519843896930ce437c43a5874a2372324c6490c7122be4578b09032d20867c6861f1f1d0b2e1658820968f1fa43aa86ce8cb707ec4c541718486196c0b846ef8dde09025a2c03700612ad60b983a285ab0b5420f8ab4968302cc16186be967f21ec3378c110be91cd639a8b6c96731d743b14b218b1e01ea22dc45b16d922ae58788aa8b2b16544b347d78fae1a222f3ced516810b3616683851dd219fc2f34b0782ee1832044c089048d2b3e58e8afc8abb197c2ae4ac582ca1bda356c4c90fc118fe75688951d5d077631f871103b912162428b6c861b0c3412986530d5924fe45c893f124d24ce6c38932957705bc30b4a9d93f62742499c66d1265197632e8170953706140b786f6940b296c30b49f1940a27c427b4a9991d2091c207cefd081e3bfa54bc94d153124ce2b28933070d29fe77e8eff11d229fc2d242558dee095412747f796da22b40fc44758fee11d254ac5bb0b5e17c253dc7f70ffe094a50bc15f0dc91f1e45287c6851b37941468de6829f057c37b41318262053c3ef49ff84ee094a0d0c17b0341116e0b6845a8ebf1d7c3b149899dfa102c77f48c1952e2a6c5bf4771927e094a377c3b106d1190e3b884fe890325244fb88fe88b716645848480870f36bc66c86ee859b285c66c8daf13120e1c46082cd08b6190c78b49739b5e33644b94763942e1d8a182cdaf19b22624182464599b236bc32247a9942e1ea228bca170a2d06de66c81b68ebf33646d7875e8c5333646d78628870b285c6d78cd913120e12336ccd90cd9192666c8daf0c911dee66c8daf13fd0dd666c8daf06e90db666c836c8543336415045659b5e15922c0cdaf0ef5002e6d7800b1b76373a254c581095113fe2c084fe94e7285c7664a699b5e36e248ecdaf1b6d22d650b8ece905f16642c78af48faf0e4c18080cf09e51ce65b7876515222c8239ac16d0b1e12021b7c1730ded0d366d78a1719b20d343b1872706dd020e041824e8c3f031c13b891c8c0f05ec136860b105e09822adc9810ab5110e01e80e8853f001c5be41fd86460e3a064c2ad055e03240fe8b710a7a14120fec8b516e1032606488b516e105862db8160819302cc0648443053e25545b889fb055e0ab43da832b039e23c447785051152257c28384a5159e2da4293887b040a24d432f887f0fae1f7c0a781fd0b8a19ac39a87390a922c244b8861f1446181a14fc0b5016e0a7a222c65f0b8a1862144c28916f90a7e15682af16e2111428d829e8ea71d4c1a749c5830a1f6a221c0b5016e2db4221498d93f62aa2221cb71088a0abc156851b053f27ec09588f10a0d03260648b7081f714b40ec40c9819222d415782ad0a090326059887b019224d409e85b710f627ec32f80fb0b8a14fc56782a9053e110c3c2825d16d206143ee85dd0bf9110e32f8443030a27ec32f80fb04b924d64fd8124884f109c1a848bb83061ff245ac45908ae177a424c5c515b1209e4aa88c88e4f17bc74c4291909a21ec427428d85220a34123469f96e214943fc46979ba237744e24489889e29a2242c489177212122decf811e0e2c1a24ac2271f09106e47688ef04850f16202898a83f32db454786c683eb2ce40fa8955126a07e21a1c1b5109107e65b781f916da2a3c45c80de83f307e428d8b70866b1d6c31c42c58c6a03420fccb6f03f222e406f40d1848e00f406841f996e2255457e811d167207a40fa871702f215f41e283430b5e1a7c2de841b1316276c4ef808116ca2dbc54e81191012163c0fc844911b6121c5b481650e4e0b1408e8b6f023220242c78a9d0892121c0b2816f11b6277c54a88f1138e16bc19a85d716d6205c07742c5858a125400285d716d622ec252824714e62cfa24ac59307be0fb408e8b6f023220242c78a9d090e05940b78a95066b237428383b1004a097c19a8b65006e2aec2838495004e0b4c07543c592aa2ce40fa8b6f023a04644088b6b078a28cc00088b50e5a037c4788b7110122db428d8afd0bae112428381c303821a5c5b28717010218ba1e2c1f512aa2bf45b781f9167e2dc41af881116d62ce408e811914f60f142be871716ca020441385d704be18bc0098b42904f11241ee831f06d118be12085df07621cf21e2c3c5167a05bc4138ac50c5e2632038c07101321ff2238c8ef08e1) (ReplayFast.packedGroup 6 0x2a4430b45a38376177c17587b8850b0a2c14241dd83ba232409344e18fda1b3a234cb6d10121b743fb84e0810b0d7c042443995661d642454431902210e2042c5a3089e02144aa88ab13de27f423483210d761ed41958b6511ca0b0c21849fd92aa2db45848af5102e206431549ef93de205c40c862a93df21ec25648c98ad633b22d1c9550b461aec5b2489790221cce5878bae8b47232440b88190c55165638285c5084d0b2e2798177048e183403f85b50b460b2c34442e585e20be4172873305a6225c2cb8594919302144aa86b90a8e2ebc4a88599161e2db45e98321148e16c444bc7b506562394218405f89e6017c123488190be213a43bcb6d15661d3c511848a828313cc0a08a3c825f2dbc0c1812e8feb03143fa480184da09bc06847f581521bb2362c81111911a56289870f1e0d13064a684c08c67217c399462b93f6106c095428f93ee1ada145c28f0516091a288c5d90a2117a65b785ab15b5169e7cf862a85130f5414445718d2a3e3202fc07f00bd140e3198242834717040d18982899f2dbc2d5892e88bf149c2e0443193be18d40dc80d0884f2a2c5468b7287cb169c213435583522cba193c32707c90b5642b89810df90b166e28503169d09f629082d483bb19ec3588b86810b2554162878d181a021440081cf094902164aa808508aa2dbc2248b6d089e0c8c5848bed0a8e0b140d98a0b0b821d642b3839103ba0d541af85090f161e346068a8b0ae2118c052845f04fa281c4e789d713b6133c40c862c84fb09ac138854706a209f42f442c5810a11245b6832308aa2dbc1c88a8d1516255458486c505e20bac3fa82c508621012362c085014a2fb4231844916da0c8c22a8b6f07222a34545895503ba2c2422f87f5058a1014440843088bf06ec5d542f38bae02cc179409996da05ac2d08099090d0cb655b850e837309b45da4085810a028c2bb835f07be038e2a389a31772153a042c6b9065a175c2b185d106be0c8c2a3845f010a06cc110408592aa1b1419685d70ac615b42e585d112aa02141af85470eee0c7c0de81b90482024c06a888901c60a144fd8b11155201ba362c6bb16c9117e5b68391161228640ee8a8b08be3034523878d0a4e17043ac835504e209ac2f4827d84fa286458489550656276c26787fb0949133e37f8aff10ee13c222fcb6d06460e445458a8d14322c244aa87f5177a206440b82c5080a27f407742c595162a344e789ef13fa13dc5448bb6810b151c26789f7139e1ddc18f832113be06f40dc824100fa0b14408845f05a617d4178855301a2006404285b888bf277c31a807501a10b164ef845f0b6206fc162432d86be151c44b854f0a1e149c196858f0b250cb635c8b6d161206cc3fa895506460e4450c8a8d15162ef41968955106e0cac2188404865b1ccc44084050cce1b141964bbd8fea255437e835b15fe218444084f1084727bc33342c58aa60b120eecb6510be108c0ee8808977306e41204bb795621b125dac16b0b410bce0dd82f30f712ece224850e9763204442b86fc975f2be46178af4975b37bc1ac4ba5824e2e925d5c5df0f7115062a08b7097533aec3d44ba79daa1da233cc6791d092e9633d8b8683a7074c5b444138892218a14fceff08260a7a4afc1150b49247e5b883ed15791d8e289875d1e0e1d8c3b548a191e2257a22dcb0908b5161e167891e86e7197c2c342f786e60bda3e1c8a10f852e8e2d783b10b092a764ee8a9c90e32684438428985120cd25d0c09707f90d3e6e8834e973f197c2e24b9d8686141a5cdcf0705ad212643d89fb1091297e52f87dc973321cc7524b97833613b25cacf0905ad285e20e8a3c93a31764377414f835a053a1cdc00716fd0e5e0d68a16819b0e5c1cd80cc870327ec4e8436b86d60e0242ccb6b1022216435e4b338b5e2cca5c9c68b130526d609882529367345c3918d1492cf0a8432548b59d7629a23c0cd17028a3452327c2df0c9d0f261e48b7109f22da4541832a87931aec5b242939dee3c2a10bcd99042e366a143ca3d079e0f22142c287050a259a144cde51bce0a4c14445bd8b7a3e4a33bcf8d03963e3a100c6530fbd07fe4d981ff136a080433b400d8022003c00643798f020de2181c30306f11e263c0878889530c0c3c4437389520dca1b5c4a906d51ea645a87a896f322d47714a69916a3b821a5c34b14d10b9e1738a6886b3382c1ac491d9b4a24721f8c52707e12d0e5a18b70967f2cfc5b541dd83ba2d925a3cb3f16d52d165a38b6882c305845b740ad815a2dc23abc11b0ead0ed608283b48677004419d48db85d627d2058c0b116891d2e46d8b6c8c731e0c3a5448389062dba314c6290c712b2e3298704952f345c68a8b9311a523064608f8e8ef71dec31c404f84ba013c1324a7385e20bb41ad47539bde1d4a2fccef70bf11b2e6e886ca87930f242794645894a2a5a1a7c645069d27e62d78b068acb159433e475b93e62aaa2e3c9df0b8d18a631485610eb526265198aca8c131aa4276429f93120a7c304484b93f22472201ceb914e503360668402885710ac2d946279a2e34545bc88d2812310a404844df909618e226ecf8d1f1e148c26f84dd0c4d2e4e002872297232dbc54788b90e4107ae0f5825c84f318e413c875a937b04a408c811d13792e3e1be8f8490972d7c3ad47719d5a3abc4258770971b))) (q (q (ReplayFast.packedGroup 6 0xcba09dcb6f096a2efc25841378ce204da045c6590c0500be017808a827304ec09f8139097d17d64fd812a86b717d4608835a86370cf418d41d396d214940e9467196da1d6458588228c6f2c2433845ff96e2146c22487f88bcb223412045d18ba218dc31645d1819a106c4b4817083ef1d6458586dc83cb07940fb892687f3005c00883b10b5e0fe228fcab70a3d172e5b885270a0d15de0d8879516d515b650a850688572394215456388c2118c2ff44fb9b0e2da46b986b116cd12461a088c507f900e601c8b690bae25545b581cf0f6a23bc252887b095911963c586e087a7277c09043cb8c0a0e3a198cb6f067e24b2184c31d06610a1e5b6824706421192090cb65007a04840764283812e0f84444424f93e61242125cf090a25033620d87b481072044528405193be0caa022c01900a216e201fc26d04de0a1c1e583d3048d00e612780cd0072158c2eb828309f613e40418019008a0f3c1848b65007e007400d801916d614944ef838d07b6092c0ed807d13f60904095825f11da129443d84ac86132554195408381060c22297c95511fd0c264aa832a81070a0c27c84fb049e1494066856313be0c24060838d079e2d9412582cf00fe020c123430980820f3c5b242838612175c5f68282861327ec095430796d60c243a1428391e22dac47688ef094a17943a1424f91ca11e20f7cb7f09ee2a943a040cd8a4a27ec066824f0646175c5b588110aee15b45f68ad510f6176c239832b10de1ed40e786b713be14bc478885916ca01044648b6b10221af450983db161e0c1c251882a819b033412783230bae2dac40885770ada2dbc1418955161e2d9419589df13b214940208ac90d7a172c2eb8b6b10221af4127832305062d944aa80410a4a2fb40d48a1303de14ba2e5c87b13f6197c3da81cf10de23c44648a13071a0c1c23a83d716ad14be4fd86b289b71d644d544d5885a090c2398746879f255435d40cd819a25842eb8b6b10222c3c26a8b2715fe289c1e744d58bae2dac4088bed16de14f43a1835f0bc90f3e44d80a0819b2fb42eb856d0aee0f3c4aa8b6b102229f443d87430d7a21bc16e89fb13921adc4e788f113be149402085e5071a284c50780cc879f175c42c8b6486ef151c1af894e8507255414143098f2a142a127c24f11e225543da424f8bae255442c8b6515060caa106c9fb13d602820accb0b12c22872050cb6b109a1d0a01cc5630ada175c2e585d110fe028418e831f127200e44aa832a81af14bc26a403986462dac4ee89df13b2276c4eb87c516ca0ddc16784db12822d94167824b00fe091c01c852507a60f3c1ed895516da2c24594820d0d7a28f412780d716d61e543a140d78dd612b43d982f102b20c2455080d716f908365b2824b00fe2ca4167852516d6091c1ed83cf07a628f412789570d7a2dac25688530f6621f4106815892af076c3ca87429283206440b862a89b7059c136824e841b08345bf424b96ca0b3c03a824b09b600cc58243c58cca0f1249cc87f0646175c18f80a1013e15dc2b68bed1282277c4ec8b6b1022000449c85e506b621ea4a0c955065524e65b68b090a4a25541418b65008213ec183cb6b10221af44648a1307b619bc42683070d1a025c38b841513320ff2464cb6b10221af452282d3141d230629f894e90ff005c00a83ed12aa1aec5b28a83065517865b6816d0bc120a64aa89d906550ffe472894086d32dc42eb8abc80b311841b4404b80b2012c1ff477b830a097231ec63d04851b2e2eb8af88343091c27981a08d73049c3ba8d8f170e1b2a0b0cb6f067a115c0b0467192aa2bd2205cf7914ba3dea1cdc9b7081626fc1cd429f853e3bf2308cdd10ef5161e4608f8c8adf280435389a68827255c414421384261ac45b443bf8482060413243bd8b0e2da2172c41316e1078e5b582c312e9020e0b3808303c50b2e4ed86108443149449c41bf93c62d02042c35f037e0214110844f086108860df80850d72255444b40e3961215ba042c22101c62fa4165878b0f1a2554042832b0d7627ec316867116ca09a401b86ae84430b2c07181b304410b2e4aa82cb0d762d92165c95501c6021443f851b077e0e3c1e083bd07760b9417582ca85cb0b94165487f92aa26323d6c1830ca11bbe0dc805e8b6321ec43f45a382da29222b7c7cb15e906fe0df8b6513ba2554195434993b2160c4e541bf837e038c22485470eed06fe0df81bb010a038c0d98bb10a360e3c1dd83c103760d2416985f505e227e21a4c58f0b4506fe0df89d915e20d220dfc0e3089206fc5b2856f044106fe07184490b6206fc11045b181c6112404285470b1e16c44aa898c8b63168c28d8a470b611b8651486e08b4706e428d838f07820eec02f443f94322dba20ecb6d115a2cf2203c4a515e9038e5b680e31612101c227895515ea205c40c862a880f038c5b689550d72254440b88190c55038e0718b6512aa1aea142c5170f59038e042827d0b5e038c2e889fb0256246447283bf10f6211c4448271050a28f45968421083a266c21f840709e5038e071845508c2118c2d1887b13f604ac4778b6d16de1fec25684a481c72db404285470d720cb458489551346038c50c86ef04d218ac3a78555102e185c52d8afe877f14541df838e84fb172c13e40e38026005c071428587760f0414240e388c6038a455cb6d0eaa) (ReplayFast.packedGroup 6 0xfe64fd88bf0836249219cc429012a0ce41fc463d824e192a2fdcb710a4a142a2f2cd8f170d119e7c685a908ce2db229cc3630df113a65178b6a893b15043d9449b806600f41c442c99316277c4a542af961616dc5b78a19033d0ab607680c10591066644489c4831f063c0cc84ec843b2c9c4a68afe83a3150429f87850fbd063616f82ef16f9061e3c2879515a62da2097c12f02760b6c0c2810c82e308743f88b68821b150441240d79292262a064c35f10b9029e6ee8df280d321e44418b7e805300a40348817021a01a440b8819108215d45b686e916ca0324059887b094a196438285c5019a205c40c8b6f14322b9c57081f51592106c0b8813501ad01a64aa86e916ca15d45b6802901922dbc034887b0f0a213c42984e9139e029c5458a8d0809029e5b889fd109e214c430857516da03245b78a19016a02dc1a082ad014e15d45b680c916de286455689d71479029e053832316122bfc57a86dd14da29d42ec816f0f4207443f140a796da2c24363406996d22dc42ba8b6d0dd22d940648b6f143202cc43d8029055e0aa445f865f014e1e4c3c8884d08e6279c35b8b1111e2061c44580691579029e157857516da1ba45b280c916de28640598b71005222fc5b480b5016e21ec45c8373126a063456480a7136911762278506880f202c29c41d188ba0ec42f2410d821a07444f3429196262e020a9cdbd0ac21922053cb0912aa17d4477831d0bb2101a014cb7100522dbc0648b6502a60abc22c8457017221ec0538935114216444e689c90dae1b4c4b48291102e18f2053cb690f0a16c440c88170ba100a60a98b710052126c0648719089e15d4154849d159214940538b690f0a13a443d8b6d107e24d45ba87ed026a21842fd40a781be13bc2dd87d5014e1dea24ec7190052126c5b88153019215d422782a910f62db42928b690f0a1a9441f402989362dc40a980c90e3221ec227857516da0abc15682a9093a00a43c28a470a12150435a8a490a8e1a9441f4a49944e20fa523c8f106be267241ac9db13ae1322014c0b5055a2da424385df0052029444584a193be25544e7449d92aa1ada24dc71902a615d45b682a916ca21ec41a844f0942025c41f849b093a097241fc65f0b8a2024564883f09dd28165028b70947b13c45bf8b0115fd01a603480a50bbd28162a3835f06a91c660598b650dd3255437444278b5e293a11cc2390e32109a41fc5c50e02202430d85bb01bd20e6341897082a715d45b6883f02a62b2441c8a1905522aac5008b0912aa1fec35d8a95139e12945b2877b13b62bfc05984e316462dd241fcb6f107303241e78b648d6b2a443b284e282a7054c5b882ad055e141429e8b6f0aea2db450c8a570a8228542cf852716121fdc5b48b6f12aa04ac4e789dd16ca02cc43d830d123217120a9c2af055a054c5b885470a09155640484271595067e2dd85af15f5061e0c38847103609720a9c3cf16ca03245b7857501660abc15685050a822db450c8b090ff62554095832f11de0c743fb84a516d22bfc455815304a61a0c20d8555033e28122a4c5490d69054e32a8a27124e20fc41c814d02a617ea513c1190caa27fc493460396de28645c840a7812e180a014c0a70052090207dcb6902da03ea2bac57516e2112c22685df16ca0f3a2bac57511e217d2424c65f109128762cc858f175d217628d89368aeb0ab4157836e805f15d4017436f90ba2dc20aec15d06dd28561af82048e7f0bc4175873e93db05944f649b5957226d2500c097012a233643d83728f671ecc466854e93ff1714382815104a5236646c8b6e93f327e45b549fd91e21ed24fcc2050e8511b628d846c93df303436649bf92aa25424dbc9df065515ce2278a190ae517865b6831f0bc126ae5b78533097204ea127c8ed049d1d065b7853d08aa1d024d1c31f169110962d58424890f121c5b4499993f6171230ac65f0c2926365b8851b1765261e2cc858f12aa2eba274cac709d11a9632987ed07d514e640289ff04250f96040895b0d8103f62e983e481f303f407c853907c90b2616886a510590a76164829c92e72554071495791e223944a7c52500820302043cb6f0882021a4a5c9850afa0204075494185e2099249cc7cd13510c4e08481050625136e26d8b6c84f715bc353819b0e1101b6306806d143d078e5b581e3178e09320a4c01f003609ec391814892672dc41aa808516d11a8e5b884590a9d10ce32f8ac908650ffe4fd83fe8d0b1a1435186c08ee72dbc19f87729193008400c860e89f7049c27d48c18586252a1c3c973070e2da2446c98706460e2a443c11502360fdc4a689848d73047408d89b28c7b090c32c888686970d2c6cc82e705d235d46b98bc91b350f8e4ac83e28b07160c31e437586ea1ae20fbc1f716d921fe4608b70808b00840224465902e119243ecbb116d518ce3198b6a86ab0d545b8435b86b62daa03cc3df016a01e21bbc37716e101661ee805882af11340ab47f9803a006410947cd8046007c10941f1830a07c43f0448780821f320efc04301d500be243802f03bd1ece5b8854f1786143a180c51b06011d1e28d88648bd71b7454d85ea8dc3286447342978646258a12ac2970546095216bc9e105ad13ee49984fa8d3f19ac18744b593c6153a258c7670fc10cbe47885ca863b23c434f42d596d620c416a413f863a)) (q (ReplayFast.packedGroup 6 0xc8c0f58947085e249c18e8a5908c61ca40f3875108350dde4e28b6f10222da41bb89be93e3075c40649c5901a075c5b643558ae2289c185835492d320444aa89fd100e17ea2dace8511e9101e203833489a323c42fa43d59f1a3e3c47984d1152d09e61e883d504f10d462da8350901b2d9458d880d101e18aa45fc571144e2dfa2cac9f10b291d7e74c8b9910cd1bb67478ea1117d12f633c875e866f2dbc19b84bd0dd924e66f382731bc924ce01180210c2524c608a81170ee1246e08e81290ee1225e00c801b0c25219e45a86790a61211668b866c8eaf0d8c19643559f1a3e3c2b88977154a1c6a101c84504a507ae0d485250082255425089fd129e0e2c19187570405079e5b881a90a4a2c6413483f507da025c1aa81e703b6284c3ac886683cf079c0f548678d1a0fd41f08a408aa72dc41af855290c33404314485f8f9a2a5a429cced0c7a2d7c4e248378cda06f2101c25304ee080c0ed480388063b72316cd8f126106f66e881bc8b3b2db458c88a501c1154e2a98b7082b320440ac457f9702212a12fcb9904bd14c67468530837b2d8c0de456596c61592115cdc50455154e2a389328a631f54433451992b6225a286cb7108aa143227fc4ff1f3e14c2289c5bb0aa6183226fc749066a3a1459c89390699049643d8124850f2db425f8286831707cc0c5825289b3255457f42c59ba2158426f425f8d0222d210cc561058906f66ec81b58ac22c52096c4d90a2500ae59c89c11625009e4a48518804b070c0d9821903862dac0da8b69037a009c012802b04be06cc52684a51032205c09684a512d228845848afd05a622941648209106e205c40c885310c223b4316872d12361672096c12d13b215fa096cb6d12d2217c169851b11da2804401812d055a0c8c13684d516de05ec5244a4d838606cc3a14a498b6e098248dc91b1085126e33f8ee91de106b65b88013001e06b424d48a385e2098a3e1ce8d0f851cd655988a28c8f3a3c323459b876210922bbc51d0e6911be0888ac90cbe044a15ac59b0b121d72133cb6b08de2f1c15a40898112099a0d9c1b30aee2da2513cf8d154a3e3a506c127101635d24f0c6b112ce2d7a43acd8710e9101e2038b5e90cf22d443387271d41268e3a48334887f0eec21f42bb83620b0415d491d92ba2e4a114c87b0f0a0c320c3c1870e8e2dba0c3c35f16de14f45b585b70452061c220892f030a2d84490891702551d1e220853d06be1d1a037c03f00dd0a1e5b684410909049e0938b87123a286c31e423d847a0914075416982d20a1a390c5bb0b5a1c82109c33504262d7a498cb87127a0a82440cb5f127a1d223f1ca5314b61f8a039c1d300e60c5a2d5caad0e5502462d5833f01211aae355866a8deb2dac3c98b46833b18f45af4195832a067438b44f196e214945ce42d98eaa1bd2118cac9118a24c2115cdd9175908a616c8b6e810708bc1158229046213c404142a185422e1c48e8a1b12cd21d651e8d8f123a202c6ba896690e72da46b986b1174908462c082109073257441c41b7947a06da433cebd14d1212e75e8b788f533af43d4464b90e6192a3eac8731d4d0e661cc864a8f870e6475343599be20d623c4cdf1169d0d2e1a58dc88eeb0d2c6e5400b8696002a173c2e71b9119f6173800a870f0e1c33e4749870e1d2233dc3871b8d049e093867a8edb049c3ba42a1854219ea2adc5270a82143a1f2c10507c9081e00a82068937219c5b843f989362d92089c11307f103e608b8a2681cf039c07c43758ab62daa1a7c375069d1ad63c2887510a6213a2e8c9e116d5106651484188b6302543b6410d8a7e04322b5c6b516dd0d761ae89a288a7114c5b24239846208e2254c9fb005111e647582bd0f86090a108c77d04210c0e0d28e8511ca11e2126c6af10c508463ea8302834b06946ba82e905ce08443c486971aea0ba41738dcb1096049c3d18cec834b12a41738775024e33b42b584a905ce1dd40938ced0b620b9c3ba82a1069634046c382e91ae6069412645b18b621e144fd888110321742254c00b149236f410884a91bfa2832524cdc90efa1a5c3c44a3d85421dd2506c811141928e62d88cec911337442b080a685b3060c16c443f86420e3a108cdd1001615843bf420f91122da2031c063041e08445c5419f833e16dc21f4a2f91ba2db2219c791086527863c8866e840f081c3ec443390f610ca20cc7671471052e20c814a86a315141a844d98ed627821fdc0390b322c2426c858486670ccc06183fa942300e444b4a0596ca010425080ea93df0bc417584ac93cf008400c82c309e601fc34449cd847213da4e2c561066925ae2278504929736646cd87f90ffe208245fca11170112d65b885d709691d7601c84550b0906fe2eb81be88072e0420187270eb9227e5b881c30ab122264f786ce8a5727ec29548678d5e227a267c867099d10c62188c2f104d220640b887b1101217652a8a5e907f2dbc463892e8d8b0b4c42b82b48b432534362416782ce1682050cb6b094a0282405cd870d6217923eac69717111e8e4aa86ba8f43147c18a478f949a0c1a2b7c9af0add0dde5b88a0517da0dda392c5330a762df238ccb0901f62db237cc9fb13d51a164b586848daf12942d844fb89f61d22369c3230e491b1e4fd802881072864041464b8f1e1e8c3938ea48c93197c5648791109a) (ReplayFast.packedGroup 6 0x114a47ec955161623f4511862a89f719b427d446d88da2dc242fca290e66205431542b992aa0ae227dcd0116be217c27d473392aa1cca3d7c8cb0f5d2576224836e927b113c432491d93c60aca1a9c495044e0d4a406cb65079d1a2e228880c842714c428b87150f76190c17b85771102084c24a41f396122da4345891d147e07cc5218aae911b27744aa832a880f1c2c499891b051a101a3e0c69b0f511ebe3dd864310661ebc17b437d86fa0d4e44083530f812036465883316a20daa3d4cb8f0f7e190c3d482f684f31c2c13c854890071a6c1b5400996460022400ced50a923bc436188330bc6152c1b5cb8f0f7e190c1b587a98aee0a4644085a70522238a144ce99166a23d43af87a90e2a1eec321836b0aee220424a828910651ebe1e885768a973b542a48ef10a951dbe7c982910edd1c3641983d1892a2202196c8e306590a463868f6480170d2c005428991961a1477e8eff11d23bc44e08290834315fc1e8828882d705ac00f801b097e068234ac9a90d2919e62b281b4851b24cc44b828c851315fc14484028a973b542a542139066232c34282130cf1100e74c8b5908051146323880286bb11441ee835c8ed31ebc56087a880573a6476a8b9b172a3bf4474802b0ed1152e400811b0a95152674c85488ef7197c46d877b0fc1200676a869b12be152e74c880c865b3e4c27f413796d22db428787b3065a04da07ec54b05de03f233cc64710063bc2201c57f0cf2100a37ec6fd0cf22002389c565127918464568aa30e250c6e1ee831a860b0d3c3088e8f0609068600d801f03410d5e3b68357100918b643a8a3d0c59169e7cc85a686a73e5c1a948819f2e169a425cf6f1f011f5674787d48c873e7c32142fb9f3e0bea360cba90d811ea63d486c08a2f145c36047af8f521eba201c403109520062018ede8dfb2e0476f45d385a60b0c37e41df83be2d92103c207100107660ec8b68877326b41dc40d1840e0342073c5d301cd014e2eb80528e7314f439c46a38d462dc227dc88109f5026604c816c8227004408946ab86f21df217acb8904221df2073c2f501cd0ce61a185fa81233e3c33b8a2b032d014e22a805280632dc42eb8091067200c225ecb01163e2bf223ec8a30331022674c808885072dc429283430bfd022614184bc803300640444429946618e2064c9e301910ee6446898486f723b43e342218fd61fbc35541b792ba2dea05cc1b71009014e1af822080630d7c29e842913c61a8c28480b90482014c018837b077107560ea82d483b3147423e81d893db2c2c3e58afa938b2bcc6168af8851724cc145478d912e1e32435c86b0eb20f8245dc2eb11751c363868f6292df00a459547398a821ce24b5c019004220ac5dd8b068e070bac0bb4665830a097221bc4370cc90a2e44b828b0e0525a60b286f692b716dc41541a180461fc40d0428796da146c14343879b7a35cc1c385611629253677888970e151d2e4a688e68b4337442b0819d0ea50e4e2d08832840f146c1af832107760e4a0b6c3cf16c9018e03188ca818b1a9c276402f96da11245b482070e96031428e816d0b1e06c4160802e8fff1ffc5aa495396062b3a347c3350c8d103e6de8b391266225c309828d081d06766c3819c881f18ec1a6408985da007c010868f177e0222109cdbd11d2103c49c821290c728d44314947886618aa433ce9917122cd44338939162924f62b08bac90c71a3c309419d96d235cc358819c8ddb218c3b545498dda3b721a2c5490689240656489008d470704351492b905619da449c1c1088d22465b289dd12aa0caa43ec76515d115be2b78770881b1ba4610840c8ea33dbc3a84863858a2ce241ec44710c512f674c84bd069920a611387bf0b523dea386c4c50e1906260c4832a895f2dac16084ae901b1a6c12588e916b61da2402c76d14191dd63ba86968f8315dc17b47bd83ce2b5c5b8458b8b160a723d8c07d0c5d1b2632686c914491e3659c876a8f172bb44e447818616094a1abc78b024d09fe3c0827f06ad168635088ca8a1b06ec286452d963e16820b4cb6d0a5a05a23c5c93d0bc91dfe77889310e1506de150893d036d1d1e7b687468efb3a643d2867907311dbe3b78f9486fb0df43de475186fa3e1a113c2270f791d1e1138f868d873bdc78646c19dea1ec2342cef51e1919f633e877e8b0316043bf467b8cfa1df2005c00b0ef9190e7e587c086a73f2c1a945779f96190a218c0810d810f9608783e486a310c45b642f985f20d42103c57716d9044e1ee820681ef044408940c988820322073c0f701cd17fe4b78b7089bf1d1c5b8438789be0e1a20cc41916dd147e0d9896a8a3320543424447888e27b212fc25f0ebd137e093867a836f06dc5c344b78a2e1eba148c2911db910c64568aa70d850dde4fb8a66863b147c28542818e060a0431f4283900a137a09bc137112507ae0f484b683cf0a0c0f58b7103ce06ec161883d09510b564938c2112550a0e5b283ce83d7079c15581eb03ce2dc42eb8811086107ae5b78a010f59079e5228b7103ce2da40d4853f12d1079e0f3887d0f1a1e2c42b8b6f10222dc458780850a32256c01c85af08de27f416a85ff12a61a345b687590505079e1bb8811138a2c2c5b78a1909b2067c41489f1101a2da40208b710a4a06a44df895513f600e432f89fd094222441c6888b127e))))) (q (q (q (ReplayFast.packedGroup 6 0x177c4bf4049836e255404382f105ca03dc158804913f6197c494892503c219ac2bd81f101e206ac21d40f185ca27ec32f895516e203c432f89fb124a0d045b8808705e22dbc22082b109fa16dc25540f181e20004121858312da04e448940f196e2021c1788b6f056203c44f1414d8e9a06dc4b28b6f0cbe19ac2bd81f10ec2013c1298003097e0b6c1a08a9f124e0e3c0a6831f0e5e177c362413980861532078c0930ca101264aa8a9d036e0b9407b808705e22dc428d89fb0cbe0ac40e0804912ca0d8c2ef897e80930ac40e08b6f0b5a107c2208929124a0d040f089ab0cd607c416d804f04ba12ac25d84bf0a7600f409c812f13c6177c02482bf020603c2097c3dd063e14e207bc9fb0cbe10f45648623083603dc49285030a01021e1728b710a3627ec0db865f12aa2c3c180808704d2205428c868d0e662dbc220883d03820fb44b287df0cd6079448181d50e2d021e18082e516e2146c0db8955010e23c420d8965104a06ac21d4087836e021c1018f7b16de046c08a85a5023a085413b83011ba227ec32f86b112aa2c3c76a8b711bfa0c0c7898d87153a33b4402877517121df4097810910260cdc0d88d73135a2c5447e875f0a9212dc1498833073a28341b5869113da1a6c7428ef102f621c4774433796e211041b78363114d04be1818dfd036e361c4aa8a9d19da20143ba8b890efa0b9404382031ef62dbc08d81150b4a047410a869304ee0c046e889fb0d622c3c76a8b711e2627047428337036235cc4d68b1510ce23f425b854910020a4c7748833073a16dc1fb8887141a0dac2e38323025e15040bd412f96de110432f8825124a06141a0812e866f2dc41018b6f08820dbc1b188a6840710f43154087860206dc32f82e516e2146c4fd8e990d6225545878ed51bfa0c0c7898d8706ca2dbc7bd8441107a06c46b982e910161dd45c4877d0c3215044b288f1153a33b431e81bd0ebe080c0848813010e04a408c80270b4a20cc25b89731419021e5b881b70cd61f940c28761010e094a101ced51bfa06dc6c38b710cbe27ec172836516de110441e81b11ae60ba4405877517121ac44aa851b060218644b288f1153a33b431e81bd0ebe0d8c0e085df057e0fb42a083030efa3dec06b866b0fca061474c81b71b0e2dc40d88d7305d2202c3ba8b890d6233b431e81bd17323b543af83030efa2dbc2208f7b1ba22c3c78985b701260cdc52784ab04062dbc2db84410906098412e84b909760bbc14a81030cc5080e3138d0108f218a47428b590ed2200477483f300ed035e4aa8a9d1d322c3c76a8f130252046448d85a5096e009c419839d141a0dac10188ad0d363a1447a870b1de23ba41fb87c701ae1c5c12189df0102244c16181de804f04a408c85a512363b5446582931dd21c2c01385b4810f000c5b7895b010d198e0408663005a016c043461993f6197c4128619083606ac21d444583da249a1b2c43d1592106c30c4301836e197c1728b7113f611241808519107a070c0e085af07622372180cb7105ca111418082750d2a070c2d6844907622372180c3010cd20b0c4ba430196e206dc32f82e508362b642a084490a0a146c4b2836306ca2dc44f181c100fa18ba097c12f095612fc27e8300907b14141b7854111e218620bdced50a923a6434d876b1672225c4d4817b010d1a565b8844906de0d8c453444593f606dc5b7843d1592106c0f1844485cb279417282f105610b9634a881504d206dc4f28b710cbe20f44f28b7108920b94282854109320614562483d8e662dbc220883c8d2b1e0c4f289fb1166106c0008b8d114e2dba0f5c8ad0c4207ac07044e19d3223d476a875f1dd20a2451085171f1a3e3c419839d12760dac53f86948407106c32f875912aa2c3c55988eb0d22160c27087cb040520ee74c8b351daa1d7c47a83928ea3239415c47358eb22c3c209873487a71d4442587bf0b4e0bec17b876f09fd024656883d3012117365b48d7313c1162e43d8b190ff624d446686690cbe025c4da8a7b0b5e210441d884d0fba05540c283e104c114a643d8b710bae295c1b485b30cbe11d220fc41f0a5217342c544d189a223ea100c7ed040125361a8866a91d30ac4033825c908b340442246a19ba223a40da45bf87be16fa342cee91daa232c342894d0d4123f66fe89b311f926b66e889ad11d128ae1f683da8b67197c4fd88f1148e16cc45c89fe86370d8c18d4393872624c43874a219daa14c447a877f9daa232c342877f0b49274e4b3867889c313845b4494993e623944ec894913a528365b68f65098a1eba334c9fb173d10a621482428c832dbc29e866889c31904270402793b2009a1c9c7691dd21c3c3d78897072527c64ec852a93832c3c349851908f11c3e774857f0d821ebc41986851daa1c3a196c2fb1de20bdc34d832c91fb078c43048a7888e25e20d6c2c70362229c0d682b30896177a474c8751b0e2da46b986b112ce2d323dec89b11f906de4748b6d0f7a06dc5b789c11026205431549c1830616dc17588fd1476025c12e47bd96e2079c45e41b791d22db43de8955143206dc21d862a935b078c68048e98f7a23a45b787331026205420d85f492bf3bc438a87c190661f02474cb71037614fc23688f113f604aa3d7c71506a5126e149849b0d85148e7bc8b6f0a4616943d74803906623a44014145828a) (q (ReplayFast.packedGroup 6 0x6145c5826111960f844198869092a0a04440870b065904a6094866b099222b44dc871681af035c3358129093a15b424c8abf038e04cc129413984ce098c47480b70762176411b858482670d1c07c412996e22dbc22a82f10b5e236c3f28541030a236425a407196da1d6432f8b0f159228644808499078e094c0c2866b061a03e4130885d00e20f8208dc04913f627aa038c79903ed013e217890113fd01260138b6d009223b447787cb1696012420d843d16de23b4459802716da1d644778a33119e061413a8b71074e115402782c312ea19a4178894104ce177c1ee823711ed013e5b881b70cbe009c02488f116da23bc3e5841b087a2dbc22a80d711da22cc3ac8a33119e0e9c450818504ea10a4587866b04a6000c0278b6f08aa23c45b682f105be0bbc04388db07e20a5415185410dba0bfc36784b3099a131c02180c702060b42027c2b10386013c5b783e707620904184833d048e01c416d40d796da1d6458788ad0c4219c4070855b03d20b52043c8f1065e130c411866b13e901260138f6316da374474c81b70d6225545878ed516e237f41818f131b0e2a7467688050eea2e243be80870092046c08a811d0d22169410a8e8501ae04a421e862a82533dec09c8d73135a2c5443388fd096e152438a829310660dac1a9869b0f1a208206bc2f105da19a2024c087060637f40db8d8712aa2a7467688050eea2e243be802716da1d647b18dd113f63a643588b0f1daa2dc4789804916de3dec094814d036e361c7898dfd004e255454e8ced100a0c0c3ba8b890efa021c0248f7b02522dbc7b18b6d13f6197c76a8b7105e20bb46808133102605ec0d8829505461a843af85b701ae19ac3f28185026e3a1407b87c7146625b4423891303be08d4130417b836e361c7898dfd004e255454e8ced100a0c0c3ba8b890efa021c0248f7b0252197c1788ad90a822dbc5b8850508ae11644bc414d827235cc4d6863d037a05ec3af8b99102621dc51186391d0a07ac3b884e111ea1c2c33f876905261c54419836b0d361dac0a6417b97123d8c5b68e991daa04dc7428b3510ce23d407b87690cfe1f1c28189770f5e20cc149870b11922c4a0a6c8fd167104e65b881b1056104de5b688eb0e6904ce0138955010e2db40998a23087504ce0db8d871e2637f40138955153a33b440283030eea2e243be808700923dec094865f05e22b642a082ed1a022dbc7b18b6d161e3b545b8813703620a8c350875f01ae19ac3f28139089e10e457d8e85026603da09cc1851d3206dc6c38955153a33b4402877517120bb46808b7103621a845cc8ed50ebe0a8c7bd8b6f06061df478985b711b212ac05f89e30c4e024c09c83f300ed04e674c8dd11ae60bb468086b10c522d644958392826f06dc6c38f131bfa009c4aa8a9d19da2014181877517121df404380491ef604a432f82f115b215045b78b710a0a115c22c8978826726941b941298eea2e245b687591ec61ac43c3878311661de439a87c70f3e3a146b9863d037a03de41d80f191e61382043cb71010e03c421e862a81e32dbc07882f105da19a2043c02716da27ec3c581b7161e1d640f5865f16e201245b78455010e04a40db8b7100922dbc22a8b0f13f62db43ac878b03d619ac46d85410a0a197c17887e5030a03da094c129056103c615881c10b5a115434989fb12aa0b0c078897506c60f7447b82370226098c2f68097172d04a60db8b71161e197c4fd8b6d0f1610e43ac81eb0cd601245b784550b5a04a40e081c3036215045b8845516da1d64099855b026e136c36283230226177a099c36307da01f4317412996da24a449281f106820b6c02784ab0396243427584fd03fa038207bc1c103862dbc2d6845511b22e8c122862e810f2dbc5b68b71036e27943c188b30a0a0ac42ce87c70a8223e417882ed0932071c12986e3068a04ca024c9fb01ee2e3445940279ba227ec0db86b112aa3b545b88dfd06063c4c6c382e5010e0bc40138269102a28ec28c889b0df61bcc7748d011a2e21d43ba8b890efa012447888e51d0a04a428d89650cbe16bc158861b13c615ec18d831f0cd604e45b741298e662dbc7bd84c5114235cc350875f1076145c7b288010c5233b44ee81f2809327ec4f54027836e021c1788b711ba227ec3588ed51bfa0c0c7898d87004e046c08a811d0b4a085402488e511da23bc20d8e85146609d421e874d16de3dec4508d7305d2202c3ba89ad17122c54433877d096e04a40f1818f063233b447e8549052620cc4b98a0c8093009c08e8115042a046c2d2808705e20b946e889fb036e197c74c86b112aa3b545b88dfd06063c4c6c38a9d19da20143ba8b890efa01243158109087a204c5b78f7b056206c46b989ad11fa2c542a48b590ebe2e641498769106628342f1836b0c3a27b434d87d11de224944d08ee8827324fc1c74049810e0bc45b882b1038607040244129863603c62ef897e809311242d783b111b9009e04382f105ca2dc428d81b71d322c3c76a8dfd06063c4c6c380f716de3dec22082b1036207046b9804905d223c447288ed11de106c4058e8514661dd44d6886717121df401381c103862dbc18d862f00fa278a013c0f1025204642d284b712e6283441981b5004d03c60db896513f619ac0a6857b0b7606ac44e404996e2021c17882b10382146c024896506c6) (ReplayFast.packedGroup 6 0x2dc4013812f16de3dec0db80f70252035c7428f63023635cc174880b007600e434086b11daa37f41818f131b0e113c09b88151476226c1578dd10eea26b47748b8900e20cfc49783990a621f0c49681850266191c32f86f9122e223424c8ced0de61bec68b8860826f288c315413596f610ec31541339daa145c38a870b00863bc447986c314fe1f02097c0f716e200ec01c8955087a28645bd862a825303dc5b8803b178e00e4013835f12aa146c2b98b7b087618aa08dc0f716e200ec5e38039004e0d7c292857312aa10ec5bd862a81ef2dc401d8039004e2db426f8b6f087a1ccc40a862a81af23ac43b873480873b5445a804280e3158458a4049871e0c8c0cb40438ed21c2c38787af0cfe17e201dc03b009223b44778b4b16e203dc29380270076010c02480d711de245c3ac865f161e113c50c87cb16de146429e80710a3e16dc4978641129a07c207bc0270076010c02488ed11de2d2c2278a19062a2dba06bc8ed11de28cc26f873316dd031e3358253038e0c3a038cb71004e0d7c29e86a30a0a115c2ef82c3056501264fd812a808700ec0138b6d09be2dbc02188ed11de28cc399404392aa06dc0138b6d09be2dbc4f88e85060637f46c38b71035a35cc174880b0eea2e241cc835f0a3637447bc89651eca00ec4fd865f0d021ac476a8f13153a33b431e81bd0a621f0c02181b709be2dbc6c382e910161dd45c4895513e23a143588a9d19da18f40de87c306060e646e88f7916e20d7c28d89fb0cbe1a045878ed51e260bc41768d0110be012403881150d721a4c30a86290772191c01e84dd0e1d01c61768d010cbe2dbc17889011b0e0ba4405877517123a14358863d037a1f0c298843f1ba23de477485170e2a148c08c86a50c4e27942b686290aa2191c1d484670e1d010e038851b13f60d7c1d58489127a0e841d4896d063e20b44f1804304d2244c216407180923ba428b8715056227943118071022a04742d288fd0d1501c676a8ee90a2e1c540db8d871ef22dbc5b88523023223f422886471de21c3c3bf880302c501264aa8b270626231411889890e5a0f0c0fe403b96e2009c1af803b00922dbc29e84550ab202b444f86a30f421ecc5b78b6d0eb227ec32f8b0f099e1d040c283510c3a04dc0388917083607c428c866a80e32db43ac835f12aa1e2c55f84db06460d844b680791336031a024c02700762db43ac8b0f14320f1c0db843d1592002432f8b7106be16bc0248915083609a451d8519012e19ac161877b12ea27942ac82b70aae15ac17880b704a624d42ec871f026a167c52b832f0d9a2afc4368594809327ec095403b96e20d7c4aa851b09be11245988b6f0b3e0ebc1d083b3087a27c40e1812f071e2d0c191826916660c4c26a4027836e1ac44aa8b0f16e237f41818f131b0e3a6432f89fb004e00e45e385d50b9e14bc676880500761dd45c4877d009223c447288ed11de3a145a58a3314321f2c36582af0f7a2dbc7bd8269147614643468ee9139e128404b89d713b601c450c8f7b16de288c2278e8506061df44fd81b70cbe2c3c78982f105da340449a80d716de2dc4236854109320614037826081af3d8c06b8541159a17ec1aa86a11075035e17887591e2612640c2826107c2035c45681e50e2d035e1768d0105e219ac46d879b0d4220ec479813312ed01c61f7807113f6197c5b8851b08da28dc5188a2d0a821c5c0f282090cd6035c441887900d21cac44a899f0795035e2a08499030a0972038cf6300e2061412e407180e223bc4768b4b089e37f40db89fb0a5e33b44028d870eea2e244728e85166a23c476a8b711e2615045668ac3120e21942fd85611d5e14544d68b15116a0a7c47a851711961c2c4af40718932220c43c86fb0de622fc6808d17106e20ea024c9fb025500ee4fd80270a5e33b45b88bc7007206dc32f8955161e37f45b6851b0bea23c447688ef169628cc227885f0d9621942dd854100922db45b8803911de23b45a5885f16de131428d88f1089e21942a08f7b146623947428f65036e27ec2978ced100a197c35883031e26361c17882ed054e0a6424c8d0103561dd420d8b89113612843be803b10750126024889b163e2c9420d88b30356086c32b857b0fde1fa420283f70802262c349866b116e1112024c303036e20146c3877517121df45b68b6f098a2dc428d88f1089e21942a08f7b11ca3a147b286b11e2620ec0de863d1ae601240388a3b0df61bcc422407196e22db428d88f1089e21942a088ed036e106c45981ab0af61fc44a1404993f6197c24c8185108e097201dcced100a361c0de86a10cda010468b863b007608f40b44027836e1ac45878b711bfa0c0c7898d87004e2db47b18049102a1a3444d84131d0a046c03880d7004e012440a8b6d00e225544a840d796de3dec4508d7305d2202c3ba89ad17121df407b81bd162a18f46f2886b19d901c602482c31476025c1348b710b5e04e41818dfd036e361c0248815004e2db434682c312ea340443a877517121df444d85af023623c42098e851dd228ec04b8519022209a408787591ec627ec32f8e991daa2dc478982f1126a01c45b788a108aa26b4350886711ea145c38a80d716e22dbc22a8f7b05de0b7c17885af0eb2197c4aa8b0f1daa3c4c57287370656275c4ed83550f7604a45b8849d0f6615b424c85330a42))) (q (q (ReplayFast.packedGroup 6 0x361c43a88b1162a192c0f88e850a62084c28b89670f5e35cc419804100c60e520f2cb6f118e224c49b86e503020c7425985cf0baa05bc0f2864f0c2e122c19184cd14dd07ce00780131ef2102c46386e5063a2aea0f8c5c902f20d220f5c5a91ec63b540138dbd1d0a0e3c1cc832307222a444d98a7f050a1ebc41988cb0a622c5445880b9081a33b20f4c1c106be14220f3c1c1001e004c2eb851083cb05bc032831d0b8107865b48525090d076e227835f0756129c28240ff81fe20320ecc55f00e9075616982c30dfd072e5358240838f0a846c386b113a506f6150822a836f239415c41b591ca25544ec8380835324e458a419f93f61644066418f9dd21bf4778849b10660e743d48ba7049505ee6de8a3d05ce21d434b8d8716d235cc35889670e25058e5b481a902bd056609388b1169a36f40ac863c82bf2da416780410a4a121c5078a2b03b5056607f8d86827b18f43198cec82370b0c5b481d300e60c5c020815f0a4a28aa085c0390e89041e42585a70ede025207fc02703ce2daa06ecef10b7a025204dcb69059e010442a4047804e2dac023809b0f221e4c15e89d911ca272a04dc02706b6009c5b5887a8107097c39388b48097361c2e64047804e2dac408804716e2026c292804110f629f443783bc808f009c5b5804b16e2011c4aa809b10222db40d689fd010609a4445894f01460c9419383e28137009c5b58b6910ae2c5a041c5db12e5015e1d087c50655011e02b8b7100960f7c1ee804712b21494020835f01062fb408383388107012c02b8b7107be0f741a180470a4a167c2bc405796d2009c5b5885709d1011e0258b71004e2dac08580410a4a011c5b683df07ba0d0c59f87850779011e0138b6b03ce011c5648b7102161494020804b12b2135c3fd887b0cbe27ec50083df07ba2f841a1805701362fb44db89fd02c61bd4359894f071a222c407890901060c9406e893f05ba076c1948a7b141e1a7423a8225073e0f5c10f80ff07b1026e025895916e2042c29283df07ba0d0c4fe85070af1015e5b587fb09ae1e1402b83eb11de1eac32e404796e2042c29280410096009c5b583df07ba0d0c08d810b16e2012c1ef83dd06862dbc2d684550a4a01044ac802716d6079c58c887b0cbe27ec35985410a6604f44e7812b09f22d1c37a81cf035a2a0c3e287910f0a21344c089570646020c1fa89090d1a076c16e8325130a011c507832903ca089453d87dd043e026c30d413d96e22dbc1ef83dd05060e5c1f6411b96da2d1c3c283bc8217009c5b58b690f0a2d1a083c3a1035a0e3204ac2fb09fe0bda025c04b16e1020e020802716d60af41218981035a09a435e82d30892153404a84f080af1d645b588571632090c4c083750d1a0f84451404b80ae009c5b5881112aa2844399804b089216bc46e404b804e2dac02b8b1710ae2da44aa8b0f102206b442d82d316da28640418107004e2dac02b8b1712aa2db40ac885910ae20441578b690095041e43d89fb13fa21bc5ba888b0da60c5a02bcb7100ae2dbc013835f0a7a2dac4088955100e2dac4088a7d0f1d015e5b8805680971494020802716d621ec5a386f513fa1ed40e781ad0f2a255c4c082dd03b623543398a0f07b6042c025409586860ce40ec83c880af009c5b5817b00ae02544088b6d10f60b7443780fa814323d4774811a812b009c522405782f61494020802716d620445b78955100e2c3c2db8859031e1b9c5228b1705a606b4050895513fa009c5b5881112aa063c58b82d302f6010442c81ad0ce6067c04a8a450a4a2dbc2db8057004e2dac43d405790de284c50783db026a012c02b810704c50286466887b0bb627f418380a1012e1aa443789350d1a284c50783b907b604f420a8ae301d2128c54341ad93be0caa078cee91daa3a140788288833f009c5b5881112aa2c5c42d885105a62c3c57c8525008221644f9852d164a0d9c250888b0ce60c8c04083c507722b0c4c889950eb60ed4071418f96de009c5b5881112aa201c01c8168805700ac5cd417b804e29145b4416993fa27e20b1cb6b0c922d1a0a6cb590d021c2a09cc647008504de4ae8b7081ef1e1c3c18778805700ac77f40bd96e21454299850e804f06dc07b8ac916e2009c4088a01026e2db45858a19033e255439980bd01060cac58e89d713b604e45b688570eb2221435a86df114625f41f0413996d20b1c0208525167617f424b852902de0fa42c5413796e203dc013881112aa1ccc5088449026e009c53e413796d2134209ac2d107b503de5b8802716de255409a82c7008206c42928137141e17f41e780f701662ddc19589df05a20f6c4fe40f7879e25545b88525008223343a889fb095217d44fe80970942228407b83da826f009c53e40c98bae032209ac02716d229f2099ca25105904be38d878082530f7418f833a8237288408b868481ef0b4444782990759013e4fd865f133a22e402740d793b214aa036c8e50571009e06b802716d225540368b71036214942eb85630a0e23c42fa406d823603dc5b789fb0a5e2dc45b481b10a4a010416386eb00e6288c3a8862b102a1be4250882711e222844ab869d0b760f6c16882a700d9046e5bd843b0c5503de4aa8a1916f610ec31540d7804e2da45b682c716e206c407d407196e202d405b824c80773ba4099402796e200ec01c8955026a) (ReplayFast.packedGroup 6 0x16b418485b8807715846e88dbd147a0b9c44481bc801f27ec35b40078382009c6de8ed5014e37f478980071d32003c2278a1916de3dec0ba8dd10ac2078c5c288931a0235cc7b181b713f628f41508e8505ce1a5c458886717120bd458a8b3501ca23d447983d50ed226a429787150e1600ec676849b0cfe1d2441983350ec61ea201fc69705e9003e00381c1004e029c7898dfd001e004c6de81e31a0206dc51e8e8505ce00fc292851b1ae63d8c150869705ea015c5b78f7b118e05d4031893911e60392031c0270382004c007805716de231c0ba8f7b000e3a6405381e3036e3a146fe8dbd1a0228f4173803f0a4a35cc34b8b89166a0bd428d8f6313f63c4c76a8a971352018c45a88f50ed2010c38587151296126c41984950f7e190c17b85770b4e238c297803b19da19fc1b686ed0d35039674c8b89166a37440c088b1162a23d4021895b0c25015e0e08027014e3c4c4aa800703c606dc742803f0a363d8c6de8d01147a0b9c6fe85250d2e0bd45c485a903c2149c4558b090fee26cc03180571ef21b940b78abf14ba1892057c17f1411018e4fd83870a5e33b202bce99166a23d441d8043164e23142b7403f814e078c4aa8b0904ea2bd4315817f06e6009c0e080a703c606dc0f0895516122bf457a805712a609d4315817f0312276c4eb86f911e2018c7bc86e11dd22c8c6fe8dbd1a0228f41738889171215846e88e85034a3c4c16182f1056e173c2ea80af02fa055c381803f0ff902be7bc88f10382009c05380070b5206dc74281a5073207844fd8d011e2637f46de8875159213b4264887900d222c44e68aad0e562c5448288951076138c1c78f63030a11ac562403f883a00fc0f5406383822974372889302de185c556806906e5015e0038e990382009c05381b71d0a37f46de8d01147a0b9c4448b89166a06941cc85611ba227ec7898ed5001e004c13a8b6f1ef6231c44983971ec635cc15088b110ce2c5447a87690e2a015c478841b10ca141c0c4817f01ca14fc2e789db009609e41b984ed0936088c419835506a5015e4fd812a800f001c03180571432004c0078b6f118e001c3b9405780ae2554584827503e22bd202bc0570a4a35cc28d8e85034a0d7c0e081e10a4e001c5848a1911561fdc2d48a19004e36f417482e71ec6070405389551e2637f45848ed50be21b846e8888903e63ba42b081e3171234041cc89b3054222c458a821306da22346764057800e2dbc009800f118e1dca003c1c1004e029c7898dfd058636f429e854716de3de46c38a190b520d2c003852709ce13944ea85570562340443a869704222e242b08dd111622c5432580571ec602bc0c2814f0dee012c0b7833509161f547428681027102be00381c1014e139c15885470a820bc4057865f093102be0e081e080af059423b8254800f14f45b78a1916121d2c05380070026003c3578dfd03c6374413a853d16de25545848baf1ec6340477480271b7a151c6c3834b10ea1a5c5c482110ac222c458a864b0a7a2dbc2d48f7917ba25547898ed503e23a14109896700ae35ca032c3230721001e29e8b6f14322f740e0802712aa2c2413a82c30a0e280c2f881f10b760194003838f02ca279c0ae832308f6034457b8248814f056c0db8e85015e12a474c802703820784009800f16de231c0ba8f7b04ea36f478983cf12aa27ec67680cd065637443b688190d06276c4eb8561170a224c33e82e7138a16dc0538d731ec6049c4588bad0d562cd40b985410a7e067443d87850cbe1ad43a98a851086071447a8977092626a4387417396de06040e086e50026003c46380170586141435980bf0b9e17541558515077e08b40a0866082b7004c00780af16de231c29e877281b3106c02740af943218dc40c82750c55001e584802703820784031853d16de0d7c2b9841d1ec636f42a38d8706961ac42d48f790a82255476a8275140613d457e88e712a63c4c6e888890b762c8c774806503e20e3c742800706460694556839114b602bc4ee84050f8a33b42658d73033a056431e8dfd06b21e241cc8212815f14f45b78a9115622ab427a85cf0a8e150c29a854104ea009c4c58197130608841cd80af02f208a440e881f0af6194c17e879d03fe270a003c0630a7a2dbc01381c103c20d7c2b988ab09ea25545848afd0b76239c0328ee9164636f42a38d87069622246e88f1312a6173c20e8f630ac21ac42d48f790a8614d42a08ed505863a140d2838f06460e442e08a5b151605bc37b817301b20b0c003826b080a258c4c940d981b2127c1388d01132626cc43a89631162277420287c5175a33b42658d7307320d3c31e8dfd0425036601388c105862df408184210b8600f4204824713620ccc06c825904a10196013806511822ad437b406582b601845c1406386be07042b98b0912aa0784007801303ce2bf42dd81e506be018c0f48b09038225540f3857315fa16ec155850b14022c32031c1c100c611343bb406383820d7c4aa8b090ae6079c57e81e103e62c2401381c106be25540f385730dc23ba42d481e90baa173c7b18af51e2636f42b08dd10b023b5413a82c31bfa078c6808a3d05ce22245c4837900c6009c0e0835f12aa2c242b981e70a1601944608dbd03c6340451e82e7111215846e885811bfa2e241bc86e11dd2078420e8f130e060e8c0da81ea80c7)) (q (ReplayFast.packedGroup 6 0x3e206ec35f12aa1ac45b481b1058203ec5b68b090a4a15cc02082e301ba1ac45b481b1058203ec5b68b0906be14946cd8d9900420eec02485dc81bb03745a940f9813e04ea07ac35f12aa1ac45b481b1058203ec5b68b090a4a15cc02082e311ae23844ef80dd04a62d4c1dd804881bb2db4456865b0e5101264aa88af0091035e3588b690a4a06c41af82c101f62db402082e31b36366406b8021129e177450c8b0912aa1f3c45740d78d622da40d882c101f601045a980d396da2864584812680132b1c00440c783761ea41be8f790e8e14fc2368f62814f02d401940a584161ac45b44067802e005454180a5123d015e00a8978806720340198b710bae02cc161805716de11544aa84270032029c2d886bf037e019c0e183dd174608cc0d68363018d015e5b8803305e62b2402b80630f0a109c0c28b60818f04fc07a4089879e0f74195830913be047c364406396e2078c019405796e200cc59d8b68806700cc477810912aa067a019c80d004e36f46808a3d05ce037443a86971ba222c42b08bad1d322dc40278033018e012c3a98b9916d211cc33d86ab0b5a197c22a89fb0bae3c4c76a875f01ae3a1413e88f50ed2015c0e088930dca06040be80df0a0a3d8c0b7864f0e02150429d8715012e1264130826f051619dc385849b1066089c03188f1033d018e28285330a763d8c2ff85cb0ef21aa47748b8b1de21a6c3a38881012a3e4c4718f7b1432298455f40579a0228f440680271b7a0b9c33d80dd10ea1a5c6e888b10ac22eb43558b71009e00cc063804b0ea63b543af8e99173211cc06b8e8511ea1da413e8b690d6235cc32f89fb0b5a181c6c384550bae3c4c1f680bd023a277c4ee8ced00c6070c0d989e300020f741848243056a0e944698f6302a61c542a4849b1066034c178887b1bfa02243b58057012e13b4089860d064600f40a18453086204e4577819b0231015e43d8dfd05e2009c2d6860708aa0f7418488d319da175c05e827d0d6215846e882c31b7a3404789841100ae03e400188970286050416683850e1214ec125817f0eae0f4c41c8f7a81a70f742d6865f13f6171438080970d5205544f4833d02261fcc2f680d313760634335811a80c711542eb80bd04fa16b432f82c313f605f42a780630e0214ec24c8097030a09841388b2d01f2177c08b8240823b00cc239832a8237186c1874117806e193207cc5ad08aa0f74184875d09e608cc22140c788aa175c1cb891e80672dc402784550bae09d408e827516e2013c22a85d7123e0374511827513f62034013804f0b5a340451e8dbd05ce19ec43a86971ba222c42b08bad0d56361c5b884550586175c74c8f1300961d4c5cc80c701ca21ec05b85df1bfa0f7419a8ed5074a1d745ac84030a9225541f681b51ec61da424d83091d0a1c5441980f916122554178874f1446025c20885b9046600f425088ff0066046c1fc40f989da04640cd81930bda1f62063c74f01ba1e0c51182750cbe27ec406804f0b5a181c5b885c50e0a031c38287010b8a1d3c3c18a2304ea16b422a85d70386278c1ee82b5074a1d744aa8b0907da163418480bd01f21c444ee86d90da21b54269818a81f3045c30d82a3054a03e2063c4550bae0fb42ff85cb00c6146c55f88df0262031a08ec91f16d1046e1c6832308bd046632f89fb004e16b430388d310f637f41788d730d6236f408c86e919d904665848ed50a9216b42b08dd11d323c4c1a6876b022618341918003112e038416683851012092c7bd83d2822f12643f2855b022b237c33540f98586099c15f82ef02062cb436440dd96e2013c2eb850c809f20344fd8b710bae054407c8b6f16e220342eb865f159203740be804f022a21f40e9411596e2175c406865f01ba05f406f80f904a62dc42eb8b6f01f20374406817d009e2b2450c89fb023a22e454789bd08561c840c2882b0942046a06fc9fb0b89013e5b78ac90cbe28644fd8901009e1714478880904a622e4301813705aa2b740f680e081bb20340138dbd1a0228f417388750d2e2dbc564865f1b0e03e45b880df1dd228642d48f790cf6175c78981b10382070c0d98b691ae605ec1d885d90c461ac44b386ab1ba215945af856116ba164c3a98ed51ec616642d2841d050a1d7c46581750e2a20cc6fe87bb092a0cd4440854901b903e65b88b6f000605e456485af01f206c40e081c30366278c5b483ed0762176432b86a5027e06141788a1e81f33a645b781791592045408b842b1d0a20340138dbd1a0228f417388750d2e2dc46e888b10ac22eb459a8931034a1e9413e88e11b0e04644d9865501be3ba47bc82c313f6175c789817d01f205d42fb8dfd0562155c2d98ced03520bbc05b81370cda05cc47a81a10bb23d8c16286c106d23b54510854b0e2a35cc166883307a503e65648115022e10ac0f083ed16d21494161807303a616bc32a800313f6175c3ff81851056091c42380f914c6247c2bc849082fb0bc443d82b082f320344fd8b710bae0546161896f1179037e06f865516de23144fd8ac9133a1064493841b02a2182206fcb6f164e23144b08a1913f6197c06f827b101105d6564865f10f62664114415b8a62056c45a41739a0213ea0adc28d0ea5053e5b688ab0e72282a09ccb291611049e3fb83c70a4e0b8a072c2f110f610d2053c5ad1469018e2a0854e80af) (ReplayFast.packedGroup 6 0x245c3e586010e9e04543f0406184d201dc01c845500ea1e84584853d00c623c444f86a313a20c8c0308955065601d450c84550a7a17a44488aef0072018c478889f0d460ec415a80ad04d227441c1837f0a4212d405e895513ba271c032806311220b0c478845512aa02cc04440658c121aa421880fd028901860708079010a00e403188f1113e14f435183b1056a02b413489d107060dfc191852108aa02f403b80750f422c240e480e104a6022c4ed89d713ba271c5b282c300c202cc073806480c31824354871f121e220c030408b80ee09a401c806311e214f4351889f13a20c8c03a8b090222041422a87a112aa262c0d1899709b1021e01680dc810b1a1c443407983f22a9c3a040778b1e00e421283df07ba032203ac06300722db4478858f0a7a227c351859a80e3004c3dc4065824603b2031c9fb0255018627b81ef15421d02011c03916d2008c318405b8a7a0d7c22a803911320d7c0298b6914c2018401c880d05860374016805b014901861ee812900ca0cea02ec95506ba27445b6832316120e445468809106a065a02dc02d00fa016c2b4873c80b700b401c805b07be01dc12d858480b701f401385790ace01dc12b873a80ab0b0c01c8013005a155c0e1805b00aa176202dc039058600b400985570382070c02a806316da163c5d14055802600e401682c30aae07040e1801500fa18ba026c55d01b100b6011801305e200e415180b7016a176402a82a300720d7c02d835f007202dc05a85d905460eac0268013005a25e4011802700ba163c0b2825480bb0bc43528b6d1612172c334846880b715645b7405580c6197c5b6805509320614562807080ab1504282404d8072004c151802d12f209d41af80b7016a17644aa802305e2302c3c3849d03b6156409b85cb16de2db40048b0900aa27ec5b78b6d16121074455800912aa0bc40268aeb163a20e434189cf0ca6276c4ff87050aaa1cac185405581ee090c0b78797114a1bdc1c8818515162a3424c865312e206540cb89db080a1c6c398404d96de2db458480090bd62a345458b0912aa199c26c8239015d00b6011835f016e02d42ec82a300720f7401681db0ab204dc2e58b6f16922db4584841d1156302c1788323072217043cb89fb161200244aa8a8d15160b2c3338555025e0654398402d816e02d42ec82a3007200b42a08504805b00b41af82a300460bc401c804d0402146c293866912e101362ac8b6e805b02dc05a85d9054600e42cf4023802600e45b4810b0362158c05a81e1123d004e14d82a505520bc401c895500460f3c5b28b2b05da233432f89fd0f6a073c04b80df026e23bc5b68b09006609a400980770c561f2c42685790e9e021a011c35f12aa0a6c15282a905e200e409b81db0ab2154c5b68b6f16120bb401189f7051e120405d821d164e128442081f5009a2c9c5b686a5029e0fdc12986a7011600b2026cb6903a601cc29280410269008e01c82a506be04dc5b6855916de076c4fd82ed00720a6c1548b2b101a2c244aa82a50046128435b807f00fa057c20e8174805b269c4618644804725544e789d713b61adc4fe812b0a5e2034250827d004e0a6c15282a905e200e43308a05005a040404e8023101a009c03c804d00b6017402a86890abe15a45b680d50065008e5b4806100ea07642c785890ad2159c1978023012e243c38381470e3a25c45b787250a09008e0118b0900721bc40198085142a0cc406a8a190fee1a9433a80db082e052c0a4406185520a6c2978a0516d2040440684a1005a03ac01382a505e2091c0028061064202a406180f316da05bc3aa82490e46157c2b48ba10e0d03ce406803700720c8c190838316da117458485c10b9617642bc80f280c3128407c880d09420aa4297829b01d600dc5028b6903be009c152803901ea0f742bc8be10ad20ec41ef832f0492072c019816f00c224bc1078a1900121fac34c40f5800a203425082a90a5e0a6c0758037140a04040ef82a5007203d4197873d006628545a28723024903e65b684490a362c8207ac80d0bb203ce049807681bb099c15881c10bbd02ee4fb80bb16c9007e00f801b16da0c7c14340d786f61292069c321079a0e3a052cb6b0586247202fc76b05ad015e40b85d0809313cc167816700bd00ee4c189dd01e500d62ea82f9140e0542017c80d16e2009c05286b1006a00ec01780330027175c5b481b10026015c13485f50bae228420d8b6f086500ee3588b6903620b0406b80d300923c4c01a8e990d622da40d880271b7a0b0410b8d751b3636640b888d714361f344a58b090bea23946108e850a4a01044d480fb034a37441718f630f4a158401d85d50b9e02cc24f812302061e8c326403b9a022a5c32f852f0c5a00ec67688b1166a05cc3a988f500863de47bd862514ca2b2453b8a5d124e1ca41eb81fc81af03ec5b640d391e217d2024c6b116d206c446b88e116822da40d882c102fa27ec32f80df0256010407d82531142034c5b740358d622da40d882c111c21f343fc8525008207841af80fb05c62db401a86b116d206c416080fb0082037406b86b116d206c41608d9b1b3200842ee87190776277c5b481b1058203ec5b6852506be012206ecb5301a500d65b7853d0ae62c244aa80f501ba1f3c445894f0b860c8c5a9807f0e52187c0fd857d059200d405a85df118e)))) (q (q (ReplayFast.packedGroup 6 0x1b42d48b6b098226fc50c89fb0a5e3a142fa88f11e263a646fe80471b7a340451e82e711122e2459a88f500e60bac0bb86250b7625ac309857f014220cc774867b0d561b042f180c7117a173c01a89550656276c4a98017162233b46e88b230ac22b2441a806502fe13b41b989cd0fa601a4556872b128a24143e284ef1ae622ec138854b04fe268a032c65f15921fec31588b30e9e1d9c3f3887900d213dc556872b128a2afc0328616808b2da40d8888b00ce057c04f80a3054e023402283fc815b01345b4408592ae234a039c9550ff626fc50c832b0c4a2c8c4a98ac90cbe20d4039817f0c5622cc25840738c4a2c8c4aa8a1912a616a42608b7103c627ec297806d1d0a0cac41a865f1592361c74c88f513b6005c5b585f511e22c446fe80471b7a340451e82e711122e2459a867b0d5637442dd8ee9005e3c4c2768373139a0bc443c80690c7e2ab439589450afe1b043e280a11ae620cc42985e31672063c7bc86071192152c04287471ec6146c032405f96e2078c6808a3d008e36f4173867b111237f45c486ab19da37445b582c31e261edc133880505e2027402f804d02fe0dca02fcb71008e2dac16187b71b0e3a6459a8ced1dd2078c680802f1bfa36f45b48d750362214c07d80731daa100c2a4854b081e3d8c28b80a100be1c543a3808480ab23bc5b589f3119a21ec32f87850d4e12b402a8843034e2d844c7869f159a244448384c9086e1842043cee91d321d7c0508517010d02a641985e301133d945b68b6f1ef61314044405b96d235cc3c2805a813b374410c409596d235cc174880b0d62361c31e85650b41024e5818b1f15f1023e46886db01d1022e5b481b101f5021e38a808681131eec04440878f76021a044c3d100c5021e3868062802f08bc11f8016810b0df4000403180622d92031c0630002190a03cc6c916c9003e0078b7080ef0ce45b8405796d6015a039c2c300e501d60a6854880e3009c4f3406b86c61532032c0d30265018e03182f6804f009c40640638aee000202ec8190d05016e5b5887b027901663c2866e809f2dc4024c00102da009c02489e7007225542ba82c307fe146c0d687b5079e073c47784a5137e261c0dc82ad007a00dc3778321071e01ec067844f0d5e11fc40d8269012605bc418862b128e119439f8664809300045b689bf102e206420d85f4807323c42fa400180022dc2018c2c300fa02d407540178476108a007c1b30f0a03ea000c95500022dac0078819102e0332007c03116de00045b580170656277c023846f101a00e435e82d310f6015c33780cd041a003c25681b304d223c40af82050ace18d2011c87b1269005e00b83cf16c9005e0008b6b002e1e4c3c88473065600045b5835f0f0a2da402380390f8a008c2b38204802f00045b58057002e19bc40c80cc805b1f1414b838e80470f041dd8048802f2bc4337401383ba361c6fd8b6b0cf221ec09e4001901a00e4000846108c6177c02d89e3014a004c3dc4001805a013c01c802d05862cac072803116de002400a80010022005c1ee85af16ba0fec5b680331432016419180230026285415d8b690d4a0e4402e87e307d6136432c84a4804700e4161802d165600541ee801116ba2db4019801701ca00c45b780090aae008c0d986a500ba197c1f5404f80b600e44f18071014900b625480630b5e255402380b3016a02dc161803116de00e41ee8363027e2d741fd8b6d009e2864363805915ae008c191802d083a038400482b115162a340d9806500061a9403a84f3128201ac306407580061a94279887904a210144b1406596de2a345458a910012013c02c832312aa094c0cb89db13ae2734034893480c702cc161803915ae021a02dc0b50b7d011e023880c80ab299c1214053830a1a7a018c05300622daa029c9550f6a115401c803112aa23bc47684a502d100c622a803900c623c401888e5114222a45b4880d0586014c2a0853b00aa00c401c845500c623c402d8b6d0b1e0dbc0e081c30b35015632f85ad00ca06142d6803908aa02f4454880d00ea203413e806100aa099203acb6d006602d402a84350c362332032c49905e221ec07280dd016a0f740198a2e80c3285c037405b807220344508b69006609a420d82ed03c6292c0474053806200e422a806311e220342a786a3131a070c5b68033002a01e2018c06311e200e403a80610062021440682c30a7a018c47884550072227c3d986a300a6002403b82f110f6039406e805b016a2b24032857a80ef014c4fd803900c623c429e84550f66021403b87a10d4a25c432f85c480eb2a4c5b440658fda0172029c063122e0184042806311e214f401c84550bd2197c26781851ef620343d9807711ca3a140d28053004e34040bd83991ae6361c4b38dbd1daa0b0c7748f6300ea2c24789802f12aa15ec3f687e90b4a2a5c142871500ca21ec32f87da80cb37f40e38531119620cc24a882909320bc406e8dd1058a01642b0845106463bc434d88e300ca169c1a6809519da3e4c4ee819712ed021603188f108aa00e445440659e26179c08340618072115403a8b090a7a018c478895500c205b44d782c3113e1a8c056807900b20c8c2f6837f07062ca42be81930ce60212030c06100c902164fb80c480f31ec425a406580ee00e422a80750f4214f4031850d08361e0c48c88ef0836) (q (ReplayFast.packedGroup 6 0x35d47898967002e0b142f780188037214c32340198c8e0322009cf130191003e448800116e2078c4728c2111e22dac1618adf000a2194227844d089611042ef8b6f0f6e099c17882ef0cbe2b242ae8499083606140d6805f108e038440d806f04c1002e025868e800b2244161808a800723d4021400180020414084862a800322440278031001e2db45b889550176031413485bb00a206b400288910036361c0238dbd00160d2c44485611ba200c40078b6d01760144676835711622eb41bc826901723dec5b78955018a2c2476a804f1ec62dc40d680011e260b3c1cb80410a4a2ddc1f6867307160304742808100fe004c1f28323023e091c1cc83b90076000c0c88995016625dc6fd806c800322444aa81ad0036361c0238dbd00160d2c44485611ba200c40078b6d01760144676835711622eb41bc80c50b7609a405e80b91ef62dbc5848ed5009e3d8c5b88b69007a06743c2864b0ba63c4c5bb832b1d0a275c4ed87c302b6011438a80230166006443181210122091c067800100660614012883e80033c4c5b48785018a0074010893315a21eec0318881092a20cc0198067010a021c0008b250d59008e0188b690f0a1d0a002c02310f627ec1ff805d03aa012400d865f13f621ec134804f0f0a00d4014802b000a014c01c404996d2010443780dd065601240af405192aa1aea027c955001e2db401880b916de003c5b68031018a16ec4fd865f0c0d00f66de801b16d200c404a8a38807322444cc801b16e200140ba866b16de07443fa80ab017e0e2401b88c6805700ac4484031902e2064315402d8b6e2a545b74013912214944aa807f074600b2007c955001e2764195400f91222dc401e8b6f0882004c1678955001e0104018887b0cbe00e42fa81cf0656014447784a5150601ac427809b00ee1e9c0e840319122004c020826912aa1aec06680510062015a01ec891008e004c01e895500aa20bc2d1807d01722dc4058832b00a227642f0834302be013c02c405592aa206440b80cc807b28a401e88190c5500f64488b7112aa004c22780470a3a029c4c3845b0b4601f404d804f00b100ae4688078802722440398055008e36f400d8d87069635cc5b486970f0a3b5403a8e85034a00ac33f8013112201d401589f709422dc44aa89fd00362da43c282e110f601cc5b7805501be146c220857500e2137c43285410cbe093c3ef816b048e00f415684710dad004e6fd801300b62e24325853108a2019424d8f13015100ae03a8b7112aa27f4023801b16d21e1428d8e8500e62dbc2208055030e06b401580e310c900ae74c8ee91daa3d946de8d87069635cc5b486970f0a37ec009805b171200fc29884510142011477883710056022203ac9d912aa0caa039cb69012501565b4809300aa27644aa832a80ab015476a8e85008e15846de801b1b0e0d2c6b982e916d21ac42f286971ba222c45d6895516e23c4c41981871d321aec59a8ced0c7a025404188f5093603946fd807480673c4c35d883319da126c033809500661c2a02acf7b0036361c0238dbd00160d2c6b982e916d21ac42f286970ac237444588bad06f21e145b88ed500aa0234047895516e2061c03980e4811f004c02d864b0faa020c022839d0936061c2a4405592aa01544ec832a80ab023c5b780e51daa011c6de8b6900361e146b980131b0e016c2a48e851d322554789832b0a9604b44eb89db1dd22ce41bd8311150224cc44b805501ae29cc30740e592aa06b45b8851b16de11045b4878501c621944fe40e391222dc428d80e1003628042a0853b01c601bc47884f909fa2d0442440e38b6e197c23e40e19122173c2cb829c80b72da43588dbd1bf6016c162408f830e2dc2019ce99129216d200dc01b12aa206440b80cc8037224400d82d305861af200dc01b16da038c0198183017a113c01c887f16d227bc500825c803722445b8851b01ca25540d6808f007a006c4aa86bb07fe00e4156408f9122255407f81d713de038428986ef0b32023a072c57516e200cc220851b0a7e00e418340e38b6e00ce5b780b916de22445b681d7006503860718b710a7e060c06f80b90b6e0382071cb6f017222445b681d70065038605f844f0179037e010801d16da0c8414340dd91222dc44e486b711e2253a058cb37112100964488025016101d66de840700e9024e02789550f0a1d0c40c8817019900060008092800f000400340db8002001a06cc00101e10356000883a8087000402140d38002084a067c00106a50326000870e818f000425e40c580022712061c00112a500960008024817b000431b40bb800225ca05cc001137d02be00080e2815b000426040a780022eba051c0010be1027e0008af2811f000457c408d971e1efc1488062810f245c490812a810b2464491812a80e72764195406d813a021a009c6b10025019e7748a991195019629884b680bf05fc380404980fe023a022c517158212da01ac785119a05fc3a140338bea23bc4768b710092129443d84ac802f2dc45b581e3002e2b5c2eb8033014e12bc07282690159005e5b889fb16d616a403684c1137e18944aa852f1d0a16ec003805f0bea02d42ef8b1111e20cac022895516e2078c4fd852f16222dac2fa8ced1ba2340451e802f1bfa011c2b08dbd002e2c5404e8159101602e46b982eb02ee021200bcb7103c6) (ReplayFast.packedGroup 5 0x2b7c035831f090a032c3eb400f84ce0bc400788910002005a007cb6d15be001400788910022005400081e30cbe239461088f116d601c43578adf000a0c7c026805f0172287403d400f809a09a402f8241014a287447f803709ea0264156400b91222dac01382c30f6e25ec2a385450a6e177c2e7801716da01ac03080cb0d11001e44880011bfa2dac0138dbd16e2078c6808a3d05ce003c5b6888917122394742800710ea02743e180131ef62dbc0d283991ba23d8c61088f10ac20b0c0168f1300320bc443c888304ce232430589cf016e02d430989db13ae231c45f8865008614940054019912230840008b7103c623940078b6d00262dbc003865f005a23fc7898dfd16d6009c6de8d01147a0b9c4448b891d0a21d404e87c31b0e3dec0d283991ba23d8c478802f0b8a006c05b80b5118e007443288c90a4a19dc5898018803b0a9c1518504803722440008dfd16d6009c6de8b7103c6340451e82e711122e244728e850f8606941cc8dd118420b0c01784a10c0e1c14015801d004224cc4ab8ad1003335cc00d8042800f2244009800116d62dc40078b6d000e0b0c3db81610bbd004e448801900022dc40f188f111ca003c5b680130cbe028c53c8a5d14e22c8c2dd80b91432030c6108b6b0586005c485802305e221e4133860b0cce273c464889116e200045b580b5016e231c012889100022dac5e381e30cbe02dc05a8b11139e0734463815f106a199c18e872a804b0e8c3e287b316d21fbc2bd40238fb6017c0d780ee803322440008b7103c623c4472800f16da004c32f80a314f229745388b230b762c2450c80c318422dac16182eb0f6e06ec4b588bb0f5a02dc05a8b11002e09cc04b8847139e231c0b1890b0e121f244ed831d083a0b64395812e802722447bc800f16da028c2dd80ad161216a450c88e51d0a06940008dfd16d6009c6de8b7103c6340451e82e711122e241cc8f63184223c4161802f1592004c3db870312d602d45888f1311fe005c30983a3139e058c67689150f8a1074439856b1ae602744d9836d0f860b1400c40139122003c5b680ad0b52239474281a5000237f45b580271b7a2dc40f18d01147a0b9c4448b8907323d8c0178d8710ea02743e1802311222b24000865f001e2db40518b231432030c610802511222db45848a19083a00046fe8b6b004e36f45b881e31a0228f41738889171223947428875013a1f0c6c3865f0b7602b405c85a9034a0e646e88f63184223c42b0802f030a1d940d38a5b105626cc20d839100be05fc38484a1064625042f9888b04da33b46b98613060a004a012c49910f2005c4e78667121620d454585aa8047))) (q (q (ReplayFast.packedGroup 4 0x6a004c891035a001c0018b6f0a7a3a644728e85000237f45b580271b7a078c6808a3d05ce14fc43a869717122cd401f853b1ef623bc161810f04ea003417888791106099c04e85df11ea3c4c19589db13ae002445f800b1ec60354021863f0f96031a006c00316de001c00681a7035e0432006c891000e000c5b7853f0002078c1b98097021e06b432f853b11ca23b4477854111e22dac0578b6d15be001407088b3093201bc0cc81ab0b76027a005c89111ca23c40008b6b004e0b0c56f806b01c2032c0378688801322445b68f65003e01c426286130085000e0d6889111ca3a140d28c2100022dac0138dbd03c6340451e82e7000e15046fe800b01b607045b68f651e26111c195807102ae11344b48f7913b6275c43a815d030a197c0048697013a034430981cd1712192c3e18e990b0e000a005c89111ca3a140d28c2100022dac0138dbd03c6340451e82e71daa001c2a088f11bfa002c6c388750d2e2e241cc800f0a7a24547bc8f1311fe33b4008889111ca00045b583b7001a009c161820715be1a241d4807d0c0900465b68f63143216a40568b090ad6374404e8ee901a6259c3368d75083a26ca007c8910002078c478800711ca002c32f8c2116d6009c161800f11222394478800116d6009c16180b7016a177c00b8b6d0d5e) (ReplayFast.packedGroup 2 0x2dac0138dbd1a0228f4173800700062dbc29f88750d2e2e2432f853d007e361c7bd88e518420b0c5b68f63013a00347428e9911ea2cd432f800116d63c4c00782f1054e0ddc06c400f8656275c4ed8f13001e3e345138571091a123c034825d012e0dca007c0431266225c307400d84ce0bc42db8f1311fe)) (q (ReplayFast.packedGroup 1 0xc5b7853f0a7606b4004889315be0014070806f001a0bc4133800b0bbd003632f83730932025c0c28a4880132244476800103c6002447782431bfa) (ReplayFast.packedGroup 0 0x9fb12aa27244aa8b71112200040f180070a8223c45b582c311ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4080400082080000040800084000000000000000490200000a4000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4080400082080000040800084000000000000000490200000a4000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4080400082080000040800084000000000000000490200000a4000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 55, 77, 84, 87, 90, 154, 159, 175, 182, 207, 213, 219, 234, 243, 250] 0x4080400082080000040800084000000000000000490200000a4000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j8.mp hpred)
