import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ba1742a81d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc658523e)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1dc33857) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xfcdf23e2)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x146685508))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe25bd24e)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x12223c46889) (leaf 0x63e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x113e2026a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ce19c31847) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd5da4246)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x7a0d416825)) (.fork (leaf 0x13224444809) (leaf 0x1528f4))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x10960b264)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1e61dc39863) (leaf 0x1488e0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xee5d53a8)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xb5d64234)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x139842)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 17 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 1 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021842c851) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xcdd94242)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x104a07) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x102dfe260)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xde19c2782f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe75c738c)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba36c6a8d3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x118e2a26c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde1b435863) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdcdb224a)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x20230440841)) (.fork (leaf 0x15a2744888d) (leaf 0x15687c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x10e615266)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023fc6f8bf)) (.fork (leaf 0xfa1d439835) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12d82a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x11d88a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13b846)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 8 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 26 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xbe15c2781f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1620c417811) (leaf 0xc9d8c240)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x14620c11803)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xffdf825e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1bc35867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x128820)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de39c578a7)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13683c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ce38c53867)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13e675282))) (.fork (.fork (leaf 0x720d412815) (leaf 0xd95ab248)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15623c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1338b6)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xf25dd256)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb9d6c236)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13a8c4)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 26 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe61ac31843) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x760d419813) (leaf 0xd1d9c244)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xbe15c0f817)) (.fork (leaf 0x2022043e841) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xae12423843) (leaf 0x105603262)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e634c59873)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xeadce252)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb1d5c2b6)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11c63126e)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61bc3582b) (leaf 0x144681286))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0xdfdb824c)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x20238440861)) (.fork (leaf 0x15e27c4788b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x110e1a432)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x5602c)) (.fork (leaf 0xf21dc39837) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12e8ac)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc2d7e23c)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13c8c8)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c237c6d89f)) (.fork (leaf 0xc217c2b84f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1620c417829) (leaf 0xc7d8830e)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xfedf625e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da394668ad)) (.fork (leaf 0xe21bc35867) (leaf 0x148689510))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe35bf37c)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17a2d44e895)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x114e2226a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a473867)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x141852))) (.fork (.fork (leaf 0x720d419825) (leaf 0x124898)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x620bc1682b)) (.fork (leaf 0x19226444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10a60d264)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e61cc31853) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf05d9256)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb7d68236)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x12263d272)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e6394718a3)) (.fork (leaf 0xd619c31823) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x122814)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xba1540e815)) (.fork (leaf 0x1021fc3d85f) (leaf 0x150870))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x103e00260)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021c436851) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1298a2)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc728e3)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11a62d26e)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61b43584b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x12689c)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xde1ac2784b)) (.fork (leaf 0x19a2744680d) (leaf 0x15787e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x10fe18268)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x7)) (.fork (leaf 0xfa1d42a835) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf85e925a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xc0d7a2f2)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12964b276)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 30 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(prev h 4 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe17c2781f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820c416811) (leaf 0xcbd9031e)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x15222414809)) (.fork (leaf 0xfe1ec3986b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1308b0)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xe65c5388)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x17a2ec5a8b3)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11762744c)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21a433849) (leaf 0x142854))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xdbdb024a)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7a0ec1a833)) (.fork (leaf 0x19a2444688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0x10d613266)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf45e1258)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xbcd722e2)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x125e44274)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 26 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 3 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x103163) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x123896)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14622c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x106e06262)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xf61d439833) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xecdd2254)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x11a804)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e635270)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x145683504))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe0dba24c)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x2023c440871)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x2b9))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x111e1c436)) (leaf 0x1131c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x6a054)) (.fork (leaf 0xee1cc33857) (leaf 0x14c868))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xfbdf025c)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc4581300)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d653278)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 13 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 5 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fa3746689d)) (.fork (leaf 0x10815d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820c417829) (leaf 0xc758723e)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2402803004003004)) (.fork (leaf 0xee19c2b837) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12f8ae)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21b43582d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe2dbe37a)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da3345688d)) (leaf 0x16224447889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11462126a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd65a5348)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x7e0dc17827)) (.fork (leaf 0x19224444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e61ec39853) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12b826)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb6d66234)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12163b272)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 1 7 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce39471863)) (.fork (leaf 0xe61ac33863) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0xced96242)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xde13c1780f)) (.fork (leaf 0x1021f43685d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1035ff260)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x108a0f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe7dc838e)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be36c6b8d3)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13783e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xf61b435863) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdd5b324a)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde19c27847)) (.fork (leaf 0x19a2b44888d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x134838)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x5)) (.fork (leaf 0x1ea1d439835) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf75e725a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xbfd782ee)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x128649276)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 15 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 4 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x116a2b)) (.fork (leaf 0xfe17c2b81f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820c416829) (leaf 0xcad8e240)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x12222408809)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1005f93f0)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe3bc738af)) (.fork (leaf 0xde1ac3382f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe5dc4250)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2ec568ab)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xae15429813) (leaf 0x116e2626c)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee39c638a7)) (.fork (leaf 0xe21a433849) (leaf 0x13f677282))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x12589a)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1622bc1882f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10ce12266)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12c8a8)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbbd702de)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x125643274)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 15 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 3 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1c61cc35863) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xd2d9e33a)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xee15c1b817)) (.fork (leaf 0x20220430841) (leaf 0x1518f2))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x105e04406)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1478de))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12a824)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb2d5e2ba)) (leaf 0x114197)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1388c0)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d239c54869)) (.fork (leaf 0xf61ac2582b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe05b924c)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xee1cc33863)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x2b5))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11161b434)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x5d03a)) (.fork (leaf 0xfe1dc39857) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xfb5ef25c)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc357f2fc)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12c651278)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xc217c2781f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x120810)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x11620c05803)) (.fork (leaf 0x1021e43a859) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xff5f725e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da3945686d)) (.fork (leaf 0xe21bc3582f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xe45c124e)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da394568a5)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11562326a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c71867)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13de74282))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd85a9248)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xda1ac1682b)) (.fork (leaf 0x11e23445883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10ae0e264)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1498e2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xf15db256)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb8d6a236)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12363f272)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 14 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 28 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 25 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0xe619c31843) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd0d9a244)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xea1541a815)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x103145) (leaf 0x131832)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021c434851) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xe9dcc252)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb0d5a2b2)) (leaf 0x115195)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11b62f26e)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c72869)) (.fork (leaf 0xf61bc35863) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdf5b724c)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2444788b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x110619430)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x4e01c)) (.fork (leaf 0xf21dc39867) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf95eb25a)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11e80c)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12a64d276)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 30 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 20 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021842e859) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x121892)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1025fd260)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1161ef)) (.fork (leaf 0x1de1bc3584f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe6dc638a)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3946a8c5)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11862926c)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1d21a433849) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdc5b124a)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10de14266)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2023fc778df)) (.fork (leaf 0xf21d439835) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xf55e3258)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xbdd742e6)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x126e46274)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 15 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 29 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 12 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 26 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 3 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ce1bc33863) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xd4da2246)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1422741081d)) (.fork (leaf 0x14624c41803) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1328b4)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1e61d439863) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeddd4254)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb4d62234)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11f637270)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239464869)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12781e)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023f44087d)) (.fork (leaf 0x11518f) (leaf 0x2bd))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1358ba)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x7506a)) (.fork (leaf 0xee1cc2b837) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11f80e)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13d84a)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 10 4 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 17 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 21 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746a89d)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc6d8623e)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x610a212422843084)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x12f82e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x144858))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe2dbe24e)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3344e88d)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xe214427849) (leaf 0x113e2043e)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd5da4346)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15a29416825)) (.fork (leaf 0x15224444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x10960b414)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1e61ec39863) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xeedd63aa)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xb6565234)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1398c2)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 17 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 1 6 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1621c418811) (leaf 0xce595242)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1021f43d85d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x102dfe3fa)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xe7dc8250)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x118e2a452)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61bc3686b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdcdb2362)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbe15c27847)) (.fork (leaf 0x19a2744888d) (leaf 0x1568fc))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x10e615428)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xea1cc2a835) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12d8aa)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbf57723a)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13b8c6)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 15 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 29 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 26 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 4 3 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1101df)) (.fork (leaf 0x1be17c2b84f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0xca58d240)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x18620c21803)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xffdf83ee)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e23bc738af)) (.fork (leaf 0xde1ac3384f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1288a0)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1622bc568ab)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1368bc)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xd9dac248)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1622b41882d)) (.fork (leaf 0x19623c45883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10c611266)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12c828)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba56d236)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x124e42274)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xe61ac31823) (leaf 0x140850))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xd259d338)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x13e25c0f817)) (.fork (leaf 0x2022043c841) (leaf 0x151872))) (.fork (.fork (leaf 0xce12423843) (leaf 0x105e04262)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf61dc3a873) (leaf 0x14785e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xeb5cf252)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb255d2b8)) (leaf 0x32c3585b09812e24843016)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x138840)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c64869)) (.fork (leaf 0xf61ac3184b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdfdb836e)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xde1ac33863)) (.fork (leaf 0x15e27c4780f) (leaf 0x2b3))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11161b268)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x5702e)) (.fork (leaf 0xf21dc2b837) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xfadee25c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc357f23c)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12be50278)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 0 5 (by decide))⟩,(low h 75 [76, 73, 67, 91, 107, 11] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 13 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 21 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6b89f)) (.fork (leaf 0xc217c2b81f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x820c417811) (leaf 0xc8589310)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1021e43b839) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da3946686d)) (.fork (leaf 0xe21bc3584f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe3dc037e)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba3544e895)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xe214427811) (leaf 0x114e22442)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c63867)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0xd7da8248)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1922a444809) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10a60d418)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1e61cc31833) (leaf 0x149862))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xf0dda256)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb8569236)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x122e3e272)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e639471863)) (.fork (leaf 0x1c61ac33863) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x122894)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x13a2540e815)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x103e003fe)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021c436831) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xe95cb252)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ee3cc738e3)) (leaf 0x10f195)) (.fork (.fork (leaf 0xb215422815) (leaf 0x11ae2e26e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61b43582b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdedb624c)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb215c2a853)) (.fork (leaf 0x19a2b44680d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x110619268)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x87)) (.fork (leaf 0x1ea1d42a835) (leaf 0x160eba296))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf8dea25a)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xc157b2f4)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x129e4c276)) (leaf 0x1be36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 30 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 20 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846f8a1)) (.fork (leaf 0x10aa13) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x121812)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19222424809)) (.fork (leaf 0xfe1ec3983b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x101dfc260)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x114a27)) (.fork (leaf 0xde1ac2782f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe6dc6250)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da394668c5)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x117e2826c)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1d21e434867) (leaf 0x1428d4))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdbdb035e)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xea1cc1a833)) (.fork (leaf 0x19a2744688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10d613424)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0xf21d439855) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf4de2258)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xbd5732e4)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x126645274)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 15 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 3 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x10a163) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xd45a1246)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x18622c41803) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x107607262)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xed5d3254)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xb4561234)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11ee36270)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a472869)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x145e84286))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe0dba372)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e440879)) (.fork (leaf 0x11018f) (leaf 0x2bb))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13583a)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x73066)) (.fork (leaf 0xee1cc33837) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfbdf03de)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc4d82302)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12de54278)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 21 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10c15d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe20c417829) (leaf 0xc758730c)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x640a813024043084)) (.fork (leaf 0x1ee1dc33857) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xfe5f525e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1b43582d) (leaf 0x148689288))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe35bf24e)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x17e2bc4f88f)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x114621440)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ce1dc33827) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x124818)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xee19c1b827)) (.fork (leaf 0x15226444809) (leaf 0x153876))) (.fork (.fork (leaf 0x107147) (leaf 0x109e0c416)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12b8a6)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x11b806)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x121e3c272)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xd619c31843) (leaf 0x13766727e))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcf597242)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7a0d40e815)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1035ff3fc)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1021c436869) (leaf 0x14685c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x129822)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d239c728e3)) (leaf 0x3283505a09812a24842014)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1378be)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xda1ac3184b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12681c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xee19c2b847)) (.fork (leaf 0x19a2b44e88d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1348b8)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x85)) (.fork (leaf 0xf21d42a835) (leaf 0x14b866))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf7de825a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xc05792f0)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x128e4a276)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 8 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 74 [73, 76, 66, 90, 106, 10] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(prev h 4 5 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1181df)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0xcb58f240)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x130830)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de39c5786f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14585a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xe65c5250)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x17e2ec578ab)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11762726c)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21a433829) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xdb5af24a)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x720dc1a833)) (.fork (leaf 0x13a2444688b) (leaf 0x15587a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10ce12422)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x110a1f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf3de0258)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xbc5712e0)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x125643484)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 29 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 3 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x123816)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x4207c0e81b)) (.fork (leaf 0x12622c41803) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x106605262)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61d439853) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12a8a4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb355f2bc)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11de34270)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x145683286))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b9370)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0xf61cc35863)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x2b7))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x111e1c268)) (leaf 0x38c358670c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x6704e)) (.fork (leaf 0xfe1dc39837) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xfb5ef3dc)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc3d802fe)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12ce52278)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 21 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 5 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe17c2b84f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x120890)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x12620c09803)) (.fork (leaf 0x1021e43a839) (leaf 0x168eca592))) (.fork (.fork (leaf 0x10ca17) (leaf 0xff5f73ec)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe45c1380)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3945a8a5)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x115623444)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ce38c63867)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xd8daa248)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15623445883) (leaf 0x154878))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ae0e41a)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x159eac292))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xf1ddc256)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb956b236)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13a844)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 14 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 25 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0xe619c31823) (leaf 0x13866927e))) (.fork (.fork (leaf 0x760d419823) (leaf 0xd159b244)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2022043f87d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1318b2)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e638c69873)) (.fork (leaf 0x1021c434831) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xea5cd252)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb155b2b4)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11be3026e)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf61bc3584b) (leaf 0x1438d6))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xdf5b736c)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee1cc2b853)) (.fork (leaf 0x15e27c4888f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x110e1a268)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x4f01e)) (.fork (leaf 0xf21dc39857) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12e82c)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11e88c)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13c848)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021842e851) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xcd593242)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x13a2340e80d)) (.fork (leaf 0xf61cc3583b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1025fd3f8)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023c4778e9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe75c7250)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c668cb)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x118629450)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21a433829) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdc5b1360)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf61cc1d833)) (.fork (leaf 0x19a2344580d) (leaf 0x185703604))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10de14426)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023fc778bf)) (.fork (leaf 0xfa1d439855) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0xf5de4258)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x11d80a)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x126e4648a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 29 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 26 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 33 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ce1dc33863) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd55a3246)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x14227c1081f)) (.fork (leaf 0x18628c41803) (leaf 0x152874))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x108e0a264)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x148860))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee5d5254)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb5563234)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11fe38270)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239454869)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x146685286))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12789e)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023fc4087f)) (.fork (leaf 0x11718f) (leaf 0x2bf))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11361f26a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x79072)) (.fork (leaf 0x1ee1dc39837) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xfcdf225c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11f88e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13d8ca)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 17 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 1 4 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x120e47986c513221afa238c125024e0bd2237c4fd09990e76266839b873e0e74175439987360e6417544699ae236021b1c3631799119e1b18bca88c30d8c5e4445b86c62f1a22bc36317890cb61968ade888f0cb456e4445865a2b6a211c32d15b110861968ad682e705cc568441f82e62b3a20ec173159910660b98aca882f05cc564434b86962aca20ac34b156110361a58aae88170d2c556440786962aaa202c00b15450d3e1a78a5088070d3c52743fb869e29321fcc34f14950cde19b8a30868f0d1c51043f7868e287a1a4c34914250cbe1a48a108657280c195832f13e90fd619589f087df239c2d343eb91d615e20bac8e902e90156474805487cf23bc05283e58822045a1e0c8f30926127447d83bf8c8a1b0a1d7c8f709260d041ba43738c12182c485436f8eda21a441e436d823623ba1b2cbe117c60d0e1a188f686c72f040008bc286b31ecc3db890a86af07b4479435591de045c01e811c86a7020c03d433187220f7419883d486a328a451580938b4a024c47c434b954e0c4c5544173958a2b1c0b8c1710c9205cc47d417182e223ca1a2cab512862ada19ecae115c60cce0d7866511e50cb6569831715a90c965498a9114ce24f4534432394fa041453f400b94aa002c1a6834f151a0c8c5208a5114c2002c1a78337151a0c8c5478a7514ee299c5348a5d149e0d4451f432394fe29f451b89331471002e1a98355069e294c1a68a45069628d41a38a27068a0c941968333067a0c8c0058d7f1afa26da005c00b13890c8e19189d2867b0cf44ee4333866627aa196c32d13f50c961928a0a868b0d1450c435594aa29921a9c34f069a0cdc53c8a7b14ce29a452a8a6114a2290c1a8ca31145224ac515432b8656277c18789e086570cac4f1434f948e0c54524434d866e0d2c5194337869a0d3c19b832f0656281450389ff13e627d44f789e3033227821a7c34914290d361a38a2286970d2c1a48345142d0d2e1a38a24869328340018a0e868f286c1888a1c868b0c9419b8a08864b0cb419289f8865b0ccc19689e886670cf419989da867b0cf41a28d7d1af626d21a2c00b13850cf619189d0866f0c9419789f6864b0cb419289e6865b0ccc19689d886670ccc19b8d7b1af226ca19bc00b13810cce19189ce865f0c9419589e4864b0cb419289d6865b0cb41978d791aee26c2197c00b137d0cb619189cc86570c944ea832b065a35d46b989ac865b002c4dd432b86462722192c325065635dc6ba89ae8657002c4de432593960c8e47489c6801723944dc4009801225fc0054321801225f4005431f801225ec005431d801225e4005431b801225c40054007801225840054005800a246c0034317800a24640034315800a245c0034003800a245400340018002244c00143138002244400143118002243c001430f80022434001430991d6239c48342f591d2239448242ef91ce23ac48142eb91ca23a448042e991c2002a171c81b00150b7e40c800a85bb1e2c00342d98f12001a15bc787000d0ab63c28006854f1e0c00342a38f02001a150c77d000d0a7e3bd8006853b1d94001429b8ec6000a14cc76100050a5e3af800284f71d7400142698eb6000a133c755001509663a9800a84af196c00342558cb2001a128c657000d093e32a8006849b194c00342498ca2001a123c64f000d09163268006846f192c00342218c4a000a10dc6210005085630f800283d3187400141e38c36000a0eec5c3000d076e2e0800683b316f400341d38b76001a0e8c5b9000d073e2db8006839b165400141cb8b26000a0e4c5910005070e2c780068383163400341bf8b16001a0dec589000d06ee2c380068373161400341a58b06001a0d0c581000d06762a88002833315340014193800e152c002418d800e1524002418b800e151c0024189800e15140024187800e150c0024185800e15040024183800614fc0004181800614f4000417f800614ec000417d800614e4000417b800614dc000415d801214bc005415b8a5200220a7c525001105362878008829712bc0044149895600220a3c4a90011051625380088287107c004414186b2001209fc357000904ce1aa8004825f0d4c002412b86a20012094c34f000904561a6800482230d2c002410f86920012085c3250001041e191800081ef0c8400040f5863e0002079c317001103be18a800881d30c4400440e7831a0012071c18b0009037e0c4800481b7061c00240d9830a001206ac183000903360c08004817705fc00240b982fa001205bc17b000902d60a780008167053400040b182960002057c149000102b60a380008157051400040a98286000204fc0bb0009025e05c8004812b02dc002407f816a001203ec0b3000901e6058800480ef02bc0024075815a0012039c0ab000901c6054800480db01e4000406b80ee0002034c0750001019e039800080cb01b4002406380d60012030c0690009017e033800480bb0194002405b80c60012024c061000900fe02f8004807b0174002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16de3a488e28b6b0b4c48445ad804e00a401988ed0a6a00dc3fc853e852f009c014803311da14d41e2805b004a078c1878661052e16b21e0c49b078111de23b88fc8b67073c0ec85f68b5b23bc299812106161c2a2a5cd29063a34aa29ac7230e6e14c447a895d057d14ce47782f902410f1602e8029004a23dc47983c5128a07cc24d88fc878b154447e427d99060f8c64242738e4623d417b8530849323bc18281208437048447741e3911200ac089805f004a0df428788fb0a8e14cc013803311da1fe42a58035006e000c014830f04fa009c012805b022615dc015805f0a1e23ec2a388f706f2225c299803311da1fe42a58035006e000c18787230cc2163c39f852b0a6a09240ec83090c7616b40f188ff0456138c12f82730726134a0f1c8f90b361dac3d1878f05de078c10d85a084fb23d4160827504fa09ac15f83c50e6e14ac29a85d70c76097c0ec85b111fe133427184e511f218d43b888250612164c42045378e4614da2d8c8fb09d61f0447c44eb89d6207c31a83090b261db442045ad861e1c4c3e785408b530e4c26945a78cbe1a4a2bbc8ef125e046a29ac7f90b3a14ba299c027006623b43fc8037005214d42bb85328b2f3154635453391ea23b413a8533057d162665f831b1981161e6a585968aef00cc01b85248a8f23f4012802b00be044c12288f28a8b1094266454392da1352165c1d90bad09a638688f4848b23dc24d8378822700d401988ed00be00dc014802b004a009c001830f0aee150c2098545014e044c134858b0b4e23f40ad80a70226104c2a3829711ee23d428b87cf078e10240e682ef0af60dec2c1865f093a122c47d84a90c8e091439e87490e96261c2fc86c1044a076430186cb0d8e143418482cb0b4224244478588848b23ec323865f0a8e161c2fb86c30aa6076430086030d960c242d0888f0489169e47f88fd0b4b147c47a86610a35162e2e3858b0b0d09161e182448b4316342c985288a9b15346aa45978a9a354a2c4c31f12151516479805f005600941e3857b11f91406433886512150c0e3a3830311e9104e20988f684d3222413443c98cbe191c28043c391a2233c485426991fa16242a185770226029c01a803311da017c01b8029005600940138003061e09a447f85910b0e0f0c31a852a8787000c01b803311da15dc05381130a8616242a385870786163418481d90bad0f0e012802b00be0f0c1e385828787151447a8037006a162401988ed0aee029c08985430b0e15241878003004e00a447b8547004a00ac02f826911fe0f0c47681d90bad0f0e184859307920f1c1e1837b093a14a421a82330999164639f874b0a71151601b8035006623b42bb80a70226150c2c485490b0e0c3c001802700520094015805f04d223fc2a386610b1e1a440ec8545061216342c983c9078e0f0c2c18529086a135e26b895b099914a642e88fa853b0a74294426991da09a42c8873f0b2d164605381130b0e18d4295426991da029c089854711ee09a41e3837b0b06127414b8591055a164c18481d90b29165e3a582c08b2b162c2fb45918a921d2c34f86ab0a621a422a4c5490b0e16422c9c2b705ba1e822c8c6a10d5a1a42297c5990a5d0a5e39186610e7e1c4c3e7854084d323b405385470b1a0c240ec85970b1e0b043a585870a5618bc1778269052e1e8a160c8f50582256415e458f91da1c8c2eb458d853e0a843d045478b92151c2c5c9870bf1162647e80250056017c1e3857b11e5161e2e385f68b0b23443a288e284931a44124868e855b23ec42c89ab10b9076e0ed82ac84a30944126868c8a8f17242fb42ad855a0c222a1c8fd006600dc2bb85850b0e23fc01480270a8e14942a145878a7623f22c2c03311da00dc01480270a4a1fe447a853f0e6e0afc13a82c08b0723dc249837a8af315e4476425584aa093c34645818c6a0c222bdc8f709360dea2bcc7f90a7a14dc29f4577926223ba2bac4e305b308ac26942ad855a0b643d045698dba189a2b2c4e309a5157e2a888fc855b076c15645538d8e18a434b455191e6126c257454f845613622a6cd4f063e35422a5c03311da024c01b8029004e1fe429e853f11ea1cdc11282be8a6b14d447645498be623ba2a3c30f004a00cc01b88ed00be000c015800f11ee1fe4407853f0fda176c3c787d10bfa0bbc1e3837b0926126c24e88fb11e612a4323874b0cbe1b0c3638679061212cc454824590ae0a8c42f4237846e0914346454591de1a9c35185f28a8723b43fc85310a7d150637486e705dd14fe2ea88ec8a7b23b439185d48a77147c29288f48a7323d411f82bc8a6b1fe429a87230a1507de0fb88f28a6f23d439b8233057d14d647a88ed058214ce39b85d48a6323d439b84ee8a5f14ac316863305de0c243c787670f4514ae34789930d1914a610d82ee855b0ab4184452591da1c8c28545238ee222f441c42bd857a23d228dc73f0e1514463e782ee8a1f23dc1be896506f10df61be88f6858f23d417f82c68a1b0b1c47a44d189a223fa285c8ed0ff21752283c8f302de12541ab450186261b8c316862689ef058c14444ef844a0b1a276c2c712be0b0225cc3e107ba0bd225bc3df09e60f42259c65f091d12be0f888f2895b22cc47f44ab91da023416880fe895320b441782ee894f176447644a589f6133224fc5dd11d9123e323882f0c4d) (ReplayFast.packedGroup 6 0x12ba2e4ca37014e28e22e3ca9115261864309830883e3021403d41ed8f221fe42ad87a2817323cc0f680b903e117163fc85670f1e1e8a2e1c33b06ba0c9a2e0c7c111fd16fe0b880a704fd16f641e899d107d16ee28285b50b7310d42dbc09d05e916d60b384788b630a1413f80bb02e9134e26988fe8b5b23bc2d2c73f0be516861e6811507a5162e1a084488b07012c1ba4333866619ac47a44e59182139447f457b91de17d40e885798bfe0c222a9c22704520baa2a7c90905e60a3414245478bb623b229fc92d04c514ee147815904c914de273829304c114d6114807a8a670a3c113815504c914be06280c705d51446219843105d5143e2428487121113b63d887bb061112a63e088f886c323f41b088f683a323bc2fa81d10be511e61478286886b09fc14280bb06f30a4417a430385a20b9c38442a38c2a185c485424990d6219c43288690612183c308890a839b33e44368cfa83971f8c3f383088393097c4938262822723f423f896908f1017647a82ff032213b2028c05111ed00de27e854e806b23cc47b8245093615441ba81ed022200ce05c82f480571f44288402991ea199c3738708804f234c28388fa804b00a40158025061e00cc01b805d00be23b40e4803511fe009c089829d11f9044e47f81cd11f9009e01a88ff039200cc4768249004e072c47e402791de016c012802706da044c090424980b6009401388f30a8e092214ec51f0b4a1c8c47a41cd91e623b429d851f11ea1fe439181cd082609120e6c8f511e61fb43c781cd11ee0bbc2a8866706061c2a0e5c51f11ea1c8c33087430e15046e3c782ee806b23f401a8029004e009401988ed006e046c015805f039610d4122830f0006143c47b8379093a0df41a1829d0e461f3c298874b11f60c3c00787d109520bbc32f86470d86215c33c88a9091d0a7647687f90f9e0a74441888f0fa223ec25482a305dd13fe6a385091a910a7647687f904f614ac2eb85fd11f613fc18487d1053a168432382ee878b23d439183c4886b23f40e5805f0056009412288f28237072c02d8027004a23bc08d892f023d072e01a803311da017c01b80030056009418781cb1106223c47e8435082623dc3fc87ed0a5e258c3c788f306f6160c3e8849d11f612a417786470cbe0a8c33f86c3130e1b02151c65f11f6191c47685d70aa617f414b82a2886b044c02d8025004e14cc013802500b600cc4768113049223cc477812111ea1c8c33087430e150c2e3918708839700d40128033006e017c001802b061e072c185843511fa23b420988f70ff210444b1827b06f6160c3e8849d11f60bbc32384a90af6168418485fd0bb6073c2c544358616072c01a803300be00dc001802b004a0c3c29584ff086a23f227fc8ed0af61fe429f827b039a0bba21ac8f711da1fe44b1853f04f6175c1bd8583039a0a742fe849d11f60bbc18486470b410f1647a86610e7e1c2a185c05f00560094479852f11ed078e4a281f28397009c012805b006623b4089824911e623bc0908533061623d439186610e15072601a803311da016c02f8037000600a40158025004e0c3c0f181c9023e072c47f88890a6e14d429588f706fa143c1bc88fb112e0d0c31a88ed0ff223fc29b8579078a23ec444852b0612164c317822b086a1fe43b3878f0f4510d6177859b11f2138c21a886109fe0e4c269453591e600ac01281c900be091447e443591fe10d427e84d4886b10d447e43c591da17f42eb42cb86f223da0e5c1cb004e009402d81e30392047c015803311da1fe401a8029006e017c29a88f706fa143c1bc88fb112e0d0c1658645055a0954437888f112223f423c882b10ae0a5c2eb42cb8056072402f802503960df428788fb11ee0de444b8033006e009c02d81e3023e23b43fc80290a6a000c1e28883111e224447e8479092e20ac165830911f60d0c47687f90b5a23b43fc8535052e175a2d6c86110e216c430086030b5a242a2d8c8ed0a6a175a1e2c8fd0052009c012803311da00dc01580030392072c47b805f0a1e0de429a87f905960c2424583c5103e23ea2d6c80d0b6d164658e8b328a932d9414a8b66878b0094015805f0392143c47d88f706f2225c01b8027006623b43fc85930a920df41a18861005214d402d81e3023e0f1419088b911b10f1647682970789152636587af11410f1647685350ff2175a165c53f059623b214bc6010c060f0a0e5c0250056017c0e488f3048a23f208fc11f11dd07260f18035006623b402d805f006e000c014802b004a009c187829711fe222429b83c50a5618d447f888911da14dc29587f911ee072c20985790b2213f4208896306f616cc184822b053607220e5c8ef0a66048418588f50cc2149438881cb042a09ec17741c991fe222413d88fb0c5e225c17781c90b36152447c85a1072623f421a84cc853723f4212849308ed09ee13d829b0f4515ee363865f0c521a4a15fc2bf11e90a8e42f885705460c22297c9630af623f218fc66705a718bc313429783c600d401988ed00b6017c01b8003005200ac0128027061e0f1429a88f7052e23d429984130b5a258c204840f06f61fe42eb88fd03b218043018583093a122c47d82d31106223c1e185b7121623d418f82c1044a0bb42da82be85a71fe404988f50a6a14ac29782c1044a18ec17682bf05a6242414985b104bd))) (q (ReplayFast.packedGroup 6 0x34342f645c99a161722233ccb108cd118665784608b1332b42c485d9197116262c48cc48d97312c362cc370d873084360c365181911165ee84448bbb2f7c222442397b6108a20ecbd90839176e5ea841886cb115c2ed85dd17a60d945f245dd8bba2fca2edc5db18010d8e5d083628d7f2e8c1b1440b973e102a30dcb9d08150fe65cd83f88bcb2e5c1fb44578d7a115c2f28b950c362ea22f2c5e5176d1af65bf86bb96d21ace5a986ad967e1aae59886a7963610865838417867a2bca203ca9706a10cf62e8833d0842105c55c8a95080d0cf619e8ae48ba32a04234ca5714d50cbe4f7832e880727b4197434f88d20d3c2018d66869f0d3c6b7446988d217442018d648ba30d3c6b6454b8a96349c2e88d1c8a97152c69845ed8bda34942e88d1a8bdb152c69745c98b92348c2e88d188b93152c696446788ce176465e44678b123322230c4610bb232ea230c589198d116e22d85d9196d116e2c48cc2888b111422d836517d9116e2ee8bfa888b176c6044423884611141b28bea888b17745fc44238bb6301a20ec41d08460d945f444238bba2fda20ec5db1809106620c841d06ca2f9a20ec5dd17e910662ed8c0286c70d8c20c861b176110662f28bbe8817119c205861b175d102e2f28bbc87f311841fc861b17590fe62f28bba87ef116c1fb861b17550fde2f28bb887eb0fd42228349157a10721fac33d15d10d461a884230832102c55d4351867a2b9a197c3f90b920d441fb832f07ea17b2215c42b104a23ea352cd1f093a34821cec8ff09f20e72351c8ff09fa0e720a8c313035205a40a846a18622020403d45c391ea1cfc38340018002170a2c2c70711e914fe14781590a7e14ea169c31305a514d618880a300f511e618885348547058c23c424990ca219c15182488a631c8c29840098012161234fc2fd0e990e8647f83a108dd164e47a82d109dd123e189848e89670c4c259440d856e0b74206859283e3032418880a1072a08c40f8469d87ae24c41e8469b91da175c4c5849e8aef15dc08f45b38b6623ba1e4c82f07911a5e38588f4817b0c5405e44d589aa23fa266c4cd11fd112622488fa800f001c3ac46838d8623ca1d9c3b311f10c7618e88a08cff216447d467d90c223ea33dc85b11f519e6002878c8ceb215c47d452790be23ea190c3210a4d03fe07f88ec8bab175447646738bae23b2335c70d11e9199638488f482eb05c40ba432780020c9a32ec31b1039196e189815087630ec447c43b5876a23e21dbc3b711f10eee1dd88f887730ee447c4659862e197232bc31100f503e607c88ec8203040447640fb81f623b207ec0fd11d900c6187803083e707cc479435b800a0d6a32ac44b11f5114622888fa889f113c47d444d889a23ea258c31d096107be0f788f280df000c037447f88fe23f223ec47d11f911ee23d88fc8c4f0c4c3134319800e0c621bbc37711ed120624088fc8ca70c8446c437f86fe23da1bac37511ed194645988fe8c9f1c3c47a4119823223ba08bc11711dd133e26788fe85870b0c47a42c5858a23d22fbc5f711dd17ee2fd88ee8be717cc47745f98bf223ba2fac5f511dd193638588f48a5b1c1c47a4459801214b222ac45508b22422206c99f0f4d0fee44484e510710d2620683fb15362a745498a91064a19341fd8a9b064a2a445498a9d0c0a29fc5418a6d14aa0d22326c8ed025a29f45418a6d14aa0d221fdc3fb0c9a193c1fd8a55069229bc52b83f90b920d441fb832f0bda0fd44f6891f13dd193e1fd8a6914da29541a4464d94ce29b452a83488c970894324c2f9059118fe47a8709132e1c32014c8f50e4600a231ec35d06be0baa202c8fb0a0a23ec0b784048c6723cc0d4816906ad163e47685670b1d18a658b86cd16311896004851d0a59047608e88ee877f23cc36383be8bdb17b450045cf8b9e3512311c5cf1a850fee1fd8a8886a30d4451645c98b9228ea310c0a5060a09fa30fcc830fbe321230ec6d5043e0c2400282f48c372e9c17e8ba48c2f2dd45a88b588c2b1cfc383461180020e442e1460f8e361c2224ec49d11ed07d60fa88f2894b129447f460b8a0a09fa304c28d050d17c647a819f059e0b12186c55d0f450bf617e85f1061a1d0c47945f18e8e23ba17ec2fd11e917be47a82d5057d135e26b88fe8b17067c15f45558ae60dee1bd88f6880b12842c5434d861e15521a5c0b5020e0baa1a2c7c30f7e0bba090c8ef06da24c4090433787be0f6c484432d98660e3c61a417393421fb2005c3450bde0cb40b9834715860d2c0058a55066e2974202832514e1002e2028325069a29d4545800b154917be19e8aec868b2c0457f85ef15de0d122f7c347157e107c2238415867a2baa1a3c4150bde0fec5458347069a29da2f7caa107f62a1c53e8a7f153e2a4c49f8a9087f70d1c5398a5506930cac52c434786560cdc52f432b87f617bc2f88347069217b419545f186a228ba2f7c5c9147917b647b85ef0bda23bc4ff857313f917be47989ff00a627f22f6c9fd00a227fa2f2cbb3000e2ed22eecbef000a2fc22edcbfd06c22ffa2ecccb3082632d22e8cd17111634522e7cd4109ca34fa201cd610642358a1a7cd69001235aa1a6c33714c60d3c2e4834d14810cde20185cf06a20cda2e7c5c9147d0d46514835111da023c515433d95c20cf447a866b15c5172e47981ff0086) (q (ReplayFast.packedGroup 6 0x1b446788d010bb10b6647f84fd05b12416549860515210d4647c8c5b04fa0d42481c50502de0a02480c63b0c720992478c81f0eba20fa475c8f5035a23a617b82c491cf1dbc18448e58e621a3a471ccf910fe33ea470c8f505f2030c16148df865e227c20b8591084218a45824087810e0a4413248dd91e60bdc0b781f491b70bdc28648d9983e310c46bcc2711ab302c60948c58a9a1b442c3889c918321b422f88fa916f104c1ba489b893623f2378c723011a23b2005c89f0de222dc58188b31136002a45bc3f5001522ce4268aee914323f4665842b1999227e55a863b156d1a9635288fc880332a46538401100e23b244ecd5f069d226e1a48346913315c43be489791f60d04020c493089100960208025006121fe43f887d061122461fe83ff1211017647a80c300b9223e209880b07ad0d362b8834c91072a4c0968a909103013447b487b8ed220e243ac04b007200c2439c1990be51eae18487670eda0b743d5480191da17fc2b1880110e32624339486f8c02180c4854801900223b2160c8f5035a0bfc1604861911218e4295485f8f4a0a9c3d1485d91e6013447984a102de06ac1ab47a998a231a463d87a8827b04f43d5485b870a0bd242cc4fb09b10af647a82f70579215e363830890a333b467e4211962e084458c44038c522c1422b435198c60cae63b8c8a864b0cac1928350865f100c2b5832e909f304c61340ff962e1b6458c40fb99f221fc67d405b81fe016c07d484d962e080c58c43f399060fcc642484b99b633b2422c8ef014a045a421c415088d072e64181cb190920be117823105d520865e7877317a11006653840119511ea639086cb0e56327c39e8461104104f64c287a882732a4c5488139027a0bd2416c62705dd20ae47782ff022d209e633882598f6323a15ec1ad057914e617c853890431d1c6698819103b337c40dccf11a0120663a685d90a9a1b4420a8587088d017647a82d500b9205632f866305dd204e5a28b589023157417741c391da158c3d281bf038626242a3424f9072093c420480f91ea0af44a582c28ab315641a648018ac617fc2a347fd91fe08cc27184ce8fc31f8447e47f18ace22243d147e591da1ffc2b388ed0b461cc42ea47e1835a126c23b47a78e461e9a310c50502de18823efc2f9022d06fe0e181bf0ce51f7647685fd0b3a129a3eac75d0ecd1f4e38d87cd8efe1c4a3dfc7f10ffa14020dec83f0eba06f40e0868c8f770a0c4a282848f670bbc3c3834c8eab1d540fa47af8e361e9e33087128f3f1ba43bf877d0a811e7645e88ff09ca08ac269478d8a5a2654335478b8ab60d323c4c28f02c61d5a3c3c66f0cda0bba3c2c19b05d51e0e05380a50be51e0617b82c88eff19a433382ee8efb15741a6455385d6154c3bb477b82ae1de60b5865a8eef055c0c7865a83bb0a4404e828283a7074c0ee85f685a7199c169477591da167c2fe84a68ed723b43fa859f0bfa1c8c2534767908220fc3b6863706111d9641f82b710711d8e3f787f70a011d86410882305dd0816102820b09711d7e11d81508ebb21a443583088eb723cc3aa850681230244049c09311d91d6617e82f70cd51d5e14389350511078e47981e3095d1d56178830712111c5e39d87170d2d15d619f8326848715d447f424184860904175475383f607fc25c475183f607fc17a447985ee0b540c882c88103028c04084788803100440088f88ddf209c41482ee8d97323c648827d18ee316463146c591ea19bc29640fd91da040449480fc8d8723ec282816d08911b0666c8cea88b7333c655845a8d7b321c64c46bb98be31ca359cc3918991ab66078c228bcb303c61445db8bca176a355cb6b17011a9e5b58b868c3b2d045aa460f96822d6a210c42116650cf619e8b0e8ba32bd458745cf867a2c2222bcaf51611106620c86cb18c110661fb86c5189d0fde1fb86c318750fde1b286c118490d961b283f70832115c5eb436586ca30421fbc57f07ee1af45cc457f8a9e1aec5c1454f89c21acc5b644e189c21ab45ab44e189c21aac5a144e188421a9c59a44dd92b6138426e854e8843105c2108b1e882f0cf420b8b0a86a70c44009839906a50cf6203833d15ed06ce0d688f50366183a041c413102101ee18880c5010608f403d457d8d9e085c30e45698cda208c18986470c6215a218fc31310521b9c18f45218ea215fa234c8150af9106e46b881281a7106c0694059883601620bbc52102ed015e290805686570cac377435186562a0c1a885d11531101e195840708d22a122a5c54b0b9d17b62f685ce8daf152c36b474d8bda1b5a3a5ccf51a0d1d2667b8d048e8f33d4682474399aa339239eccd519c51cae65184668e43320464a471598fe3252388cc8119251c3e63f8c928e1b3154636470b985e3112384cc31188d1c1e2228c1a8bbb177460d4363971a0d8a37ccb8f06c51afe5c786be8def2d845bb46f596c62de2379cb3b1699002e0058b2a8de3002c59446ef9506101a195c6ef0656296a377ca5714dd0d3e6ac834e888f355c1a7441f9ab2357220acd571ab90d1e1a38b1287eb0d1c588400b868e002c58a434987ea2be21a3c6ef082a111c20f8349068e2b02377c3f515f91bae1fa8afa869f356c1a7454d9a9a15322e7cd3d0b9d1b5e69d85ce8c4734e431146d19a6e188a2a5cd130a9517b6688854a8bb3) (ReplayFast.packedGroup 6 0x25f6166850e92f7109447d4979993e11824bac04d006125ce3ae8637107525c6318862692df0bdc0b482889197232c329496d85a209824b3c0c901960baa395c7710fe115ce395873c84370e241c6890880a7014c2b988f2823b23bc08e892304352596038807504c1244e64585899226326c2c44213962e084c58c496382621814477407f80fe027c130496180f20254130495f91da129c4c0854690af1b2442b46bd8042007c5498a91027204c4476890511dd0e36619838d18690e2661a8c33071223da1c6c38d11ed116e35e845a92bb1f141c988f882371e4408d44d591fe133c4b784d492b723cc0d687268c2704b430988ec8f531ea452a832514fe29f448280c314ce101a3d4c8ed14d229543d4495991de0be408e494f82660bd2472cb5916dd113e2b388e4889b23ec24a844d12ce113a4a5c8ed14d21ea240ec5d9122220724a3c03b03fe07521bcc28f06f1251627184d88f8f1f1c3e582ee928723ec40f875d0a4d24fe1128536926f23dc1bd8963059516562ca88ee926723b4398893089e70be414984f3014a0a122bac4270ae924c647687f90ace19ca497c2e705a2146e28d88f49253017c03180f88ef302fc06082ea8c13244466f448d814a11d2048c609012212ec26288af125212343bc49298c120c4c28f84bb098e1f0447c8929062600ac45880e89253023448f89448ef318ec44488a710711c9e24d83568e3f1c7c44286528d4b023425446098a3e23d4476872306262512224c8fb092a1122227c8fb092a113a22ec45d10da23ea08bc117126e04622e5c1a90ef115de3fd87f3076d130e31d8836891b1dcc3b8830a88eb0f4c4b183d088c70cd417a430b91f20eec49483b4850f23d43bf830a81d305fc0bd80e911e90916027824484df0d0c1a0822391f619f44c8867a843b23bc05283d2812302443e088f8815f23cc057821991ee23cc023849b059601942a84155808a15da049c8bd103e02aa047c08f0125054e43f800305e903be02282f481d31c6c3bf8664815720ec4c68840812302ac048851f11ea144c28c84bb097e131c074821d11e6126c47b40e981d223d4054825d04be1c9c077815311e622c431f40e982aa03a43c682fd0c11055647b848b066d054e24683368157118c048851f0a26146425d84c3097e131c05584750626054c47a87231289054e0a9831311da0864444815509720c4c47a826f015218ec1438995116200ac3c6855d128e1a943498223066d0a1e189894484df196c49f826f04bd086614388f501520864458878c850f196c498894484330bf413f415f850e24bc141415582be055432d80bb04bd057e47a86e102be196c06a89470f19054e4a7815311ea086438d88f50dc2252c054894311de23d4370821d0b961e320a9c1531266196a4a7c8f502ae097439383131289172e17e85ca8ce3055c170825c815f013c01a40ab91ea02bc23e81a9015623cc338821d04ba1c9c4a1864d08d623ba10ec8f50dc21c6c31f42198432087419b494b91ea251c335871a815f02bc23e4931815223d438d891f85ce0972235c2fd1261118e048851f11ea144c28c84bb098612fc263846b08c6247c4a580e90d4a1e324a5c8f5066e05244a388b10f191a964a380f30d49251e17e81f50e7e24c447740e98dc2182414680e904c1247e18988f50152251c47a871b0dc202a448f494784ba1c9c4a2c8f5116200ac3348664928723d40a888f30cc2146a43dc2ef0dde21ea49fc8f50dc21c6c31f892b11e524f63fd87f3076524ce0af84b89263029413f492b81520542493c30506ad24863308694923f18fc0a888f28123147c47a86f101220234476850b0acd149647685670a49054e0a984b8923b029408c491b86da01cc08b446f88de0d5448cc5a105e911be47781250136047210fc8ff047e11ba10bcb171632085c10f82f49143104444fc0a5079915e62fe857881b3097406c826082c305540b0865a9107050417a47af8e7e1eba029c05311ed1ea61928407110629f2352c2fd050d0ec647c83b112d60eca0f9c8f90726138c1d9416591e605940fd81f28b9f0c5c184432f913e2c0c1978a690b9e23cc2c8862888031a9420088a11886314c61e87a890331a9440c45ed8d4a17b2395c4010e55116e450840108b5172635285c88b1310042c446eb913e1baa2edc8210bb50d9644f8821065e0d94614441d904210722a7c89f065e153c5c344239042108a383c8210e0d0fd644f83f48693227c1a4433d865e227c19e4347913e0d1a20cc32f1042227c20c8c7289c3227c19784e087ef0cbc44f882107ee313248bc32f113e173a2bfc89f065e15fa48ac32f113e153c5c04421913e0cbc2104417913e0cbc20b4407913e0cbc2034325913e0cbc19246f380161bca3a6c6a50e99152e352854a8daf1a9436b45d98d4a17623a1c8a10e851cf6450873c88c31004230446788023294233491391423342488c8a119a520164028652921f05b432d490d91ea0be42c941ab834e06ac17546158c2a23d2483c1b5036e0baa44ec47d12a21202405c54916e5062647781890ade15ea35fc413101623dc1a083cc8bbb23f424d81b108ed102e410840111421a945a885490c3a2dbc3538b8b08161afc21185dd182e1c2c615859718821c3c629872b18ce1cf463d8747191e1d3464f854d08c22274669858719be)))) (q (q (ReplayFast.packedGroup 6 0x9f462c46d18a9a161c42144ff8da2161a179c2f30509102e4d184ff081510064d184ff08010cbe52a8a0f065d20865078a5511bd206627f88188d67268c3594365941e295441083648a9f2954507854e8e1b268c38645979346165a19eca55067910664d18a55141e208420c44e194aa283c270491794aa245a2bfca55141e15fa48aca55141e2452210ca55141e108220bca55082d0c9652a83248b23283c2c846f3941e1bca005ca0f00162cec5a7454d89fe15322c3c4ff0b0d287e4d18c50943b283c59c4a19941e2cda4c4c9a318a525b62bc85de918b026408c43f7941e268c52a8c1f07ed135e27f86d711890886460831510fd085647c8771068a08541108838866f23fc26b82350735053e28282b9057623dc19b88fd09260ad406280c713121f0423b863d02260d041578a130d8623e44458341103e05b44dd865b10da051431d8a1d107a139445f8a190ee625b41d8814f07fa0a4a50ec9bb0cb621b431d8200943712e447c4337866e23f250cc8bd011a23e2224c5050891285e5078a55122e1644459842094231874353c6a707f1262647f898909f2284447c4a15939e1f041dc498991fe13e41c989889427103c22c4a118f822574266461782de1d5a19bc429084e14ba122cb5f0c2d081e12288f6840b0814103833693071e1c39f8712893f129c4c1849e855323fc328865307850a9615482a505e9283e596822d165d202e5a88b5d1015283609a8118941718246784a0989720ed2503c86910811e1647a82f912ce0b0a0d1c1a30f09281635585da80f7028c1ca807a94071fe43c887ec940321a4055429f91f60a7c43480aa85bb0f5449a83d685430a8416e822293ff0d843c549fd967a15245a288e493f70be40cf82d50186147c16449f98b1a088a4fbc88b08f527d61bc875692970d843f088f68cff29544778a7d120a105a144c3790511101e52a840712950ade5a38b590cfd0a7e14f82b7044516a627e85a8936f02944db49f38e6e30aa4f8c4fd0726138c2688977048527be05183cc93db1fe447643a7874e0f5a4f5c6dd0dbe0bba203c407064a241453f49e98e461932331c7910cc5279e0d687808b1723d416788f50466162a098c1250262257a2e7c3ed0fc6173a44fc505113d27961a085051141278e47a871d0c7d278605283ce93bf0fe45b78b8487230e4417549dd81be0bd24b5c0b304fd0f3e1e6896b079d13be47a82cf09dd276e1a8858887f320841fc45db9042176a30dc8210c351be641086f886c720841b143f790420fda437c8b510dd276631b857893af141404e83d08b9f173c17a49d589b6137c0fe49d391ea147c15e495991de02944ac49d191da00ec07e49cf872e1f1447c476591ea19b42e1425784021d9412b830880d701a4035827e939b05bc22949cb80d201b41e649c980a215c41ab407787ae01dc1e649c7859e1e024e2c8ed0ffe159c2ea49c3985a23624e0c7c111fd1a863e488fe847308e41cf80a10d4126fe30f8c6e934f139445f825c9183117446082f4885710ac47e49398ae21e2a15ec8f511d624e415e46db962e1b6c58c467f8a922dba0a9c8c102a519d647d8675134e19fa4dacc33186a0cb442d40d1891e26d4313405780ae03424dec00506111ebe37087ae82a711740a940cd85f20a1405d827e808323ec0208493019a11424ddc49308a526e610c80d8936f0be413f4041808223ea4dac8fb02e2010204ac0950509112647d816f08910a4e149828d121126ce04c811c924723dc1bf892306f51b9637186e505dd13b661984ed186926c647b84a1009e0dd24d7c99311fd26b647982f7035a141a4d5c757051e16e24c0c8ed125a26043ba4821972608645c8434790420d1c4aa8b0c868f0d1c5924955962e2c6458289551605268e62483970f8a23e24cec6ef1059259631c8771106f20dc4d3883892c3139445e83b68c1b181c306830885cf0b9c23b44b589ca12d4328483b844e10a4487457792ae096a1d9c10f022a0ee20a0c141025e0ee2095c7f30ff615dc09583b28ab31e442ac477b83461dea1a9c77906a5080641d899b107d07f610081fd121101fe17a83790116258403f8965017914e629c88f48f0308943c049979916323430f8c6f0d751a5647a82d10a5e0afa029c6c70c6a1a52028c05300a223ba4cac08d04b9264e1cb87c111f124b6476859f0bfa151a473c8bd0eba23c4049863511cd083e131892d04c9081e103820f0971263e3028930931b23e41dc892d07750c862748320931723d415f893b05891bd637a8b5116b9262628f8511099925ce45f8838925719cc0ec85d492230b4446dc2330591227611f88e0913323d40d688da8eab29f452a83248e8730cc3dc8c348e7b23cc1ef83db0ea61d52233c4670e851076233873c87f30fe420e43f587ea2c92410c347164d1d0e4888742888b24446704423884620842228c1c90eb108c60c47378846305a230cca108c10b9e24e88fc84330b9c39b88ec806b086401a478d830e25ca058c0b11255198e33188988313061c0c4477b818221d20c7c18f0ef51c5e38b88f486a700341a945cb8852172a312c89d11f9112e24c83010c4904fe3c688f4822323ec088813f0895261e36e862d0cce189a1f7c08f07dd174637585d08e5b1404124872d094d047e477811f127604624c2c42708520baa4bfc7870e25) (q (ReplayFast.packedGroup 6 0xd242018a49080e2aec5864577843215da55fc08f0a791cae3ff872a92cb23344b24abd8eba20fc3b7858092cb22244b24abb960a0f145344a998a06284a462c8ef118a2a6255cc505157109e6138827904c52ae61a089cc93871c8c332481b83520bac02685068413082417a47219826270c6168a1d0e1231ec3868721103515de2bb891e861b1e4418649b992120a4c16d82608c9f26e432746978e461a5a54fc8ef009e1c6c54f8a44836328fc17a41a9836206a255bc62f0d1d2ad620188b314912ace477804f060a2a8a558cd090bb11ee63dc890a8a4314840414aaf86de0c22556c04d126d1fc608d87f086f718d42bc4129821e04a41bd4aab91122682554c8fb09f2225a16cc889134218bc1fd82d8934326843e1834502360c32432c7c30f8a2aa444489a10f861f143f587a30aba0d143178864955305cc08d87910c5e219620284f50ec20fea27ac22b09fa13421b9c86510ce0dca129c4f51425054611584d50d4605a40a882530ead118652b873708c127ae38d89eb0cc923965a288e51105100e2e88a49080628621b6c8ef01720db24d9c8ef024a26ca553c10f02520dda552c10f0252248a551c8ef082215b22b0c8ed0e461dac2b0875c835306a41754aa18dc21c6c3324a9f8576199254ec71d0cc92a6e5b7861a94ef1cdc53b4461985611822ffc8ed0ac617fc3394a99826a0bd2547c407151d2a5e10c8672952b158c339449d893a23f2549cc410e192a3e2e88a48951b1dc43d1423980a208e2545c51102252a263378344880330ac6138400950f26d418a84ec8803270c200441f85320bba1a7c41f069d0fe65a883f88ffb0e4c3fe4a538e32129a41dc875185511866208460905b294c27648178f0e20b2290c521102d167e47688cb0b3d066e0cd883a950b138c01bc393006d2a0e60a8c0b1311296650e8a5892770bbc3b086311071162e47a819f0b1624ec52d4a8184661592324c62b0c4d111e1678648882b1054223463f91ea1b8438e863e93df13f44f7464992ce192253dc233059e29564b38a548acb0e4c2b2433789f20cdc1ce460d952618345484a79864a115a53bcc2b14eb310450e48e991ea06444744a7389c602341304a71940a1792360ccdd19da340c2ec854b083e0d3c51b85c919fe335c3604a6f981626221f8cb3d168a183c1f84a6d98fa323a4c4c5e5143e307c356458799fa161a37ccb3d09c21524502457d8afa2c5a1a9c013002a0d4a211c6f908450d8e1b184228e0f1be4383454d86c61c1a20fc54d083d10562a684148e1b26243864a31931231a250ec98918cd0fd61fa8a1c868f0d1c50e461b9716186a50ccb231431243e113890e8ac3158447649fb946223d24f8c23f13f5112622488fa927327c447f45a98b5223fa44ec66f1271200e44e88f48f1b062c3c64437885610da399c7331005127e24f88ec84731e443c540bf817e08e2058c0b30161210e421835082ab23bc093815494d715bc2fa49c784921974280459f91da09243ae859f093d0db6238836c922b06444e345db922a176a532cc2b1881022e04580bc91971ca438c8500903715cc647881a9007200c46548c591de258c4624a6385fa0be42964a6196de1a9a52fcb51056d153e31d825c87f3153c1fc4a5d8a7e138c03f4a5b91ea0b3c11982c494b31c3c63d8573191e25e452bcce711f6335c0e6881894871644307480f91ea0be411f880e8e5b1cb4476482799da340467e86d18bb2172436844619312209c4bc432b865611822fbc0a70bed287e61f8a1e8c472a4c5488a430271161e2a585c90a9a188c20f8587069d2506208894094ab0bfc164440193121002529c3171369291652288ee8d571aac2ed4117822e23ba2b6c56d11dd045e0528305022d29462228cf087d701441f546ab94721aaa527c5790b2901763aa840700ba299a2f7c8f50a5e17ba277c2f909dd0fc62a48b6e87d3320c64283e907e22422526cb890c35292e67c88c119f529265908a1892830e7c4a0490f82ae243a2bec57d163127be1cf89ee851702741454a47987a287a522c30507cd290e18b860c86e70dcc3ae4a4185261eea178c2f1063128fe03a809f08e928f66318c76921b23d4061890c928302841e6428192ae0a0212fc25f1282098251dc591168d28e62c8861c8b6f12e42db4743986630d43a187b51215173e6418c8507e6173a200c70d080128de31185868b9f1f9c2e74a35987a287c631438598660e1461a46cf812e0f5210bcb171632085c18a86ce89af182469a84d6946731dc48945b787ae0f4c19a85b691072e141fc407787ae01dc4414997814a033240dc9790e8e182426bccf11a02176426b405580a20152193c33b064d15fe2bf85da90331d1c304881b10311a4e36386350d25210e6328c77132e210c645456d814a045a2acc56d0ab128c639f8615133219321fbcc0b07ed1ace35686b2945f045c477469b8f1216e22b0c5610bfe1a6a516c5970e1e15ca512cb03144a23ca515c5a10869289648b8a2485070de41414a2991ea089447546d18a96188c3684a2787e60bd41f6cc8307da3212512c5910c5118de0c3818b0c6e23c23b7c76f140d1b5614987568d9f1b3c36a83089077055c41d4a238ae20bba152cb65054a2d9a510c1570cb5283e18a8308859b23d416682ed0589268e4b388ee91bf320c1f48c849087) (ReplayFast.packedGroup 6 0x162a2a2c4f90a89218647e836108fa124c47b47b78aba2a32369c56710c11b260bd811b0ef915be1b0877c80132254004448391e615bc3648482863b1edc369831c95b723f431e87e0815f02bc47b492591fa18f423b41f791e607d449281f6941f03fc507820887a30ce41ee83d08adb0be42b64ad39116044a230c61b08c1282606c8a0886db02341b64ab991122bea054c0a9076d03362848ab915d603324f6c0a5051126c647b8411068226c22c0cb51056d0a9e3ae80ab11e20a9c2c04281850209fa3bec6690ef924361b0863d0fda01ec4f6408b813a022a2c8c8f50b22254448648db856a0aac130407391de13f405283050b42046403982f4918f1dfc3474885859e236a2eec8fd06be1772329c7ff118e22143948652958f23f421484768ecb1d940154ac18b32127a50dc02b11fd268631e89368d8723ec1a086c2810f08941688086803f007c00c89930f82286c23a49538ace1c8c2ef47b385de15c43d9452782fa149a1fac3f5162e0d1c1a48aef12a62c623c5c89d0f150eae4d088f887530eac1d44923924623ca092c11b024929ee0be8af2918b1814462481b903623ca52fc19114f5111e11284468843108452f4975802225d21c2c38511ed270e4e188f4866f0cdc47f47df8fbe23b254fc723153d2ae64698adc953b128455c4a89958223ca34bc69711e92a0654e88f494a719b454449dd950223fa2b2c56511fd150e47f85430999193632688f48bdf0d842f740bd811202f2263c4c7156925ae00e801904112536011801f04111f7e3008a5286ff02943ef404986fe01241ba448191fa11dc4a684808c5718ac1004887903e22fc3ea40538e46014a2a7c8871172153a18ec893063902d605a896a90df22e4437483983ea22bc4ee437d91ee0df4492837e8a9f1cd432943a98ee60ea42a78838954b23dc0ca8361093611da161c2190e460b0a550c63b0c62098a320c6410c56205a293c8fb0c8e2bcc41985268643121c1904a9f843228a22d2c8ef0ae216924f5c6e1117e19424ccc047095d18b6316844e8f171e2c028895b11ed265647981ad09360bdc491492984560a4c131492383c607d40238ac6923f1dcc1dc48af83ea00fc1ab464d8c9a266429641ef929207ba400c3e1076d1de611686e10a751d8e06c828f12020fea392c8f7008e24a432b40538cc2014a38bc86511ed03a647a86e101d227aa378c8ef08220462327c639117e20fa0d5c2eb035601340fc45ef86860dd2259c62f09650f3611282cf0a7d0e6e00b8011073613f41e6458588261fb2066c0cd05e9131e5248628898b10c421984cb0bdd12fe31e829a89770b44271823313290db611984e301b10d4e33183c905dd072647687f91001057e1bc82f5039202dc0af431b811e0234292430382c607d406f8756826724ac42b40a980b612e204bc86511ed024626284bb097e131c28f88f50f8222bc3e787d11162229c3bf8ad311da024457a88ef026604fc38d88f90de2247c31d835308d605c40548817061e0bac08a809711ed04ce28f88b10f9e1f4447a877f0cc904563b988891071024628f88f511621f3c3e8877f15a623b43e088f911e602343e484c5097612fc26388f70936024447988f70936147c47a88b10f9e1f443bf8ad311da1f0447c808d114e22bc25d84bf098e144c28c89770cca1c5c2c28aa106061c9448f8a73080a18ec14887c111f2023406c874511ee080444487630a0220e418d88090ee60a4c3f68adb06c201fc57b8132812323bc027841106a62bac048863d022a0dd419d8779153e06a4175836d004a0bf432782f482670e2c49b403380ca00ca08acaa5061604cc08a892287030e041494b0187ba0cd44474aff817e1dea57ec3610fd92bee31c89728ef718f43bd473d91e61cf425c435381420d4a57cc6e105de1bbc31888168e7b058c39e4af595ea23d257bc2fd008e0a8c17a4af58f0e170a470c8f3032a126c4704af38c8e205a27ac7c109ea23fa578c8f30936013c560409788620002039c09700e60f4a4bac1ab12e92ad637588f3160a2c3455a4aed82e209fa575c01f0032026c25c83d28d9f23bc04d86cf023d0e9e47685a30fea129a03ec09f00fa0ed21d1c3a3074d04963be82ee817b0f8404d812501792ba602883ae94bf101c3758b0d1492297a573c0db0ca90cfe47d833f084e1122572c7c111fd2b8e2b388890d312b8605380a50b592b7e242847a8bb72d442ed465791ee0ddc4b4837c89630e2c2584211810a195a104cb17163218a4479821104112b7628480a50b412b6e4c983dd06152b6625c830a91c307fc02381e28b2323d4168822511c1106659e8b510a921062270c4070dd62c3452484570b220fc459e84e10a921a9a546c88915192b5e3bf8aa08c1705bc30549c58b3627123dcc7b50f712b5639f87a689eb1f143e084f490b70e3c42d4a3f947e0a12569c7230cc92b4640f88fa959f08b41128286959b165c38747bb84561eea565c7c107412b26317882310712b1e0b182f490cb21943e088fe90cb2b1c4bb8864870f0de41c382928ef71dec1754ac7958e1f0447f4ac790ca109416c88fa90cb1dc43e0886485b322243f98771061a1f043e1876105b12b1648d8034958718bc08d4a838c6a21ac2de42d98f8a1dc416c4385948e2a0c1c2832d054a2812560c3050c652ade2b38ab69577))) (q (ReplayFast.packedGroup 6 0x1d742bd81d30d722d444058b67144a0adc30d84231a6623fc6848c970f8227ac59e861d0d4e21d4605872081a705e40bb80d3087210dc00a8011019d01ae39487d10f9e22a44c1405381be23bc06a88ff00120abc15a826711da23dc2158b1b087a10fc220805311fe10fc3238aed014e1694015405380a6214c44988ff0f8223e4477873f0f9e1fe450183970a821fb43e884ad06c2260c45a88b910de1c6448585950bea029c2aa84750f6a0f8a029c8fd04ce0abc15a80df01aa23b447b82bb087a10fc509842908861104477873f031210ac15c827f00d61d5c0538ae1020e1654574847b0aaa17f4204888b028e1d7443180531116190a029c57900a6121c14943e387c61972321c76d1146210206ac2b501aa23f40fa8581927223e20fac8fd11e623dc432414d915e27d20a4c5791441035606f88ef01aa0aec13382b911da23cc47b88fd093610ac3e78a030ff21f4401585410fda0d8423d888b11da1fe4292877f0e46163c31781d90c8617fc55740d591e623dc06f8a7d11fa126c06a8267055e031460587cf0fa21dfc0798107062618cc028812481e70abc15c82bb064a23cc47b87c111f223f406287d1072e12d424d8a13192e0ad423d81490ff60ff41ff8a8d06260c7c367852f02e203d43ab81f5061605340794149857623f447988f71636007c55a86eb068e2d2c405800b0dea1c1c06284b5018e1444699814f1a1210ac63782b5055e0aac47c808d11f22d443678a150ee62ae43b189fd1622186c2c040f381e60524484401f813a007a367c3dd0d35160634d80210f12335c47c8c5b04fa165c387857314ae25e46478c7b143a29946058736896b23cc47b849b05720abc02388af0c66041c40b40d581be29f419286eb068e002c55a8b4b0dea23bc0e6826708562c6c6378cd70a12130421f89eb0b8234cc6738b3d1016160447e88f71636099c26085090b8223e413e80df14fa0c9455a86eb068e2d2c21589eb1016316c699843f192e002c37a8d0918de335c15d82b9056a0abc155808d01aa2d444fe861b08461b3c15582af056a0ae421584c10a1227ac47b808d01aa031406380b304e2041c175826101ea12d437486e7102e12e450a87fb15191b3e5958b110b2e1c3c2b98a5712f2323c63d8a1d14ca302c39b45818d9e160430d8423192e34245a885490c3a1a9c43a8c0b0e41205e47988f70936006400e8047132a00cc49b40df84ce037c07b8967062623f406580c90a2223fc061894511d9037e061826711fa23b406580c9130a144447f88730856142406f8223102e030c47e80cb04ce032428888ff11da037c3238944902f1f3c50185410fa2205c4198b2e928b280c01540df91fa23cc06f849b11ed037e13380c905720abc47988f70822013c06f837490e7099c58d82b510e6259c08580f7114223da06fc0df020d21ce05989b68fef10ac0b884430cf51fbe21584c113d623e404682b5055612d44d78a0904ba03d4056852e8be7103c48441d183a217cc3ae85bf0a12088a2d7c647031223bc2df8509044621a43ae857b0b5e288a2a2c4f91289130e2a288fe84cf099c47b42e78c76130c4d4883c84cf23f415d82b90fde29ac47e82bb05722ccc23b8493166229ac3e788fd05ce23cc13387910a8200ac259426784ce1fb23f7c8fb029e124c47684770ff22bf2341c86b0c8a0ab2280c81f0eda0dbc503863b134d0dce0538a4e84cf1f3c40f88f3056a0abc3fc87ef0fee267c47680c30fa223bc3c3873f001221cc280837303a215c42a0802b0e26191c133868290e723bc39f8223055a142432385bf05de21cc3d94b33966223cc1b0835d0fa21f3c3f687f911da030c29788ef06261ecc177855c85cf2cc447982bb05720b9c1b0835d0fa21f3c3f687f911da030c29788ef06261ecc177855c94d70aec15a83a086e723bc3ae837314d52cc615d82b516622b2c47c4b3191fa23dc15d87e106ba126c4a587fd055e1f3c3e887ed0efe1fe447680c30a5e23bc189802b024a198c02886328ffb1ff447f4b2f8a1213f43284b2d82c607ec0fb4b2b85221d5a230cd330b0211820a8c15111fd2ca644385fd14410d363c8834c960f011c0ff81f894431c7458342799442055c13c4b21964223ca593c171040607da592c8f315e22b6a591c8f302d62c8625083568a8723fc27d8542963f05a43bb464995e2259a321c6430c912c7602881710d6a256a58dcb1d0f922c6a58ec7bd11f12c6e47e82b512712c563b68308962729f447786cf15a9037e059835681ab035413280bb01be07da588c8f7183e26d43854a6591ee307c4da8a64934b26943f646998c721a62587c7f915192766466876f13b216f227bc28f09ed2c2e5a882b6942328945084b098a1212d241cc8390ead041e083802f05d52c1e2ce849e95ef16741844a0d8efe113e4448639089d010e47780431419285e47f82bb056a13e44ae84cc90b7081449140d581aa02dc0fb480191e607fc4cc462d8cce18b2347c5670d1d1b3e58288f311da299c4828a168caf23bc20886cf10b6195a165c045071e0b2a044c8f90112200257ac639118d0b5e16b82c881d31f3c3e888f50efe03a2579c7d10f9e1dfa56bcad711e91436035850c8e4323e462d827d0e412b7628f813e951b046c3f6432187fe0c821ecc39309720f6244ac73f05fa0f9a2c5c8f50a3e) (q (ReplayFast.packedGroup 6 0x23e202bc7cf130500be5a88a7d064a1bac1a3800b0a921bdc59e8b491a1223f4017800711de307c64b801708262c6c63782b505560abc15d8c0b00ae0d8408387c1062602cc05688f918b606244d5827d11da29a400d832d0d4a04e412e833d0746131c392806a80af104c02485b913560de402b80b703ed01ae197806a83ef1a94132402f800e104c017851111f905860038413005e07dc58d80070826264c15a82ab055e058447782b9055e041c18980b3005627242b7416180920f5c0b0871a83ef23e4572851111f905861ee84b913560de406ac0b704c60eb4132409f91da1ffc3b887750bfe093c1844017802e124c47e4017813e005c21388fc802f0aec04f8017002a0ae449240cf802e004447f842d0739027e58d8341000e104c04f88f30942033c04f88f309420d040038413056a0abc06a82af0572027c009800711e62c8c47e84130012014418982bb0fc215bc01540d5805e0bac034860a819f23fc27c89cb019e10bc50b40cf88260bac017c02f01a9027e04f80cf05720aec47e843f15a61f3c3e88161019e07dc0a788ed08a20c4c0c4445191fa027c58d800708260ae415d8341087e18f428289ca82c323bc0b0896688931c1437e8448887f124c23b41f791fa124c04f82b905760d8423b409f813e2c6c1a08007082610fc4e5800911f9033e47f80cf084a23f2067c8ff09f20ad415d895d0999027e15a82bb03ee027c47f84f912ba133204fc09f019e0aec15c81f7005e0d0447e811311161f3c3e8845102c31e1c4c98b1b029e23b43fc836106820ae415a831302c200ac44e89ff0ab6014432b87a488a32c6c003841305d614144e540cf819e124c47e40cf83ee0ae415d847680af22dc016810903ce015402b80ce80ef01dc22844618f92264c4f244578e12307c61544498f9e1f444bf4443809e126c1ba444191fa126c492439b8822029419d839a887b101c22b443982de2c82078c0f10241107e479816f124d102e011801d15b223e21f1cb0d1491060e0be818103061b9c32043d3917e141447d881f165d0ebe11f88e885b323b42bc85d685a70bb417d8908843f10ac40f821e856f066c175429996ba2dca14bc87710f2242a06bc8ff047e150a04fc2b911fa0ad415780d711ed01d603a809f07a507de58d88fb000e104c47b83410a0a272c00488fc8313227401540d5805a0dd2004c8f70852261431e802d075d001e47e81f711fe0a5c219843112ce14bc00481f711fe0a5c219843112ce14bc47688ef084a23ec06a873f03121d742158007057623fc27e88ed0a4a22244ee88f90b3616f4317811b113a107a14bc2b505760e840fbc1f711da001c06a80c311de053c47d829900a507de47e8a0303ee23bc06a87cf0a822b52133c40907b60b720fbc7c111f2001c1a18b1b014a099c0fb86e90dce2c3a133c8fb0a0a0f3c20888f683ef2c6c05280c90f8223e406a800706860ad415581f70a120f3c20888f683ef02941a1899303ee099c20888f684cf1f0447c83dd1326207c0528343079e227c5848b2f05321f4458788f7062629ec293863d15421274024837883ef0f5420888f683eb140418441d18ff61f4454641478db6283a079c5111509035615782b9028e035440f88f7000e0a640e888ed018629f447980c50fa21dfc47e886511f2302c15d81f500a2011c09283130dce0b4c4868adb01e621543f741f5828e23dc47980d511fa219447c82af0572207c003829903a223b404680c50fa2264c44d82bb12b602e43198171121a2b6c297831f102e03d454684b90ff60ee20e9c77f0abe07dc0288171063e04920e8c7d10efe2224479872314062c3c2a0862f05a61a3c5938ae282f32ca44764177967a15242bf414791fa0ad40fa858081bf168c2ef40d5855e0ad415c8007068623f447d88f301aa112206bc8fb11e6101406ac8f30c1601a406b400785720ad41578267000e23ec06a88f30c1601a447e80d7930a00b428340d5800e23ec13380d701aa23f206bc8ff084a23f206ac00711f6053c1338429084e259c47688ef15aa1ba43738b0e816b2a4430680d70a0101ae66b8b47048a1c1c230870b1459001e00388fd018e099c062851111fe037c47780d50f9e014e3318541096600aa003c0df056a0aec13380d5000e002447e8425085623bc39f88ed03121d7411185091156159416c88f8801323b447785fd0ff2163a003c2af056a099c06f80d511da23bc39f842b11fe014c0a3868302ee142406f88ef11da099c21580d50e7e0624029814711fe002415782b500d6001c12485290c8e07442b8802a800f2c6c47688ff0f8223e413e8c5b04ce037c47780d50e7e0624029814719ce002469982af056a307c47b8d0918de335c2ca85f5014e16fc05a827f050a0ab405d875d052a0c542d989b501a616c43548007192e29f419286eb14ce23bc4768905067a131c1a38b4b1016002c37a81cd0df61c745898b3d168e183c605840a800f001c3df84a682ef19f433a88690af216543e785ae828f014c47f82af056a099c06f80d511da23bc39f88931322051c2848177014e02d403582970bea1ae406985b082ef224c477873f0b2a16b414b86af0e5222a4389414781aa26440298ce704ce037c4768a7d064a1bac1a3800b14ce23bc482833d098e2d2c37a873f031207342158b1b18de335c33d886b10d2) (ReplayFast.packedGroup 6 0x186c211802d016a2842034ca250c3901963e088f88007000c47f806511da031c062851111f900b662d8c1f10ea115c615859711b200b2032c065000623fc47e8431086614bc4b38a7d11de001c404880d0856005c15a82ab111201a4035893911f101ae47d87f500d61c7439985a3074e1cb44ec406b8fea2414479873f14ce2c0c47d86290cc2120c3b5856109c22af42de8aef09ca18ec3438abf04b901a60328b0307ea002c00188ff11fa10c4219852f14ce101c375896714fa23bc482833d098e2d2c37a8a25168e091415a8b1b002e23ec585861b0846001c60f8809101a325c6848d35085607346738cd718de0aac15d887508ae30ac46c870d005a1fd408f865309ca233446180690b7a18ec12e808f0fbe1d0c2008c0b182500b666b802c80d323b42cf88cb0bfd019e596803c80cb000c15a88fd10ca24e447c405987ba23e201ec4fd0079015e251825280ab027403a8284807b0e4c2db400d8676042c16e40038f9e000c24e801711f60ad4155889b11e62224330800d0df61c042a083bf0ab2198c47780c303ee1494498831b03b207d2006c0030856226c4798661111223f400b88fb000e0ad4155800d0006226c479801711f612cc06188ef0cc600aa006c8ed0a4a00343fc87230ace1e9c04788ef0a9e24c449587410e72140406580c905c6092442b851115c618ec31a89a706120c74154402d91f2316c13e8a58801b23b424e88fd1112159c24d88f30ff21cfc330858f0a7a0efc2bc808f0a01000e003802d019223bc06288ed00da01a40338311002e23ec58d82b9056a0aac157803d000e00b406488ef018a23b40368069002a004c006842b002e104c58d82b505560abc39f8057015a1b8437386fb00061424456828504fe034c05d81068007019402888ef11da23ec43588690af217ec03584c1086e034c2e0843b11f20164001804709ee041c3ab814d06f1000e028886b11da23bc43485790bf60154001875d039e127a035c8fb10d623b447788690af228ac001875d039e127a032c26f07aa27bc2e088f907ba0f840b082f500920d840c44057805a001c06488ef018a23b420980570bde06243738ad480af0abc00382b5002e00b403480c511da0324477842b0622202440688fb00ae001c00b88ed1012203447d886b10d2232c3fc87cf05b2260c2ad854080af088c28488cf15da0ab444980651152027a01ec179007a200439188890ff21f3c280877f00ad00f6209806b098200f448c406b882601ac37089c107a605d2035c80d101223b42158413145614242e088f909720f541a1833505ea01ac03f83150fee2c243ae886b10d2232c3f486e705b2155c0154179860623ca0bac5b711f1053625c833507a9041e0f38174815b001c06488ef101a202406288ed00d20c4400b82b5055e02b41a1809f11f61c64465872904460f0c284889315da0ab2056c0c911de031447680670622005c47d800708262c6c15a82ab055e272c59783d31612269c46d87eb0f9e18ec13888fd0f0e29ec3c5802a813f1f3c4c140658e321ca4485403d813a13042648a3e805f139445f88bd11f20de401e807e805b222401783430856005c15c82b505560abc131802d06c2041c1b88313016602b41ab88fd0866093c4d3831a805b00bc07b842b002e23ec47e802d005e0cd407b896701660ad40038413018623b43fc82af0ace1fac3d282cb13d900b6477802d117a027c2198ae4805b0194476872314ce101c375834700160aec58d88ed0ff2241462d82b91a12302c13e802f066a03dc00b88fb039a339c66b8c6f056a0aac15785ff02f22cf45a486f5192e1f3c60f802d0f9e23ec059814d00a500b64b382eb14fa0c3c016833d0a82131c589880b07e21c1c30d873708ae30ac2cb870f0ae61d1c1978b510a9218743538c130e4223646138d33143a130425e8c7b191e25e43048cf11a0217642a58415146e172467e8ced19b616241a88a47065a16e41bc803c865f0d5c39f87a684c71f0447c424f91f623f415a82af005619bc2ac824f11da1fe43c5855b11de035432882230df624ac3ae424f818623bc33141f78f8223e208fc96711de027e3b888410ede001c29788ed013e202440688ca81ab14244db406b965620e2032c02f01ee14bc059831305720abc01589c90d91015e476868f06f6163a01ec0b704c500be5a8802f0a1210ac26089eb167a1bcc2a486f70f521bac1a38b49002e170462d88f9163624d4003841318de0ae415a82ab055e0aec64b803d005e142421584c113d6170447c8b1b126a001c20982b505560abc0618065126a104c059827112ce041c085833105ba0f8402b804501aa0bd2032c757051e0194189811f008a12e44c983d480cb104c4b3810706620124144403d91de29f44c982dd07c20f740b084b900ca0f741f08c1f04fa1bac4da84b9009200fc023803d06c2041c4918b0315220c4c5868189098e302c684806a80cb22dc1bb810700ca0c4c49186630055058600d828f01aa0a2208fc4c10b8223e458d8935000e104c15c82af06ae0584476800708260abc1ee88b706c2062408f88c50e4624c20b0c99307a9015e2098374805f2c6c15a802f136e2284059810b12cd00be47e800711de0ad415781f702c223bc01786e10fa2015a017c02f11de001c3e088f913262c020fbc8f3096a1a6c4c987c11602))))) (q (q (q (ReplayFast.packedGroup 6 0xe061c0838688ef207c47f88f9072611da244c3f9101511ee47b863d0b060baa23bc81f11fa23e413188fe81af23fc28f80d688df23d433789fa84c713ec115826288cb1cc4369445d887a28e21aec55d06b90f9602783e488b31dc455544578ace1fe43d2445196a21524224cb5915350c961928a491432255453c44438662034a21fcaef0c522a3a13cc3c3147618a413c8aee86a30fc41fc86f510160d42033c06711e5033646980cc867b0cc419e443b9886287221bcc43146110be621870c885b3104518442190ea115a20fc8751859101e39b845688072dc444143f587ea2d22200c3f51695002e1fa800a868f0d1c5a443f9868e2d2a1f8c34700150f66410860e87ab208430e43c390422d1a1dec4070ba10ebe20386ea864b0c942e840538f9e014a055c0ab04010eb625f88fc874710841fc431d863a23d208fc7c9023d07de41181f680bb017447e406580ca23ca02cc7c900b104ce09988f4803f1f2400f43a193d623fa1ceca2111d90dee464871e86ef15b4477432185ca0c821bac17d0d910d8e3e088fe838b0714476406d80da23fa0c1c8290305089e1138b1e80d70b4428f89e700d623da1aec71b15e90d465268362869b2d442a486f686870c9455a4331864a1baa197c7550dd50a665a8854905310cb6597850515a10c763368614860718ec41b42cb8ff2269215fc647063d0aee22188f6846b023427182350ce10ae624c845881cb008c07242b791de013c52242b591de029417c899708dd0abe4b88631108e20fa09fc2fd05ee04fa156c8ef01860be44d941ef91e612840b7824f060a013c0f742ab91f20e4c56c42a9917e207c443830913361e32153c8ed0ace24aa13fccf919f621f422e814684f32134479408b85220f84045427391f60cfc15b427192ba09be4c988fe84c7138c0368091084a136212bca1f183e1ab202bc30700ad094e47e81b70535093e479804f0942107a126c3c50447219447940ab8c5e02ac0fec76905dd07de435862a83ab109428f81d483eb126c47e41e791da167429241e585c214ea0ecc97b15510756119814c83a723ec4c28896839f023429b41c590e2151a0c4c17f02f622242ae88c682eb000c296414d8726151208ac1ef06ad042e22b8c0b0e6d039600e833507b101762458ade8073049c022812280031c8c00080d30dd60c942038a7d14ce164447e400182162bbc391800111fe017455a88f504320ebc14e88fc80031f24085872311ea2bbc47b8219007223f4482821902162bbc34486770e46053453e86811632292419286eb067a299c47a819111ee05d4482821902162bbc34486770e46053453e86811632292419286eb067a299c07288f70936241410c810b15de1a2433b86850d161c8c0a68a7d0d022c6452483250dd60cf453385cd0ba623d40c8833b0312104c20784090b2a029c17b8273044a2a7c19f84f701d6145c3f687c113261f4447c84b7069a046c37781fd091e229408a883f000226344368465077a12e42588a40831323dc1ae833b093623d4083837d009207ac0f38a290a3a145c112816081cb23dc24d872311ea064410c82f704e6089454f80e50a5e147428b81570ebe05a4232847303aa251c0ef8161126d05d647f8233053a0afc52d80c5018e0794288877715b500e655a8325080e1ea453e8a670266013c20888fd0936041c118822f0a5e0bac31e803912e905863ab837902a30e0c1c0414d829a23fc2c588fc829b23dc208804f11ea23f424d8107044a23d4099896706260d34015413383220b1a092c791113901664e787c100b20b7208fc9cf0f820f541f088f882270c4c31e410791ee0cec083410b88060c9453e840714ce1c8c2c888fc820f0d741ba40d391e62c0c31483e2816b1c8c5be880b149902b647981911659027e099869080db134c4bb84d080cb0654393402d89121244484400380da1f04001401784ae093458a8840800700b4001806b00da1c0c22440038e4600b447c8567002e23ec001802d00d601b447e82bb0572044c44587f90f9e019440f8b1b056a0aac003809f09ca273c3f587d1114a228c3d189830ee620d441888ef0c221a3c137896704f2228204fc003005a01ac03688fd05760ae4089888b0ff21f3c00387eb0fa21e8c3b98611013e000c01687f905760ae4089888b000e1fac3d2801711f601b440f806b0ab2227447780c312560a9a04fc5410056260c18989a280cb1fe440f82b5000e0aec38e856900ca18dc01587eb0cde156444e855b0f5623bc061892a80eb150456a406d80060aec036800305760ad4565406d8ffa23e2035c8f300060abc15d88fd0bba01ac47c87c102a101ae00182bb0ffa01ac47987e1005a23f43e887cf06ba0ae4089888b056a0aac00382af0e461dfc389806d0efe1c8c0e985eb038a2adc092406d91de013c52a80b112b501ae47e82bb000623cc3f0802d0ff21f3c1ae849b000e0abc382854113fe192402888ef0c66178c297858e80cb139445f84d4805b0ad415d8003074200b447687cf0fa21dfc47e80c311de031400b88fb055e25a431e831300a604940288632805b2d4400182bb0572044c4458d09163631bc00b88fb14d223b406188ef14fa325c03287c1080e1bac1a3800b056a0aac23b87e1093a23cc581873f0f5e19845868b3d077e131c54285491692202c4fe8d330dee) (q (ReplayFast.packedGroup 6 0x1d4c1248b01091a07a20ffc7d10f9e1f320f9ca430b01065e0cb86e111f216c447e41e98bee11d20cbc8fd00da1c740cb851f0cd5065e47b8197000601b438e8268832f07a4036871d04d223e41c987f911f613f411f821f09a22454070c71d0ace222431c84cd032e038457b896c83d323dc036871d056e000c33541b984ae318a0d2cb0d097d05260c6814883330144354820303c5065e0c3818b0fa906263fc8a0d0c5a1da43f841738dc223fa08bcb51022d050e47f86e1027b0f4c00f40798d522482036c8fd11ee219447e88f70936009c37088ff0dfe1b7c36e822d0d6e0bf438e805111f213f41c9813100da01e40ca85b311c2275420482cb00cd04c628c8a98825b291c21b41218e3a22ec402411d907610ea08cc0ff0b8d00d66098034822f28ec2c1410f9476290a075cb45089103860dc81a10d19037e18b855880cb1af42ac4035883e150a013c065004e00d42f087f90f1e254c2cc8a0c806b23f403283610d6e0bf402888ef0ff21e3c47b84110366037c47788f7082206cc14380350b32026c09886f081bf000c562406580ca009c38e80790e0603a447f406580ca17ac29b406580ca009c35b82fd0e3a014431c87f90ace22240c484f901c21c0c4d287ed05d2037c3d685670ee61da414385990baa03ac0f940ed982625e420f854481bf06ec16f852107d5019638e85a30ace04840768065150101e631c84f880e7029427e87ba80cb199c1a240278d6e0bf438e8051004e1fd403983610f221e3c47e8195021e23ec466877100ca178406f87c30f3224ea032c8f711de104403280ae80e7009c03985eb02e501ce01387f500e61adc2d180ed07d611a43a785850e3a01443f682e900f103b638e819d0ab6048454040798d3e045c12c83a680e706940d080de80cb026c517811912c60e9a013c27101da25240138073025a014435b836111fa043c47d88f7093624dc17e806502e21e44403837b00f21d1439d85eb0f961d843ec87d70fb619ec43387b9138d01e602886b706c223f408788fb11ee1e4440382fd0e3a23bc075841100f20aec01a83cb062a246c08c875d1636258c54086730a2a04743cc87970ec207a441e412d80a21adc4a4836111fa23dc24d893702860bf403288f90ea607fc09680510d6e252447e810f11f623dc17e806502e21e4440f802b130d04b647f806709fa103c23a89d504ee01b2087c2fd0a0d03c6309839c80e703c447f80ed03f607fc013880700a226943f684130bd601ca078c027100e23e4076875307a626943f684130bd60872076c0ed11f903ae07580f081db1adc17e80510b6623da03cc1a5152901c64448456804f23f402886b7032e0bf408788f900a21adc076819900f2009c038875309ca23fc3fc87cf0fa226343b9893b0f361e6409e410f8a0e23ea038c2fd11fa16cc47b402780f2065c076819911f21adc38e80710a161d4c3a883b70776043c47e88ff025a142404782fd00a2009c34e88ef0bc2023424f450b91fa1adc17e80510b6623da1d0c8ff103e0e8203cc07911fa126c47b4089946e34242e4407191f20f8403883b680f323e4271871d0d6e0bf40288197095e23e43a987f9076e0eec0388751154e04a4209856480e3023c17e8051011201c403c849f0bc21bc447b4197832e0644540412d91fe0e843e886ee82431fe417e80510a16177c2f088ef025a030c09045b3832a15422d8c22b127103b607688ff0b621c0c07440ed8b6623f2070c7f905fa0144047850b0bbe038407685e1024116ce47c871d0b7e1d4c27185b3076d16fe2d881970d6e0bf4028855111ed16ce047808d0a1516c654081910b6223ec47e86b705fa014428345b191fa16c42d987f911fe10ac54082fd00a21f4447b8003163a0f9c4b885eb151916ce2d88a8111fa10cc218897703220bf44428a5f000e17ac47745b191fa014454082fd0b621adc0288a810a3e2a940c888f905fa23dc2a88753131a1fe43b98ad30f4516c647f881f0fa223dc0018b1d07ce25c42f58b0e8b5f061c0c58193055116b65be800316f514a62218b0311e629f44768a67120a245c29445a596a21524355459f94f21cfc53f443b91ae10ea2cec54911c9160e5ac85818a92277a04ccb3d098d02564778099012915fe30f8c6f18ed0a1617e82848adf1f4456b445991ee124c22c45158e3a2b02037c1ff008e01ba06fc71d01bd04763fc81c50ab61f1a04ac09502390b5e28a82d682930524476456d982a17921c8c395072115961b087ec8a6b08a429a4561892a27322afcc6f108515664da88f68aaf14f4217454f8682141420889e08a9718a453c8a388a8f051c51c4545991e31ec2a1c43b0a7b307c613435591de02941aa453b91de012c1f3421181460e541084025836e009229bc7f90fd914a651d86288a4f192415b44fb8f8209c4261403f91e606b446e803f135913e6444868e89d71ba44e144e1814a18844ab8902877b0ef45248a1912aa10f208ac11511e5134627288bf09a513363b68a00896f12dc47944c7948615244ef44c191de29f44828916897f29244598324896f0f841ee885a896b28e445983d48963139427588f0894f23bc182891c89230c9455d8a7e891f23dc31e89b08597046c165447b89f20d044a044778726098a1aec88906b911661a0841108f50e1e411847708b10e061c0838b06f1) (ReplayFast.packedGroup 6 0x12fe47f851f0466138c2d442639a1223f41ab8cdb04c60cf447d8ce7093e073441344bd867a0dee1a6837a896f07cc314449f863e1d2c0e68ce886af336c19e8357039a0c7c24f435791f633a40ea874b19da091c6818356895f0ebc06944a392f2119c1a68a51093f091c680835786ae0d3a24bc401101511e6676834f1a060d5a1c0cc6f04fa0e02236c211069d0d76609825704b20d721c0c70f07010fc601383f111f911a65058d010bb21c44489857319b60d346768586888b128c22244498822029401c4205840a266425c44458602284a163c0c3058d10e636c84ae882b14bc01243d987b20ef21f8c8f5047e274a1d0ca0b039a0e821f5c4ed14690e7641d8c1304ae309c2b98a470e8e09641ce43a18e8e0e821c0c57307010f96544863d015d0dee123837a87b322cc1f143bb85ae31dc2b982df07750f2e63b818514690f0e19288b302410eee3a3897909ad01e638788250ae601e21d0c2031a020e8420a439d840625e41ce8414874317640fe439d903a07f21c0c82507010e1e66d830687031d1c4bc824714160dee1a78d0106ad0d762b989790e8e282c1238d01082a0d5e2ec8210869b11143a4433d888a33ca18fc6090e910c1e3048cf285bf31f464842d798f61c52158cc7b19210abe1f886f6852f1bcc37b429587e21bd2005c00b0de909d637986f4848f34cc3a6421f9a661b5a108cd3309fd080e69a874c83fb34d427f407780ee23ea030c06111e502a605488f883eb0c1c13a4131892e04c20f3c43911e507460bd835c82a305441c041c193d223d20ccc4eb11e9065e2d888fe831314a4477402586be00920a7c229042105261ec83bd0785048619e8a488143165c388406d911a11f2035c8ed0ac6087a013c8fd05be009c035806d0142109447f842b15721dc447c842708521ebc0a782fd00f6206c47b40a191fa009c215806b084a23fc03688ed1112048455c8769117e18e41008567029224cc0e480a1032e180c3008745052d053e38d842511fe1b845798712814323b437085250b321f4a036c8fd004e01ac21482df084e23bc4b382ff014101ae0a7806b0f8223e2035c14f033202343708027085622fc138806d00d623ec47e82df035a23dc24d800310ca222457d877303121ebc17b8a99038212f426582d7096e0ed20e0c1e7095906260c482de8333053c013842b117e01b403581c111f501b647e814f11f6009c21582df04e2147c1d0806d138211b428b851d056206b447b8ab30f5e12dc3e887cf0efe1c6c3708713117e22240f381f5055e17ac0e8406d91da01b4013814f11f610ac45f81c08313000c15b414f91fa053c38b88f8829f23f42d888fe804f009c20288f6804f23f40fe84950312066416f81ad070e080c0fe82df004e053c47e8199035a0bdc488420387422124327888b08fd07f60c4819911f601ac0fe88fd04060664542420391f2219447b41fd8742079e3e787d10efe207c45f86e111120abc1ba82ee831323f40c488f910ca23da0c4c1990ffa0b7a013c18911fa0a540cc8aa5117e23b431c88890ace079c3fc8027038620a418f8197048e08020e0c8ed03fa22242b381e712661f5433381c104050a560cc82df0fca1ff447c41ff8f8223e20ccc199080a23da0ccc8fd05be147c47f88bf0dc206b41d0881f0fa21f3c31c8889052a0abc177811b06ba1df42ae82030332126c47b40a191de23dc050848e804f1c6c37081ff0056009c1ba40a181420f9216fc2df0fa21f3c56b406b80da01aa174c00b069901de17a833900ed0b7e47b88ff11fa21942d888f88573151c50242ab8c7a012214ac8890cce19a443d4277860a138213ac5030571018624d88ef009e104418280b90aa2129c03085b683fb23b429287f906ea16640fe87f0831323b429288890b3206220fdc0ff0db607ea0a4c18b02910966637825884d3291c4ed42598d96092463d425798de1c543878c7b04fa316401a42498a7a10da121c09d07c211d210fc619038908765b3829516c906ce01180210ab106160c2818709d9064e0c6819309d903a600c801b0ab101ae03580e911fa23fc37081b283eb23e4046891f157103a603588ff0dc223b402880e90e3618e43ac88f715661ebc0fa87cf0fa20d5c3bf817106ba2672074c06b11fe23b402888f7156623f424d82430f9e1f4410e86e107a6007c13888ed15661f2447c81e30ea61d4423a8b01022a087c07442438f8223fa10ec6b50ae22be2035c22b00d507ee4de82088377302c53785e5086d06862af8588822b09d413b8114833b06ec0d087a081c30e4c25c847480f325e469a881880d723f403588f710c901ae070871b111218e403c88f9033a23ec476839309fa134441b8769048601ac2b740e191da23dc559821d032a23b402888f701c2092421982570dc212f40fd86b10b85095e2d888f884932a1447c41fb91ee126c27e88f9072606540f188e103f61d4c1558475013a028c3a8863d0251087e0038478843b1f242d888f884071c6c444869883d313c426c419d91fa06742128a84833b13ec47c4197861210343b3414390fe1d9a096cc270259038617b82d5000608fc164406d91ee23f443288f7032e23fc37088f911f601b438e80510ff209a40018713033a1ac40d782b70f9223f424d83a106f622fc40f850911a2264c01580e10c62050c0f182010ea2))) (q (ReplayFast.packedGroup 6 0x34242bc895f011e03645438a470f92020a10ec4e30b51067647687f91112159c47788fd11f21cac496836111ee12a40f987350cee1a143978681033a2a0c1e0821c833b1dc4444883709ca1fe42b387a1033a10ac26a419d8ee220dc46187f911de16f41b7875d033a0d64406857a843b10ac24041f391da1cac3c887f90ace24b43b888890bfe14543ae87f10ec218bc2de408398de095c12c89db0ae625e41a680828293138c47687f911f622242b3803711fa162c47785f111ea0b3c2ea808f04be097431d814911da1fe415385ff114e23c20a4c39304da134a01bc8fd0292147c47a81f111f200dc0cb409f911223b42b3809f0eda0a820a4c14911fa07c401b88f909c616a20f8c8ed0e461cac0f9822311ed06fe684871114da25e4128414991da07c447c88f70e560d8447a88fd006e0524212849309b2094c19b414991da08dc4828c971816299c1d78b3d068e2bbc4058b7d149a07c447c8c1f13e60704383840718b2165c3958d0911fa00dc47d8ce7039a05244768b0516062a7c0f94149829223b40f888f911ee1cac47a88fd037e0874479861f03e60e6c10c855f036a1e1210ec1f111f208dc47687ff0ace24b464b8c0b14ce0ebc59e834715de0ef44058b7d149a307c4f988f703821c1c2038c590b2e1cac47e8037168a22240df88f3160618a40f9843d1486157c2a184ff0666304c131869304f5052653e81490a8a13fc6098c270a52318c10e826284f7309c1f542639a121c44536897904a3119c66b83a0846f23b40f888f911ee1cac47a88fd006e23bc0df88f303e608642af81b7036a1e1421886a2843b187c66b821c83e7222447685670a2a2b0c29541f191ea23f401b84be81ff23b43fc82a70bfe23ec3ae88890ace27e412a4037806e024447e40839416336c68086d111f6339c0e6885080e72bbc60583f70d66253407f8a86806f335c6058a67075e2cf40e0834715de0ef44058707168a22244768567192e23f43fc84a904a21c8c49882a71a1209ec47b8c1f00e624143e485ff0c0a31bc471808b006e09f40fd882d11f6339c38588e718b6165c03a88f3160a126c21e84e113e629d4412897908d231dc6318a47184e304c0f983a316f629f417c81ad03e2104402783e480e723dc4768723126223bc20888ef09fa08dc052802901ca23cc0398305010501d6331807484a323dc16c8c0b14ce0ebc59e834710162df452688ed183e27cc48281c10e0e101c47a84a90ff223f464b8cd71112075413e839311f6094453e84390a8a2a7c60984ef0bfe24c41538c270c0a239c0458c5b105a00d4523871118c615cc536897904c6276c3e48c6e887323b447e825114fa0e4c47a84fd1816299c1d78b3d068e2bbc1de880b16fa293460f89f3120a070438384070ff2325c5a288f3160618a421e84c7182613bc61387c904ae090c2b985db0a52143c12c897904c50b6647a84a9046e23f2128ca85086610c447a81f1120e094212ac2d90c6a14aa128c8f512ce14e211bc8ef05f22a140f88431086613e407941bf91ea23b43fc88890ace06b424d804f05fe0b042af80cb01920a9c288894b08ae217c0df83090c6a095411b82510cb214ac21c45638ff2252c3d1455f84321c8c4c5454794ce29f426084b487ab15245a88b3d14ce23b453e867f07aa29c459e8a4714de06cc0c985468abb0bdc1128788831b23d44b382c08233299c2a286bd167a299c57783bd168a131c08c818d03f5046659e8a6715de0ef45a288ed0a8a04642634551835a0ccc34b41dd8a0a0772285c2f70b750e1660f8c0b097a304c6138a7f167a299c1c2850b0d7a0f52285cb3d14ce0ef45a28b59181623dc4768403148e0f540c9850a826704cc47a42cb823a0b2a145c505044a0bdc0b782910515151e0a385a48a8b2cf457781490a8715244ef453d8d66068229dcb3d148e29bc0d982090b4914a65238a6f0366064c0a386f8843b31bc6058c1f11ee01e46418c8507e608743f3882d13be0e72201cc1f0806213c1c2452598ee03a451a450f98de302c60f88f70342276c3598981105912f659e8a7f0979138659e84e082670b3c09944e19486138225ec325168a2d6410e89de88371e2417a43ef866a0162171c6f90d6507061a38294833304940154083826a0de2014c8ed11ea0f143308029038206643a080828597304c4128c2712f2291c51e84bc80cb262452380650a1e1be2032cc0b1826309c03242c591da159c2c78a970589020e4768723161e1f0429289310ff20a9c16582e307de020c20d85aa826b23bc02281350de101965378a4700ca176a290cc1301bd14564e288ec81bf307c61380de85430a843d0450f862e064c2e3450b8a1620b210bcb3d14de291c0d98193042d142e0c585c68a0f307c4f944ff94ea10ec0d980e9054a277a27cc9670a751176581845d11e513ae53384eb11d913c64b38354897b1c4448985730979037e59e8a6711da291c1c2819300d2171c35e80de842f085c2d244c194ce13044764435879e0cd421a44ef91aa155a1d0c8fb19ce0e82275c8ef14fa241403444e18a922a6a22ecaef0c52117226cc1b5158d135e1c681b301d2135a25eccdb0979135e16985ba89a313bc47a403789c602442128036899720944bc84670d76116c63b891308ff337419e837b039a335c674849f0d8100b6287802d08fd) (q (ReplayFast.packedGroup 6 0x23ca03bc411132e025423183ce80c304f447f4041839a128a01bc00511fe1f24476800511fe07fc01b842b1052207c47e80410f2200aa020c8fb0a0a23dc1a080410a9e23bc2498537139e007c20986bf00ee028c04b8048806f001401b808311ea23fc0ff88f70f9e01843c882710fa202d2030c8ed0ff223d401b800511fe020c47b88bf03fe23bc2a788fb0f9e104405282f90fa2264c05a855b038a04d406684ad053e222447788ff0a9e23ec2d786ed00c102d6477854f11f6104405282f911fe22fc37282ef07a612b418988a1019a0cec278408391fe23f464b88ed08ca07fc13e8c6f117e335c5be8c0b14ce0ebc48281c90f9e23dc60f80b50f22020c37289c11a12238c1e98c5b003e00ac416857d0c6208043ae815311f6153c1a0849314fa1954090816f02ce12241a88b0316222934260859701e102d647f87cf0fa2045c47f88ed0a6e07fc4e787d10f9e23f445f80b506a5045e47d835281e3045c16540b58a0a1afc05188f709260d042098097009216dc0b3865503a6117c18780aa812f14141af863d02da074a01bc005006e1f2447f403791ee001447f809711f6207c45f88ed025a001447f809711f616bc47688f511e603c417b889b02f22a1c5be8c0b14ce0ebc58283d907f20a542a68497149a101c0e68ce703fe335c42688fd1a12325c05a80a515e2013c2088107006e259c10c8898806f23b460f810713e6259c549882b02460e04302803714e902d664b8b7d1816299c1d788f3160a0f641fc82950a9a125c52684070982045c60f8c1313e6155c05a412d8e6223b43fc8639111224cc15381bc812f23d400288ff11ee1414479816f11da03c43fc88bf049e23bc0e487310c72222415388f1080a025c215814281e306bc0c8844e816b04b41c0409791f60d04250865480d70bdc30b40619256070c1844037874e316a002c00511ed00b6637827d0655001601680050fc900b604b88ed11f223f4048800500c218fc2328037033e1f243e782cd005a01ac47787d106a5020e47687f90fa217f408d81c50c621e643cb897280d713f41c9819f05f21234407898b0196032409883db07be25f4545402d872623ec21288590682020c05a84df04ce103c016403791da0244030863f08ca067c3fc86e100060f4c3e48393029223bc4f2841105f2228405288fb12b221141aa8aed019a03c40358371006d052637088ed0e3a1f3c3e8898280c323cc45f809111da1fe403088f3004d018647a88eb035a08643e4839309fa01840e487dd0292207c15484cc829323ec0b781d8816b13f412188fb03b2124c1a0816702da01dc4f782aa812f23f40cb88f88107136c0f4403791f6221c4a1849d13ed001647b800511fa02440a4893918b2302c28f8b7b14ce0ebc59e8347053229342a48b51016a12bc5a28b5913be00d40c18a7f11de07042a684070b2e31bc64b8d09006e020c2908c6319ae025a05ac8fd016a21920c1c00511fa23b40c188fd016a21920c1c8f3053905263de80b5800a23f4048819711f1025e47d8ce7039a0eea041c39b08f6066c22c407984fa29b2032cc0b1826309c59e8a6700ca23b2003c00713cd019e5bd8402800b001401b88fd084a019c06784c3073e068c47b890f0759019e47e84250f82053447c400591f623b46058a67075e2cf40e0834711fa3424002806716f615342a4808316a20a645268407012e02d40cb8c590b2e01e44ef8b59168a00040f940b58f7a025e00288fd127223e203cccd718de23ec0e68ce7192e302c01a88f700f2320c64283f30fce20b460f839c810715240338b7b000a342447e8a67075e2cf41a380b511f231645a88299149a025c47e8c97167a299c1d7861f11ee020c47b8a67075e2cf40e08c0b0a9a101c2cb8a7f11fa00d40df8c6310ca148204bccd70292277c5ac8b45012e034a0a4cc6f14ce0ebc59e81c118161534203859711f607346738c97006a23dc03c8c83190a0fcc3f3882d183e0e7205ac005127223f2041c9df16b22d1443280d280cf23f40028197006e067c16788fb010623dc00188850c960bf40ce4005806e23f4002819f032a02d2002c08311fa23ec01b88ed0952001418b80670f920e4c27e802911ee23842db84131406229c0fb802a80cf2a142198431088e23bc47b8003122a23cc0c18125005500160418d0911fa23ec0e68ce711da325c01b8c0b14ce0ebc59e81c1068e1f24637839304fa13f466b800516f615340c4884d00522c141ec8b4510162934203814911ee307c12188e113e6062c182841100cd062e2608099182613bc61385a50a7606ec12c897908d231dc6318c5b049906264768037010623f43e480050169052627e839300c223da05ac8f3005100165428431086613f416783cd088e23bc47b8003122a053c47980f3004a00f452e80e1082600141b9408f91da23bc4828a7d14ce2d141e18188810700dc47a88fd033e23b404180b511f2023c39540b591fa075447a408f86c20a6c47b408391f600dc47e85f105fa162c0ce821d14ce0ebc59e81c118162df42a688ed068e00dc47e858b11de052400080b5080e1a0458c8b450d0a23ec444890514fa23d4167881f0a46316c2cb808314522c0a041c917098e020c0c3818b114e23c2041c8ed183e302c6098c2711f6207c444836f0a46335c4f988f709c6325c3fc81cd19ce) (ReplayFast.packedGroup 6 0x259c04a8531131d005e00288ff095200dc00288f516fa0024577808f11de29f44768c1f14ce2c144828c0b087a04646098c270a52325c1d78b3d068e202c52689f304b225e40e0854d080e155c12b8467002e23ec0e68ce7086e342466b8380802f23cc4768905160a325c63787f90ace23fc533828b19ae12a468483570342276c496802e801b23f447b800511fe12a46058b7d14ce0ebc01b8b3d068e002457783bd101629340068c1f13e6001405888fb1a1207346738c97007e29fc314808f038215342038b4511da005c54f8b03087a026466b84ef00ca0d7200bc00d002e23d417c80a50162325c208803f011e31bc13e8c0b16fa299c1d78037167a0d1c0048aef1016293460f89f303821534203888911da159c29586350ff20a9c2768a930e1e24c409a85d5000a23fc47d8d09103e339c0198b51086a12f41c285091826096404f8041102a166c4ed40b1802e001423088fe807f23dc6058b7d14ce0ebc01b8b3d068e002457783bd1016293400288ff11da307c4f98c97001a18a400b808f038215342038b4511ea0be4254854f11f6339c0e68d090162001447f8009011e003425480170a9e23ec40f88ed082223d4027849b153e041c07f803f031902c6581843d0132304c2778c2700860b0c082808b19ae14ec1ae40438cc623b444485670a5618bc015403f81620352006c8f7011e23b400288ff002e23d447981ad0abe24c401f82c1019223cc02781ad05fe126c05c8411014a2c940418043001a12e4254403f91e60b0447a82ff021204342f488f712b614dc24d894b020e02cc0c6401791fa23dc00480170c52023c5be8a67075e00dc59e834715de202c5268a7d11da19fc08c8c0b1826107c0e0854d080e155c12b800511fe12a401f88fb19ce07346848c1f192e02d4605803700122df453e88ed15de299c33f81191826307c6138017000a23ec6848ce70c52023c1d78b3d068e202c526841f03821534203855704ae23bc3fc88890ace23d40d682f7153e0b1429582a70c0a18d4276808b148e169404940b59606019403982590342128a049c50f04b2010201fcc0b006e00245be8a7d11da2bbc533867f0232304c04783af167a0d1c4058a4d083e005c31488ef120a00fc24980090cc623b401987f91112159c47a82f7153e05bc29585d504aa17fc31d86350c5e076c206876d0b1a217c2e582ef0cf2158c1b083110f62109c49b81df035500fe58186f914de09640e0854d080e155c12b8c9712f2119c0028c1f11ea00fc039c03714ce00245778a7d0c5223b4477890516fa1be42a48b3d16a201ca01fcd090342024a00bc8f3007e23ec582808f16fa299c1d78037167a0d1c0048aef1016293453e88ed0cfe04646058c13083e07042a684070aae095c47789050ff2001454f82a70bfe1d7464b8c1f184e14a412c897908ce342400b409399ae0d5a01fc8f311ea00dc582808f16fa299c1d78b3d068e0024577880b149a29f4476867f0232302c609841f03821534203855704ae23bc48287f9000a2a7c14582a703f61be4537825911e6125401f828b149623b43fc8a9f0bfe0a9c64b850f12f2119c049875d1a12005a049cce91a12128a047c0050f9223fa019c8890ed21712017cc0b03f603c200bc1cd18de23fc66b831f048e0d3c10885d91a020c1c66d89db0ee2024a004c8f7000a23fc3e48c0b006e15245be8b3d14ce00242578b4516a22d644ef8c13075e0d1c4058a4d083e325c66b800511fe23f400b846119ce00bc0e688f5059e067c4c584d11a1207042a684070aae095c2b98747048e0d3c10885d91a02282c4bc825905f213cc28e8517183e037c6138323148e30cc0d980e9043605440b083190952022c019402f800a23fc00b846111f5005e01b8017039a302c5338b3d001212bc5a288f316fa2c0c26084b718260ebc1a3880b149a001460f89f3184e085c12c81c10a9a101c2ab8257192e25e42338cd7063e335c0e68c6f192e3424123834f04221764680830719b617044ed40179816299c01b8b3d001212bc5a288f316fa2c0c26084b718260ebc1a3880b149a001460f89f3184e085c12c81c10a9a101c2ab8257192e25e42338ce911fa335c2a48b5109d6281412488f5059e00bc29f8d09002e0e02017c4a911fd005e1ab80fb0169002647a88fd033e0b3c004898b0266029428e8517009e104424d810712ce25bc113815108e6081a004c00511fe00dc00488fb103e07346738d09192e23f447a82cf16fa302c53383af167a07042a6834711da23bc0478905048a307c52689f3080e032c28b851d16a215742a482f716b2277c60984ef04ae309c66b85730e8e091c1a782110bb23404505897904b2100c5238547186606cc07481850ab22a1c5828161062a21ac31a86c70c8a222401780170cb1032e47a82cf11d1002647e88f5001204cc06480cb130a063c064848e8013342447e849b18de325c47a819f006e2df46058a67075e2cf40e0854d068e001447f808f048a307c52689f3080e00240e68b510aba152417b816f05162d642ac8b0719ae277c5498a2705961f0462d4009868223f424d88f5033e0b3c035855d05ee05bc202889911d214141468b070a1a145c28e86550b7211542048008822f0d0402440f1905a0b8a066ca5106f502d6543853c812b0be44798af1009e259c09140838a4e)))) (q (q (ReplayFast.packedGroup 6 0x604189865f10521b8c31380ab01a205c42138985003e195420a88c081af23fc21280d6816302c447e40f18682099a058c493124902b6637827d1465024e4bc80618ae6024a00bc3f111fe005c3e088f8806329b42bf82de802f23f40308027002e23dc444863900c223ec282807b02de0bdc47e849501f623bc0d683f10082074c026885d018e07e401880f10d9a15ac2d3401785aa005c17b81ad0b26031c1394017818a005a030c3f111fe01843e08c5a80c323dc1f880fb11de04141f8802716fa03ec4778a7d181603fc03d8b050196202c526810711fa238417b80ad0972126c0e688ff103e22fc2d78cd715722224327877310da02c4116832d04e2018423a85b705ea04541e38108820b041447f410986d60d6a083c1cd11fe207c2d78cd706622bbc44483250c9e0fe4405886d149a08940588105879203c2058cc9704fa31bc19880b10a9a101c566857311fa126c17b81ad02f22a1c0828ce7012625e40048a75183e27ca082c2f710ba261454e40ff87e21f2447f40fb91fa009c2c840f191fe198c01540ed94ea307c4f9409394160c7c04940b98366064c05c82b881bf089436a4093811e024c236409b8136047a06aca0b011d002e1fa800a819b100400540cb812e1002064c10f0b0102e60d980e9054902d60b184f7050208b419640b393be03b2058cb510a920aba057c56d0371027e51a83a30bb630541b24099875e0f64257409788860cc40d240959a062ac2049cd01043d023e6808ab08107305420f40779a12080a03acd09048d01ce68485ec80cf165c16b4065885e1c3a027c21905a21992021c20511e5010604b88fa806f05fc0e8403382de1284583402985ee079a00bc23d113100361e184ae801331bc13e8824800b002447f822b00090026476800500661f44567400591fa00344768009000a23fc00b80370052052402086e113c60f4c47b80a505f21044001835500ed00a60028029006d01063e488fe806f12a447f402991ee005c006800511fe00244768029000a1f2447f40298052153c47d84110f9e1f443c382bf03320bbc11c800306fd00be2828493068201242db4017801a23b400488ef000a23fc3e78074801b23cc00683050012001447687f9014a13dc47f804111f21c8c49888f70822013c00b88f3060a18142f385e9011615442b280ae802f129c1f788c4801b302c53383af11e62c141ec83f9052a125c3838b51000a002447687f911fe005c0208c5b11f2073464b88ef14fa130401789050f9209e447b8c1f18de009c2288b5904fa2cf42038549096a165c530870f182600d4613882512f2119c0068ce70e4600dc1538d09052220b413480cc805f001447f88ed11de307c60588f300121f24013854916a2299c1d78b0507b229f4260890504f22d6459e84b514c2304c613849708a223dc1fc82950e0e101c4f984ef04ae31bc64b87f915de07c43918931054e342447c8c5b0c0a09f401a808b03f620b40bb8a470d66318c265400d800a23fc00487c918de005c02088f904fa316c60588f3004e15245308035104a1c3c64b897908ce23dc0e68341005e335c684800c80831f0447f400d84fa15245308c1f18b600d44128979059600342ac89db079a019a01fc18102f600aa01bc8ed00121fe400288ff0ace1c8c44482a7063617fc258825e802f23cc004802711ee23ec00b8c0b14ce0ebc4798b0507b20fe414a8b3d10161c1c5a28451080e2d445ac854902de23b400288e103de23bc53e84c1120a12d45308c13083e155c01b80050f9223fa01bc1dd14962b9462d803511f2001464b8cd719d234241c0401791ee23ec00288ff08c2302c53383af11e62c141ec83f9052a2cf44058707168a1144203800903e2316c2cb88f91a122bbc21e88ed0e461fe41538b5116b21524674800511fe23bc53e89050bfe12d44718a61006a1f2466b8c970701003666d833d06f6127c0e6824719d211e2004c8fd11ee001447f8037001223d40068017007e2df459e808f08c2010447d8d09095207346738c971816299c1d781c10a9a0d1c577880b149a101c5a884bd1826107c2ab83850492335c1c0404191da23fc47d84a91a12073467382f90a92325c4a887f91816299c1d781c10a9a0d1c57783bd101629342038b450086307c29889f316a204145ac808b13be304c2778c2704ae01942ae8559148e10b4020406588ba100c50280928083335c1c0403f807e023c00288ff006e00244778017095209f45be8a67075e2cf41a38aef10162934476867f14fa04646058c1f13e607042a684071826155c12b89050c52325c63787f90ace0d04020808f000a23fc01b8009002e12a413e8b7d14ce0ebc59e834715de202c52688ed0cfe29f408c8c0b11ea307c4f981c10a9a101c609855704ae18a464b8c6f1a120a2c17b850514ce0ebc59e83471016293460f89f311da23bc482867f11fe0f542da85a5049215643598c6509961f0462d404196061be403281bb04b225e4233802f0a1e01cc6848c6508fe132c22d8c5b125a20b420c403f91f6339c684808f16fa299c1d78037167a0d1c0048aef10162934476867f14fa046460588ef183e27cc0e0854d080e304c2ab8257120a325c00288ff18de0f5412c80410f82276a017c3e1072e275a00bc8f5001a254400b88f3009e0bfc208849b11da2bc405281070106) (q (ReplayFast.packedGroup 6 0x29427e822b09c60e4c07280f315d603040aa815e811300444588614810b2bbc1928b3d160629e40878a6116a20222008c0110009020600188f6802300440488a850f8223e2008c011036a06dc21887c10992144429788f9010a14d2008c2d1008a08cc04887c909fa004400a808108661f04288852f11f223dc488802506da29cc13580e08103024454287c111f1005606280808023024400a801101e61f0447c40bb8122109411587c1029a23e2022c045000902d646f83e905260bca055c54111fd02a642780b8810f1b9c18e407d91ee124c08b406d8e7e1b143b24049814a0c1401382e1011a0de405e82f502b202d4272825a800f089428e81f50826001a009c7c90aba23f43e880270f8223e4002808d05a2040c054810311fa1f4464b80270f8223e400284bb18b6264c02484e90496335c043855911ee035c0a880051566009c59e8b510a920a5c03d830f093606b413e8c6f183e302c3c88663160a0fd414c87070e16004c06b800500f6126c0d6834101e2141446e89850ac2052c149401391f6339c0e6801301261df405d805113410126187817d11ee126c47c808d05a2009c12e806d046220bc07b834b01ea24f403e830b00922a32054c02b062602a447b849b11f2139427486ef00f6035c31e8151126e011c02684b906f20bac19a833f065202ac436835a8153089412e404988260122036c30f093606b447c808d05a2009c12e822f046220bc31e84410c2201b4159877303da0c343fd80a88207009c3e088f9000a0234168822504c9035e28180d680bf017c0318102822b089414440fd839e2242007c00f11e618a2059c8b511fd003e00788fc80c31f2447f4013804e2cf45be8115149a29f42038097159a204c0598060801f046447c8005001e0ffc1fe821316322c5c10680131212009c168808d127d004e28e830109322a6447b400f844a004c47d811911f20014046896b129a12e409688ff001e0b4458c8b17041a084c07e8119072e23e207ec3b70772139427384e90ee6047c0a383b3065214bc17b88ff035a0b243e4851d05ba242420488f68027003c4b5811911f2253425c80050c5209dc11282f7051614144d6850b0c1607ec0288339014e004c4408390802723bc47c808d0772223c19485f90a5e17f430384aa801f09c44b586db000a0b4408c88f9011a08bc44481230242051c0d9827f001e004c4a684b9025a316c0d68955077225840a0877302d204c44c28ce7004e335c6058b3d07ea002c14c80fd0e0e29340858c9701da1f2404941318cb60c0c226412d91f2138c1c983b6824708bc47f851f09c610cc1c984ce82431db428088fb02d610a42e5844d04420b9a08fc81f1401046647b8864822b0b44163410d881217ca084c8f708220aea05ccb3d0171001e16880070579041e40887b2817328d405c80b0820b222456483aa81ff001447f80fd11e62df41898b7b00560dd4331805111de10441bb40fd91ee23f45bd8b7d11fe0bdc2d681a7093605a418982b701fa00aa05dc8ff01761f0462d40bb802e02ec04682d1183e14cc0da822f167a03fc0b482f70eae0a442ac8a75020a23dc44d816911fe0c4c07e802a820b2df42c88a7d06620d1c14c8a4d181627ca07fc8ff062623cc331802a81fb27241ba40fb8a922cf45be8591149a29f407d811c81a315245a88b3d06620d1c14c80d0812731bc004827d159a024a05dc8ff0f8223e205bc0bb016e083a013c027000903ee04b88e481df0864168866a81d7017c03180fc81af11140ad844a80930df4024894e81a30c9407540cf946a02b204ac2251131015621e869714d1012e04682e509d20982013c017004e23d2022c8fd002e23d401388f3008a23bc02588f50e7e294c326404b91f2065c00b88f5004e23cc0258569008a23bc237802a809723e423b88fa808b011400b88f5004e23cc3304045802e193400b88f5004e23cc17e873f11ee01541cd84fd014a10440258aa3048201142358285017613f414282710129015602a87bd11f1015647b801711ea009c479873f019e0e6c27e80a50822012c1c9824101ca0152032c8d700c9033e3e4819681132c0c06788f2803f002400f407394a2023c425807319fa02241a7405591de104405282fd050a11ac5518055017603ba00fc84f18de007a025c01711ea009c479804b01822252058cc0b015d007e00f81870161033e577854a8187030c17c844881030e7c04040b198de316447c8825056214942e740958b4206c201bc08f012a0734674884a802f005c47c80370f8223fa01bc01711f21f0447e823f002e147c47b803711f2259201bc8fb03b2109425280cf02da0e7c48380b0803f316401a884f18b223e441282b10796072a00bc0170f92065c47e4017803e01ec00b88f311fa034447f80fb0dc215a41e98271005600dc07f88f301ad03fe07f88f681f723f407d859111dd03fe47780c3082203fc11d82b481ff228419d877a81f7005c00f80d111e6035e47f83c90cc600ac47f40d1802e23cc07d80d711fa03444f888ef0f5d03ee47e80d701a2067c28f84c51509035e0cb88fc81a3007c00b88f301a20f2406b80370055035e00b88f3003e23f428f80d1079200ac33188ef05a2200a068c19711f9007e47b88fb0a9e23bc00b88f30cc623f406b807b0a0a0d040158639117e23ec249801711e6) (ReplayFast.packedGroup 6 0x2c440a6803198b629d451a803111f2325c06480ad12f2119c66b803681b3001408d8b3d129a169453c8b050cc224bc083876901b1045e00282db041604ec090409f80120552005c00b013d00460058010821f002c08f410d80160462009c00b0025024e00580928093002c02440ff801603fa043c00b010d01b6005806c8137002c04d4105801604d2015c00b00550166005805911fd040e005810e81ef002c08640f580161a82079c00b15c9014e005805311fd0396005836281c3002c07b40d7801603d2064c00b01e5031600580e48183002c06b40bf8016031205dc00b018102d6005826e8167002c05d40ab8016286a048c00b01550226005809080c3002c030408380160222039c00b010501a6005807280bb002c02e4067801602ca02bc00b00ad01560058054809f002c027404582e6002e00588f9022e23f2005c8fd001623cc47b8864803f2cf45a885490285002e47e800b0f7a045c47c4015811a0e241c681b301d204f2005c01f11ea08cc47e851f001609c4081400b91f6007c47a88fd0a3e08cc005801f11ea23f428f8233000a10cc2188695002a241a005c00b01c223e427287710209007e00f88fd022e23e43b884fd008a23ec3e2879d0209011647e811711f208ac27d401f91fa045c47c87f311ee02fc00f88fd02a223dc5a88045167a152414b851f01920d1c14c8b7b149a108c2898519022e316447c84fd0456335c6378c970936122c03388fd02a223dc24d849d11f62d440228b3d0a920a5c28f80c9068e0a645bd8a4d0846045c47c8c5919ae31bc64b8a7f0e7e307c08586610906034c1df814b039604740ac406782c601a40a588ef084202d4566857301aa25e44128c1f0239007e00f83610c7a0c4c1a287b6803f02fc47e815111ee2d440228b3d0a920a5c28f80c9068e0a645bd8a4d0846045c47c801f14fe29f460f810b00ce052c0a98a53028d019e47e88f70a3e2dec0228b3d01920d1c14c8a4d12ee144c28c811718b223e42a48b5119ae325c08e815700ce15cc432829d01aa29a44bc845d02be00c200fc8fd02a223dc5a88045167a152414b851f01920d1c14c8b7b149a108c08b88f918b2335c64b8163029610846058035183e007a05ac0a501690566566815882a723f408b88f910c9007e033801f02a5055e1cd80a5008a045c62c88f909fa335c0028c6f192e0b840b081a302ae11f46058485006a019c2b980d512f2209446f84dd125101a647e851f16f6011459e80c9068e0a645268b510a920a5c211811711f2054447b81630296108462c8cd7000a31bc64b8c1f023a019c2b980d512f200c441280b1190632141f68a050fc6188c034829d14d102fe47e815111ee2d440228b3d0a920a5c28f80c9068e0a645bd8a4d0846045c47c8c5919ae001464b80bf14fa307c085816302960474033857301aa25e4605801e82c7110c4324037870e127c01b807482c300141cd8afe82a323dc0a8888911fa045c39f866315ba0584272821482c323f408b88f912ee13d20a8c8ef04e2279203ccc0b015e316c43288f6806300c403c88f881930ebc198815081532cf406480a88143052c427406780ce26fc050415f940a02c20adc325029505662b9882512f203520aaccd702a725e420e80d482a329a41e28a7e81ab339c47d8cd7039a03520a6cc5b11f209f4050403d95de198401e414b96a216720a1c813028500a601488f281b3023414780d912020fea0a4c4130fd9051e5818001001e0f8a0a1c9df14c22dec0078a38827b0de402589b882430a3417840d58e8e035403a40778712135a01fc4fd007e23fa03ac12100ee01d204ac09511e9021e47a808711fd01b647a806d11fd04d63e088fe826713f419688fe826301141e988fe81ff03fc47b400b80161ff2096c01713f504ae00b893e824304841a74123960a23cc0138b3d07e9005e00b80048243084400581fc8023004447f411f8f8223fa009c01311fd012602488fe8137026c47f4077801601da08cc3ef11fd00ae01588fe822f002c0cb410f8d4a23fa086c46111fd040e00584c281ef12cc47f40f58ef223fa079c7c911fd03963e488fe81c3002c26a40d78f8223fa062c7c111fd03063e788fe81771e7c47f409f8f9e23fa048c7cf11fd02263e888fe8107229447f40738dd223fa02ec7c111fd015e40f88fe80ab22e447f404f8dce23fa021c3af09120a642578347004e2cf2000c8f3095e110c5348a7f0002146a01ec8f50b3e0152008c363001723f447b8005008a1524115801111ea325c05d88fb103e07345bd8ce70122022447987c111f2138c046803d15de1f2427e8a850726015c12187d11162229c3e7877f050e04fc332804f14d20a8c2bb863b00ba335c62d88f904fa31bc59e8b0507ea0a64526800b08462d441de881313be108456685730e8e156421e843109c623cc1ee8209027216940418a75001225e402181a9017e01cc53e809f0159010e47c808d11e6126c444804307520ffc1d8405d876a1dcc4448836807b01143e088f9011a138c044822b05c2238411a853f14ba00f41b0835f073204ac2b289a5018100f6022822b0f8223e404684e304be0a34170808911c2073c29f8091064223cc0ca87c9007a017408640c1882600f2044c089002223d4337866d005502263e480450122022406087c111f103064778411017e))) (q (q (ReplayFast.packedGroup 6 0x340118a6311ee00340118027003e002c47980a5002210440868b030036170c00083e70802202c1b48c330055006e002801b002e0b4411280b7022900ae00c80e518b6004407a827d18de307c0058b0305d2302c383870b159a2dec52689f314ea002464b8154804f001447b8019001a03d4011800b16060ba447980a5002209f420880e518b631bc6058c1f000616b453185c30002325c2a68a2f0802202c1b48a4d1866042c4f98acd14ea027a011c00b11e619b433780aa803f001400680a5002223dc208810d08e2022c17a8a630071006607b88f68023017447c400d803e23bc00680f711ed0036008801f11de013c05d800b11e6006447b8411183e01a408d80b300a22c0c1748045167a0fd414c854916a22bbc1a480d310262a6c211862914fe021421088f918b604740a68061000a335c0048377083a003406a80b10059007e00588f3009e01a408d8089020d006600c800b009e23cc0158662803302fc002800b16060ba40228b3d07ea0a642a48b5114fe025c4098a9b0846302c20382e10206035c62d88f7183e27cc00c814d11de325c00f8005008a2cf45a8800b160629fc04b881305c2040c06b8c5b11ee307c605854907ea0a6454d89f3003223e40308008803f03dc0aa4019800a29d427f8559055a2dea006c629167a2dec01e85a480170324005805d11f1002e66b8c97001600c40218032801700244bc800b083a00ec02e814c8017001447b8ab311fa126c66b808d192e002c06a803702de14140568019003e23dc47e804d130a2a74013827714fa05bc60f800b18162cf44328c5b001a0a4407383790ab204bc51a8611109e154c1758aef01fe056a006c00511fa302c5a8802704ee29f447b886518b6003460f8027035a06540eb81e116f62bbc58b8b05064a29e4054400d809a05bc559849b183e002c0068b7b004619842e181eb045a1d5a011cb05012e0d042828b51167a052c42780b9146a29e4619838d15de0dac1b3819b08fa0e44243873d07ad007e014801f00460f7405a80f1160216dc207805d0106011c47e835f0aca26143fd81411539011e49b8129070615d44c6840b03521fec1ff84e7151a0a4c3ad800d010d007e002802711ee2acc06a800b06f200345bd827714fa23f424d8cd718162cf4525820905ea0c7c03a808f141633a402b801f045a03cc62d806d160a025c0a580af0b4a29e4577819502c900ee00288f700162d440138b3d0a920a5c60588fd0076008c0108335162215343838b7b01fe0a6403d863d068e0424197403b800a2d440138b3d0a920a5c0238005004e0de460f88f716a22cf42a4829716f600ec2ae870b05ea1c1c05e829914fa0cc41a340478a9a101c5268299068e0d241988aef009229f2021c8f7183e002c013854916a2302c59e88fd00ba020c0448c5b0086001447b8ab300a5010e09182990086204c54d89f314ea00ec27f4043800a2c141bc8097013229f45348305017a2b3c20d403b800a0e341c4808d16f616b416881ad0aba1e04003812b0a2e0bd44848137011500ce002800b06f223dc55988fd093623ec202833f02de14141a08029001a10a400c865505ea0bac0d480e3061e01340f18087015500c647e88f70936002c01888f7066a06cc02c800511ee2acc60f80270a922d446058b3d082229f402e833118b60d1c53a829913e62a6c4098053068500c647d8405067e05bc28284290032044431e8aad05d500a628283970485007e0028027011a2cf447e878903ca2bbc09f832500d2013c0a580d900f1006628283950452028c1e88282801b0894035400b800a23dc5598005192e23dc0238c1f01d2006c00c8b51004e2cf42a48297181623f40648c6f00162bbc432834911f2316c1a3827d05321c1c5888acd001a02040d680c3004a01ec53e80d113e629d4004815502de1414014805303a500360648c6f11ee23f4005886511f209f462d801b00322d440138b3d0a920a5c6058aef06920d1c14c870716222b3460f80e912d62dec2488a4d029627cc4278030801700140648c6f004e325c00688f7020603a400d801916a22cf42a48297181623f4170803b003e002c534810101f2010c2d687fb0e0e293458880330f2202fc0a488f918b601f413e8acd01da027a019c005001623dc170803b001a040c08088fd11c20204043802a801723dc47e88e1024a002c048806d000a23dc006803b00de0e2c47e802705c2040c08b8081044a001c02f80fd01ca23e200fc00511ee003401d806f071e0d84038800505c223f408788f911ee00341b088e113a20204043800b0106041a006c00511ee011c47e849b183e009c00d801d027203a400c8b51167a152414b8c0b024e018c4778a7d06620d1c14c87071622007c64b819511c203246378937021e23e462d827d19ae2b342b9800d000a23f408788f901ba04940a7811300550036534800d10262a6c4f98a75001225e40aa8037006602b417b8a3516f6028200fc005003e29a406e801b00322d440138b3d0a920a5c605812714fa0cc41a382990e0e2c4447b88fd10ca316c0748c1f15de03444f98a75029a23e41928063008e126c018884f126e053c0a580ff0c79007e00288f711fa219462d80e91816307c0938a7d004e2bbc06889f314ea0c9400d801d0272105c00f884f00322d4459e8549052e0cc41a382990e0e) (ReplayFast.packedGroup 5 0x29d456680110012213c0aa814b033610fa003c05d11fa23e40308c9718b6020c05a8015000a000447a801705a228a428b8095018e001c0d682f7167a164453e8331068e09d414c8b7d149a108c03d827d18de302c08d840711ee307c1898acd13e614bc19d833f04ce003c53a800902aa05bc282898510c226ec0a280de802b001400088f5002e2cf402e88fd0b2229f4198834704ea0a645be8a4d08462d4447c806104fa325c62d8c6f1606110c0a58421159a307c07d8c0b109e0046002800912f2119c1688017044a073c66b800d006e057427480ad002a28d2007c00505a2005c11281cf011a30d40d980e9002a1e543c9837909ca0c0c132400d800a335c2b982d1002e08940e7800912f2055401b8077019d002e11281b301d216e400282d1002e08940e782fb05da0054274821a8007141c53a4001800623ec00088ef001623cc0294003800a23dc0088003001e0a3c006800111de002c479873f01de0234282834102ce23f4249806d044a09940298ae6801f0004477800d001623cc00b806c8007002c47980030cda19bc0554003800a004400088ef001623cc00685c3025a0234168812b044a000c1c4838d036603a41bc807f0096139416981330b71000e0058b03000229f404b80cd019623cc477812d167a202c2a48b5110262a6c211810b183e000c007800b1606000453e8097019a032c47988ef025a2cf4405854916a2204c54d84230216007401080c91496325c00c854900162c0c0008a7d012e032c59e880b10262a6c60f805d18b629d460589f28033014c0088cd719d2024c02e8c5a801f03940078c5b14ea302c4f9400f800a002c479800111de04b42a4800d0b860b4400788f70e7e05d43898a7d0022307c66b88fd01ea03940048c5b029a01ec04e841d192e0bd44bc8155006e02b451a801b0c7a302c0cd8085109d000e0058b03000229f404b80cd019623cc477812d167a202c2a48b5110262a6c211810b0022307c66b8003003a008452580c9192e0064282839707a1000e064800500220004477800b11e600342e1808d05a223dc39f817511fa01ec00188fb0082124c014850505ea00944c283970d8611d41758327074a016c3d3401b800a23dc1a08493014e23bc03e84130f0616542aa85cd01d5006667380e518b6302c53b809280070004477800b11e6014a000c01111ee00340058b0311e603d420880a500020f3c098803f167a022404d878707ea0a64001800d11ee006447d80f50822002c47980a5002200041e7813116062cf41fa829900ae0434044803f0f0e2cbc02a806714c6006c296802b0e721d043a14003803e1564001802a8003)) (q (ReplayFast.packedGroup 4 0x1084637883b00ca325c51485170182316c21d800d1816213a001c8f7000a001c67388fb000223d464b8b7d002e2cf402e88fd0b2229f41988347053229344778c5b00c2335c0e68003000a000447a80170a922cf45a8829716fa164453e8331068e0a6452684230215000e0498c0b006a052c221855d0cc602ac070807303ee2a1c0014007800a000447a80170a922cf45a8829716fa017447e859114fa0cc41a38299149a108c62d806118de09f40038acd1816101a003c005000223d403d800f018e23f44c285050b2223bc03080b511ee0d042498015000e104c017863d062602ac3314007800a000447a850500f6003c06388fd130a23dc1a08493002a325c00387ed0a6e0014534806111ee307c0008b7d11ea005c59e805d11fa164453e8331068e0a645268c5b001600243128011000a164453e88f5002e2cf45be814b088610fc0e38012802304740088c0b109d00560028017044a0b4414780b7041e036c229400f800a017447e800111ea0b4400b8095192e09f462d806118de2df459e859114fa0cc41a38299149a15245a882970846110c0a58421159a2c0c60f80fb0022302c4274009800a31bc00088f5002e152459e8b51052e2df447e859114fa0cc41a38299149a108c03d827d0c7a302c3f987f9080e307c62d8a6913e6) (ReplayFast.packedGroup 1 0x2041447c4001800a000447e8591000623cc47a82d1002e031413e8b3d16fa2c1453e80970296307c0918299149a15245a882970846))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000420080860000040200004000000000000100480100000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000420080860000040200004000000000000100480100000a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000420080860000040200004000000000000100480100000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 76, 87, 90, 100, 154, 173, 182, 205, 206, 211, 219, 229, 234, 250] 0x4000420080860000040200004000000000000100480100000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
