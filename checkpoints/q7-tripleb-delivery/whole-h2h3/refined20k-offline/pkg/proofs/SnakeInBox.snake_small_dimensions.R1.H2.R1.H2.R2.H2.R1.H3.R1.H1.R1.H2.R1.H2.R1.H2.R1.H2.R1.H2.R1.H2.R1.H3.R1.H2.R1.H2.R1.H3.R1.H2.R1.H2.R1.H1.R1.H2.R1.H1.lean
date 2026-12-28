import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635469893)) (.fork (leaf 0xce18c23827) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1101e9)) (.fork (leaf 0x1021f43d86d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcdd94242)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13783e))) (.fork (.fork (leaf 0x105145) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xe75c738c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be3646b897)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1101ef)) (.fork (leaf 0x19626c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdc5b124a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21d439835) (leaf 0x128649276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11d88a)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c460881)) (.fork (leaf 0x13225c4a889) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12d8aa)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d21a433849) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xde19c17827)) (.fork (leaf 0x1822844e821) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd55a3246)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61cc31853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb5d64234)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xee5d53a8)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1bc35867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22c454889) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe0dba372)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da394628a5)) (.fork (leaf 0xfe1dc33837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc658523e)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x105e04262))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043e879) (leaf 0x140850))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd1d9c244)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61d439863) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb1d5c2b6)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16625449883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xeadce252)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1da1b43584d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c440871)) (.fork (leaf 0x1171a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023c4778b1)) (.fork (leaf 0x15a2744888d) (leaf 0x144681286))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdedb624c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x102175) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc2d7e23c)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x5702e)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xfadee25c)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xee1cc1b833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd8daa248)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x125643274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb9d6c236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2023fc778df)) (.fork (leaf 0x10f195) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf25dd256)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6589b)) (.fork (leaf 0xde19c2782f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xe45c124e)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1ec3985b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc9d8c240)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744d895) (leaf 0x14c868))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xffdf83ee)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 14 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba1540e815)) (.fork (leaf 0x17a2744a81d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x122814)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61d439863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac728e3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1298a2)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21b43582d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2bc53827) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1161ef)) (.fork (leaf 0x19a2444688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x7)) (.fork (leaf 0x1722644a889) (leaf 0x14a864))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf8dea25a)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d61bc3686b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1622b41882d)) (.fork (leaf 0x1c629c51883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18628c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x124818)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39833) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb7d68236)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x110a1f)) (.fork (leaf 0x1aa2744a815) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf05d9256)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2b44682d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148689288))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021e434839) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc7d8830e)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x11419b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xfedf63ea)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea35469895)) (.fork (leaf 0x1d21c434867) (leaf 0x107607262))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1422741081d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x20220438861) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x123816)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1e61dc39863) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xecdd2254)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a452889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15a2744680d) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdfdb836e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfe1dc39867) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc4581300)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xba15426845)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x142854))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12589a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbcd722e2)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023fc60881)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x149862))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf45e1258)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021c437831) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da394668c5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe65c5250)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcbd9031e)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x19222424809)) (.fork (leaf 0x17a2744d81d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x101dfc260)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635469893)) (.fork (leaf 0xee19c23827) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2744a88d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021fc3d877) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xced96242)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xee1d439853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be36c6b8d3)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a224446889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe7dc838e)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xba16c2a853)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1131ef)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdcdb224a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d639471863)) (.fork (leaf 0xfa1d439835) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbfd782ee)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x5)) (.fork (leaf 0x1b22644b889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf7de825a)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba35462855)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x620bc1682b)) (.fork (leaf 0x14e29451883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd5da4346)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61ec39863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb6d66234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12b826)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x10f18d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe25bd24e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x106a0b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc758723e)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x640a813024043084)) (.fork (leaf 0x10d19b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfe5f525e)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21a433849) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c861) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd259d338)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61dc39833) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16626c49883) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12a824)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b42682d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2b44888d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d2394718a5)) (.fork (leaf 0xf21dc39837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc357f2fc)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x6604c)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61bc3582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3946686d)) (.fork (leaf 0x1922a444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbbd702de)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2644b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12c8a8)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021c43786d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11318f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1288a0)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xcad8e240)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x130830)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2744681d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043f879) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd0d9a244)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb0d5a2b2)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12e25449883) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe9dcc252)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee1cc33863)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba15422815) (leaf 0x12681c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d42a835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x11e80c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x4e01c)) (.fork (leaf 0x1b22e44c889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12e82c)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec3686b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x720dc1a833)) (.fork (leaf 0x15a2a4528a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15224444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd7da8248)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61cc31833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb8d6a236)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1488e0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf15db256)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x115623444))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e638c59873)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe3dc024e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x120810)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xff5f73ec)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21a433829) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x15a29416825)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x20220430841) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd45a1246)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61dc39853) (leaf 0x139842))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb4d62234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xeddd4254)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc35867) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22a452889) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44680d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe05b9370)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11f80e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x79072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfcdf225c)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61ac3182b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13623c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xdbdb024a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbdd742e6)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e470881)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf55e3258)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021c436851) (leaf 0x11862926c))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1de2fc588af) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe6dc6250)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239454869)) (.fork (leaf 0x102a03) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x121892)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744a88d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1025fd3f8)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1bc33827) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3b47586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xce595242)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61dc3a873) (leaf 0x1378be))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc6a8d3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16224446889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe7dc8250)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1121ef)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdc5b1360)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbf57723a)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x20238460881)) (.fork (leaf 0x1722644b889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf75e725a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235462895)) (.fork (leaf 0x1d21a433829) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xee19c1b827)) (.fork (leaf 0x1c22844e821) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da3ac728ad)) (.fork (leaf 0x18622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd5da4246)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61cc31833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb6565234)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1aa2744c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeedd63aa)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3384f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3545a895)) (.fork (leaf 0x1d22e454889) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10e18d) (leaf 0x144858))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12789e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc6d8623e)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x2402803004003004)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x160eba572))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12f8ae)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 17 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c69853)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba16c0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043e841) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xd1d9c336)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61d439853) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb255d2b8)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16625c49883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xeb5cf252)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b42682d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2744888d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdf5b724c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0xf21dc39867) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc357f23c)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x5b036)) (.fork (leaf 0x1b62744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfb5ef25c)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61bc35863) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x125643484))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba56d236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc778bf)) (.fork (leaf 0x115195) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12c828)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11218f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x128820)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xca58d240)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12222408809)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1005f93f0)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x131832))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2744681d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d638c6586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc214427849) (leaf 0x122894)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61d439833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc728e3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xe95cb252)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1b43584d) (leaf 0x110619268))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x20238440861)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4778ed)) (.fork (leaf 0x15a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21d42a835) (leaf 0x13c848))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc157b2f4)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x87)) (.fork (leaf 0x1b22644a889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf95eb25a)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d61b435863) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1622bc1882f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13224444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe615429843) (leaf 0x124898)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8569236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x148860))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf0dda256)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da394568a5)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc8589310)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11620c05803)) (.fork (leaf 0x1422744d895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xff5f725e)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21a433849) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7a0d416825)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x20220438841) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214426849) (leaf 0x123896)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xee1cc29833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4561234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1aa2644a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xed5d3254)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x10616d) (leaf 0x13583a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722a452889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19a2744680d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe05b924c)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xee1cc33837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc4d82302)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x73066)) (.fork (leaf 0x1762744d81b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfc5f13e0)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235c69897)) (.fork (leaf 0x1d61bc3582b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23bc758af)) (.fork (leaf 0x19623445883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023846e8a1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbd5732e4)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023f470881)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf4de2258)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c436869) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2c45788f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe65c5388)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x121812)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1025fd260)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(prev h 15 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0d40e815)) (.fork (leaf 0x13a2544681d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcf597242)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a228448889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x129822)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43584d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x114a27)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc05792f0)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x85)) (.fork (leaf 0x1422644a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf85e925a)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ea3746a855)) (.fork (leaf 0x104169) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xde1ac1782b)) (.fork (leaf 0x16629451883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd65a5348)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39853) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11b806)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12b8a6)) (leaf 0x1181c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2c45682d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15e2444788b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e43a839) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc758730c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10f19b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfedf625e)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c69893)) (.fork (leaf 0xe21a433829) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043c841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a626c49883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12a8a4)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023c4748b1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdfdb824c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21dc33837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc3d802fe)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x6704e)) (.fork (leaf 0x1b62744d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfbdf025c)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x101153) (leaf 0x12581a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbc5712e0)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023fc70881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf3de0258)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021c437851) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11518f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xe5dc4250)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xcb58f240)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x15222414809)) (.fork (leaf 0x13a26c4681d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1308b0)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043f841) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd159b244)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xea1cc31853) (leaf 0x138840))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb155b2b4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13625449883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xea5cd252)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf61cc35863)) (.fork (leaf 0x1111a7) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x143856))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12689c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e63ac71863)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x11e88c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5602c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12e8ac)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61b43584b) (leaf 0x133836))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd85a9248)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61cc29833) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb956b236)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x10e195) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf1ddc256)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13683c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x120890)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x14620c11803)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf825e)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d21e434867) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7e0dc17827)) (.fork (leaf 0x14227448821) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd4da2246)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61dc39833) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb5563234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2744a893) (leaf 0x1478de))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xee5d5254)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722c454889) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x146685286))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe0dba24c)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11f88e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2b452825) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19623c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21d439855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x11d80a)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c470881)) (.fork (leaf 0x110197) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf5de4258)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c434831) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x103145) (leaf 0x1b235c6a8d3)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a224447889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xe6dc638a)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x104a07) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcd593242)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xda1341680d)) (.fork (leaf 0x17a2844e895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xee19c31847) (leaf 0x102dfe260)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27621abc85514ca214a1aac6330c550d4e4e786810cd90d46712814b1c4d0c5e319811a85ab283c07b4027872e29141c94025862e00bc013802505a90d3e69a8d4a829336ac0a48dac8673391c19c4349948e12e219ec9d708d20bda19dc80910260e4a175c2eb1ca10ce61758e4e81e312ec51784b081d7275407580f10fa90cde4e7874f066b273c33680dd0cd5040606d812113aa040408187d4865b131c25b4317879a275a080c0db02010c4e4e8846903290bee34f86a313d10bc64e7867b0cd90bae725814d1c990b9e524839a85b31b7c36e811a85af2044407811a85ab0aac4ed42d38cd6273a168c993132e27a2080c10102410876622821d188d0ad609e846503390abe4e6874f052d0ab63cc898111cd098613089d88557275c1508a3b05ed0a8617d89d6853f0534276429d879a275a14dc9cf0e9e0a5214cc78d0fad0a5e4e688970bb2184a14ac9cf0aae24a4335429385560a9408c429193a204f42328176851f04f42034195832a2742141c3e10503136c258427f915e22c44f4427b90b209ea13ec32f06620462130c261106609ee42e812084f3136c13bc09b040109a651986e684cf1fd43fc811a84cb082c511820684c3276441781011065097e19383230231097615881a084b70c04183811c849339b473e418f831e32a2123c18f194d09160c78ca4847f063c651423d831e328205fc0bf177d08ee05f8bbc844702fc5dd420d817e2ee20fec0bf176d054e0a98bb083f7054c5d741e982a62eb20f3c153175507960a98ba882ab05545c941e382aa2e420edc155171d075e0aa8b8c83ab05545c541d1830a2cca0ddc185166106de0c28b2e8367061459641b1817a2c420b9c173160106b60b98afe82eb05d4579418b82ea2bc20b4cae3031605a456a41a983162b420d2c9cb0ad506861d3839483371a7431b8670831f32740008c9e831b1fa43f689e882ef06444e841719196233408d416f93aa0b7401782e482d7273c3388a590cdd059e5848b0b012716a404989d882ab2e1c0a18b8882a72e945d381418282276a0a8cb95143a2e5a05fcbb3028e2ed2005c00b16c62dc2005c18d017e061459a816d164e05dc58b8173160e05540a9816702d605bc0a8800b1cf639e454b400b80162a920a8c151156505be0b78abc82d705ac565416782ce2b6a0a9c15315d505560b88af8817f06140b680bd02e605d45a48b4b166e2ce45998b23164a2c645898b0115e6063c0b4815515a62b545678ac3017e2b020c7cae301da2b720c6cb5f1699062e0c58abf02562b020c5c155158506165948145165505b605e8177162902f60c2818b02da05a40aa8ae515ce2b7c5698ad5159e2b0c05e8ac0831705d457a418582e62c0a0bbc17702ea05c457b417782e62c120bacaed00062bba0b9cafb027e2bf20b8c15302da2ba20a9c16702a62b620b3c16b02ce2b220b5c16f02d62aea0b7c16f02e239e473b8a9482e3002c551416f82a22ac20b6c15302d22b5a0a9c16702a62b1a0b3c16b02ce2ae20b5c16b02da39dc73a8a9282db002c550416b82a22aba0b4c15302aa2b120a9c16702a62ada0b3c16702d239d47398a9082d3002c54f416782a22ab20aac153156a05540b38e711cde2a320b3c00b153505560a88aa882a7054c0aa8e731ce22a3a0aac00b1539054e555815193922a9a005c9c5153100260048a570015053e0048a55001505360048a530015052e0048a51001505260048a4b0015001e0048a370015001600289f9000d051e00289f7000d051600289f5000d000e00289f3000d000600089f10005050e00089ef000504fe00089ed000504ae00089eb000504864e589c713c904764e489c513c5046e4e389cb13c104664e289c913bd045e4d9800a822b26c4005411392aa002a083c8b7001504163da800682071ecc00341018f5e001a07fc7ad000d03c63d5800681d71ea400340e98f02000a073c77f000503963bb800a81c3198400340df8cba001a06ec659000d036e2e5800681b3171c00340d78b1a000a06ac589000d034e2c3800681a3161400340cf8b06001a066c581000d032e2be8006819315ec00340c78a7e000a062c53d000502fe29c8002817b14dc00140bb800e14d400240b9800e14cc00240b7800e14c400240b5800e14b400240b1800e14ac00240af800614a400040ad8006149c00040ab8006149400040a98006148c00040a78006148400040a58012147400540a38a0e0022050c4eb0011027e2748008812f139c004409188ee0022047c3d9001102361eb800881130a7c0024087853a0012041c29b0009020614c800480ff0a5c002407b852a001203bc291000901d6147800480e709a4000407184ca0002037c25f001101b60aa800480d70544002406982960012033c147000901960a2800480c7050c00240618232000202fc0b1000901760568004809702ac0024049814e0012021c0a3000901060508004807f027c002403b80e2000201cc06d000900d60358004806701a4002402f80ce0012016c065000900ae031800480530174002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x744734435186a2388c2208e1886a30d44716445188a238842208e1688a30d4471544398872387c2208e1488730d447144247848e0f446d44247829236da122c24507a2369a122c1491b6908fe11f83d11b4508fe0a48db08447088c11f8195199108fe2248cd68447111c672420d841a088c0ca8cc68447112466a420d888e338a0f4c1e9041a0654662420d8892334a0f4c44719c1079e0f381e9032a330a0f4c44919a1079e2238cde831f063c0f3845b1919079e2258c9a83af091c0eb845b1915075e2258c98836709140d9845b191106ce2258c96835b08fc0d6845b190d06b62258c94835306a41118175173a07a20d4cbc1178d062e0c5820d03ce075c5cd418b97822f120b3c1b30872059c0d6818b0352114225ac5591399119e46486350d9a098a1eac3d513ad0a763df87c5053a0e4a1dac13f01360ed20a7c14f1359107648a847313ad104e4e786a108390efe09f84128777084409383bf07750e3e0a18354826304c41c74191939a17440c843cb93b6266c147419b8336273a141c1850ee105fe14189dc8013119c00483cb09f2142a0bec9cf02fa286c0bf42d593ba12e452484b481f70b5407d40b3828a02ca258c4b113b9101e20389da89eb1a644e844ef8ce6273a276c0010f0d052e0a58958829b05344d244eb800a1ee2274c14f0a05139e30989cc89cb18444e644df8c2a273226ec1450b9d135641a89d889a320c44ec426b800209aa267c83313b11326001858a89871f7c4ea44bf8fba275208fc143023d0d761ae89d886c30d844ec435f86be276203cc13f00f10b7616e89d4897704ac0184197832e274216dc2db13a90a8e00282a2881310244ed44118822276a207c40f13b5103620689da82af051c0ab4193832627420c1c183139d05e60bc89ce830306044e74263828618aa003c00704c50bd617a89d685cb0b944ea42e385c6275216fc2df13a912de33889ce89671f544ea44ad8cd6273a255c7d713a9128e0a789ac893f1f6c4ea42fd85fa275a179c2f313ad12764ba89dc893725bc4ee449992ee277224ac97313b9124e4b889dc883712cc4ee4415827e16620edc0090a1506de20a841b13cd05d60ed89cd036e2d345bf8b6316ce2d4c0ba8b370bb62ce20dbcb63036d0da66b183691ac912463a7837e82f705ec4e742c185720b0408c448f8186030408c448b93a2058c09b8176890f2fd43528bf6856b00e401582b4890b245453e890c88a3114457041b7836e2daa21ec43d1c81120e21e8e3e82cf059c586443988722c72240c2a713ad11fe3ec89d488fb386c70e847313b511ee236845f13cd11e63cc8836861334441848d12886704fc193843288ef311438b8c4688eb358c42f8d6488df275416e807f05bd11ae35881bd02421176002811c88b7320c0c28c8088b3314c62a8c45188e30e451a8c3085c30b844ea419983322742229c1850ece2744238805902ed102e4eb82a7079a0f7a18cc85b10ae27a217cc7f70ff60a0614089dc84b3083c10441bb88d2057422241b18f86153c3eb418584b21db44e840f181e227720b6c9d5019a034c3ea415586d6217c4ec415385f2275a0a8c40b13b504a60958542817f04a431f89ce817b344418c8d128017054422980bf02a605cc5d18155037606c400580bd02da06145c18b85169a116459c8b75161617ac4e6445996222c9422c8b3716e6038c58c445996662c845988b4716b62d8c5b641b183622d045a68b5683772d340dd8b5b16de002c5c2445397822f2a0a8cbdf17ba114c5e68151179d114e0b98b9f03f608ec0f1cbc1179105ce0f18453036e2dbc0b981bb16b9114e5c081b716c62daa0dbc17316ae2d320bac169167905ce0b481b1168505a60db845308b205cc0ba845102d111660b38b0e88a710e458f445195ba016c56f444b991e001c648444999960014666444793ae336415f8cda87a336741e88d9e8883110470989351c2111064ea84411c2224dc7094441939e384422b8e12887b38f41e48e3a887739740a78e5e83a339940048e66837706c45a381d1087205b459141b1837610ec0b381b0887710e4590416782ce27320cac9d7197e32f414689da809b27440d1804d032908de6228237188d10e658c809d163510d65b98b750c3e18740904433810a01e2213c54b0c2510964ea87c1112e15343eb441d8aa219ca20bc1050241104e402859f0b3110166f884191be5100e4758a7b11d90fc641689d887df04d41c743e7896e27721efc9d704b604741eec04f05550f6e46088c302350f6633689ce87af015417943c9930a13244ee43c7837e070408c43c58ea6090c4e743c3888e112c4f343c193ce09341078206877f28340f943bb8422049c0fa43b9899608540f843b7827608021dac1c100f10ece1f883ef02310ebe3f387f1024102864ec8799111a1ffc4c083a4813f0014050809f05450eae4ec883314f620d21d2c82f13b10e3e108820880cf08041038067071b084c08e438984b60a821c3c9210f7a243a1c2c69513a1016e02d89d6844f31141138c468707188431189e88323167c309406593a2275c19e846906260bcc0c8807700ca04721bfc6dd0e690de64ed829086ef1eec08d43738e3e1c644f4436d8e9e1cd21b4c86710c604821b3c7bd1196243a1b2c7bd0fad0bde17b89d686c72fec608435b988a085c6234359906e)) (q (ReplayFast.packedGroup 6 0x5ce23e817283cf059c2c1847d03ce354a0cac16708fa160c0ca429388fa059c149423d82ce160c23e823c835b059c23e8583035a34b2018c16708fa00c221ec47d02ce10f21e0c16708fa0f0462f41e588fa059c0f241d588fa059c0ea416988fa059c0b4451d80161472289c2490a250d4612483508a2f092428b44518492114221cc249087114fe2c7853e8a7b163c29e42458bbe0912123c5df1b16091a314c58f1b85189e2c78dc488c317442ea811a879f22ac251425589c211841e7825509f2076a312c5d10baa05c2311c13b023d18864ed861b827a082230bc35b18a5104e4e784130aa21a8430b413988ca04e40bb4619939e13bc30bca6b07b118560c2876703860992309c41d13b518464ee86d51332126a307cdfd1bba3792306c7570959182e6f885cb1be518266f88df311ea23e413f460782ce11f40ea836303ca121c5f145fb917e12622fcc303060a279a2fbc25b05120bf22f9ccfd13ae347c69085e9861234142f3cce719e1179668d8d1d0612339c28145e385d6145419c854e8a37108c4ed447f8f22239a005c47d0a36178c5f085e108fe002a2f1c1a9001517860d38bcc8b1f36e41f68dba88fb2e5405f8b96849311f44eb41678b1e059c25a82488b1f273c2c78167139a156c124458f93aa092402281668b07160c2c789d48bbf363c6c685dd877a27322a7ce5b03a111fe0ba817281ff27542a781b101fe11fa2e9c4630889173e1d782aa8b9b121c5e745cb91fa23ec09040cf939e046c31880ce8b9329841ac45c788ca11122e2c929122d053e492814e83ff10340ff84108b8711fc07f84aa8b830a2c13543bd8b8222b41de89d48b8322a44ec45bf806e12ea2dec30f023916ee34e81208b6b2fd40d78bf682d32d340b445b39a3616c66788d048b5f2fd435c8bf68b5b37c447e8df2834f2fd40d38bf68b57276c0a88a3b081d16a66e88de48b432fd43588bf68b3b306c611459b9252243a06dc35901b60e922ccc8bf0f32248406f459786320d622cac2bd056e04622c9cd571a76350a2c8cbf50d562fda2c7ccab0f3632b22c6c4e313b5162e45f89210c760ab22c4c2630235161e6ad8d708b0b35c46c24583995609d465640cf895a033c25b45819baa15fe6f48dfa8afb055408e457b8a2610e4175851503c60ce411d45558e26048206fc8e701be23ba06ac55508fe03541ec457993aa24843cc80d1895603442614577898e106a2bac9d90f3226441d2457393aa155c49984aa8ae31d3c39f42758f3a09d44ec456f840a287c103456d8252046a2b5c54d025115a60af81188ac304641e3856087db233c4ee83ed13b5159609285638272047a2b0c12502b2047a2afc78f09d9024e04989cc8abb131c1e484928ab3248c48b4137826e047a0bdc3eb07d204620bcc179144a05ea0cfc19f03460472288c9dd130222fc24942c385860b1408c41ed918e232408d41c9839204940f6450f9b9a379a286cdcd1bc108fe6df8d93047d142e6b48d7c8a1334fc6ac45079a7e354a282cd171a5906560ca8d008a0733b4680444b99da341a223c44b088d14066258c5e89ff312c63244fd983e30d225ccc1f187507960f28c1088d72f4c5f6403180622f9a22dcbd317cd112622085111afd110611e850f1ad508f60f3850d1aa9079e0f3850b1a81079e0d685091a5d06b60d6845b1a3106b60ca84491a0506560ca81ad03ce08f46594195832a33ba0d6c43d035a141c63b443d8782141463043c18526140c62642938526140461b4293852613fc610429383ca13f460941fd945e131426083c083cb075425c8bfc83ab00c40fe8be8806307940ea8bd4801b003c006812b00aa0a4c018443b8d5606d423543558286232436e83548317251c2ba416982d22d9c0c5844116f507960b481e508762da21a8c3510879145e1a885168a27144c28b45499bde38022a3cded1c01150e6f78dfe8a8337b46ff453f9b8e376a29ecdc71bb114ee6c482468a7335846bb45379abe35da29acd611ae914ce6af8d748a6334d46a6452f9a6e352a296cd0d1a4514ae6878d228a53343c6924527844633e20c7cc6b031d1496636818e8a47310c62b45219882315a28fcc4318b1147660c8c2a8017002c604451b8016301a0b4c51b02d22cfa28dcb3b16a9074672a81d08477394c0e841fb9caa39620f1ce531cb105ce0b98bf0835305cc5f7400b82e6002c5f9417583522f5a0b9c51b03c608ec0fd817502e62e8228dc1a917b514660d48bd883a3395c0e842eb9c920baa21ece390879145e71b843c890738d424145159c66120a1a8ce0f06a1144e706835088a3382c22844399c1211421e8ce050871091e6cd8246848b366412241499b2e05241e88da4829305246d945119ace143e6a8850d9a7a142e69585099a2a116e67f8449832a33aa111ccbb0445083665c820c83d332d40f444479962079a0cac23d088e11246578195198111262248cce888f111c66e418f98fe063a0ebcc7d03ad06ce63c81b2889731d40d6423d8a0e08f42258c7308b63212225c44b1925141e62e85059892140e6198501983a13fe60784fd97f212e65f281fd83aa2f420f2cb790315075622084b903fa07945cc8b7703a912e65e08bc288832d9421dcb3b16a1059e567816684932b340b341d18492074421d8e6283a3074473542498492110421d8e608883) (ReplayFast.packedGroup 6 0xdda3b1c751090e273c0da810b03c919b660d835b184619b21ccc39b14860e623b0c84f150a2132394c5d90e511d7e19983928ce7204c40487f70ce60e6a3aec897077a0e723adc38d04151d4e3968751966e176c59c474d984a30e4389474388e634223a0c9d91146169c1f8466b8d5a19aa39fc7bd0f86046a39ec92111dd1cbe36286c7023508ae12d822b0bf11cb65b181688e57276444683588e531d3c39b465393b2163c32983aa8e4f058c0b2827c8e4b05840af827c8e4727741f084528db30e8c36c45d78bae15aa390c7490e691c6e36487348dd306cc6278c62844727642d3871a8293189c0a4847d0b06059c2208d828367189c0d941d78c4e088a0c7c6270a3e30fc0c78c530a4e319c29681d7069e11cc2998d090d2e347c2a08d330dd20922223c627088d1c7e31381d68a4b189c292471d8c4e063a0cac627032906b631381ac8e3727644c383a48df724d437d89d48b03030c02984ba8a5f33c468585f30a5234cc2978d470a66356c34b8d710a821ab42c082488be7342c2f9471991861a6a2cecc5308b211dc2ce47178842146c08e471597ea1aec5fb471386b6313a326c51b0c9917c62f885ef0c31131626284e88b7b344468980bd0b791c2e38589d88e1f168c386c00502411936210864c8e17195c13046db93b2216436d4709842a083c4f34707842204d40cc470588c6184a381c9d705fa280c0a94701923624ec48b46ff9a220ebc68946fd93ae11c402c82f2816702cc4ed4429848610a448a40b388e202ca37dc4571246273a313cc7100ca31ba0b9c62702e61bc45f5417382e6300a378cbf517ee2f8c5158be08ddf17542b546ed83da16222fdc1bf07ca188a143c28704d50a3e4e787470c7d05464bd85fa8167276c26d828e8097275c02c83cd05e5012645f82d912f1004e2cf8414801f004c00789db02f6136c09d8150807f04741c6808b0092012c01f80b28dd3351c6fd8d5b1bd235c4356865c8dcb2f3c23589cf17fe30040d38be108b51b8e1e68595004d1b5e15386d68dc3273c34e8639096d1b6e3cb858e8db30eb44f346d7874e0e722e1c0d90b85148e0f98a0d03e90d866228231188d0d7e4ec835f141a0d8228fc5230a3e31146238c3d186228d2367c88d0ffe221206cc4df01b2139a359c3c91302114a29fc5db0e6914f66888d1306121fbc4ea453b8a7614fa123c2470a7d07a6123853c836706cc0f441a98352300a313c173180914fe313853e8d53189c6eb4449829235a46c14223847e160c0b3847d089108361068583044633ea314c20d19ed11ce1068cf48293052431442459b0e0912121c9db08e6275a032c243139e1d6c4e6403980720192332c0150d5113b605684ec8bbf02b42ef41bd89b606f2310c9990b1a18822fdc5fb13b904e60b181388acb05642b241b18362275215cc2b90d650a961f482a4840b205410244059be237cc20286648ac70f942b1446b8a3211aa07cc09901f11b363e487c702351b2e3cc892109551b0e4cc84948d830f8c35cc3e502311ade36484928d6b1e644c888388d670f8c2e046ad9b0a0912354c17b0b811a9e45f898109311a8e2ab84b505b9170e2e181208d3f273c2a5863e8d3718d413145458bf20b92094c54502510e7e1e6839e8bb7176c4e646998f3215ca34bc53b0a7919ee1c681988adf1d9c3e4856e83cb07540f28363034e2f822a7c67b08ea276207ec0f9140603f201fc03f008607c2287cdc90a1e37f428b82eb0a9e0ce428a84511bf2377428646959ada1a2e3148d8102911a0e01080190e6e1cd40c28a7300ce0262340c74f0b0915be33f873280bf008400c838d013215ba025c04b00be07c2024c04900ba07c22ddc6a10b7519fe36986d1023519ee6b1836f1ac9042e5ba810b16e5183e6e48dd11bd6152428982eb0a9e0ce428a860f087119e64c584a2878b0f142c2c73714e61cd2285c585048913b61ed879109d90dde285823e83071f041bb4181939e060c4ff81808ce70e9c4ec46718e66299c39d466f8c3a273215fc2bf13ad19b661c8c4e8c1b273c2ab860c8cd710e42c0c6270b01103e020819e871b08441c64407864a131c25e407b880e01ec2074669927624f418c445393ba136c0e182d4865704ec22942a5865609c415285c08ccf152c0944665883e279a146c28d13b5198e4ea82e114720b7a330cd710cbf37ec6c28de9048a19763138dd48cb7172c4ed8659827616aa32bc5a30241108621089da8ac7058c2b146558daa26644bc46538b3e1e4408d427584ea1e6c4ea431380b20cf201cc9d713a2014423482f700720c4a328c25b05c1193e3a485a709cd19362e580030239192e4748a6b11dd023e04789e6840b231c32541998412283c102419793a2065c50081988c971eec2af464984a205da157c9cd0aae0aba020c0f7008203ca322c4fb04b9040e26180d1020604820dec9dd0b1a202424a41b597ea2fdc0da81bd023904be4ea827305c9047e091812f023d18fe4e7863d124612b2146c28d13ad18de0c28767041118b64ea82db147e0b8a315c9cd0bb61cf22efc1ed0abd172644f88ab13d1163e4ec85c909a115ee2ec8734849309242bd453b8bbe14ea11fc58f0bbe08fa1e8c24907a105262ef81488a3311f428c44478b06111a0f4c58303d108362c1820c8a4f160c29341a988fa06a20bac47d02e9))) (q (q (ReplayFast.packedGroup 6 0x3f422b805d0ca11c7632e8de90a9237446f28dfd08720d440fd81d10f6a0f446fb8df90c161f7428685a102161e6a35fc6a90c1d0ec64ea83b10f060bb40be45c190363742292c32f0b810b9e44882e6841b149410645318e3a0832293c5250a4d0bae38e852683f70bac0fd41e385d6078a0b7c16f0a6119960b78d488aeb05bc6a341a9835215d20b9c1730ae9189e634871e89cf3004273439d8bb60e722efc1bf0f95175e31389d882db17640b644ed815213b2008c0110cc9115605485de875b11541d645b98d7e16e21c9c39313b1034e3e085d6819b033406944298df610a209cc13913a1069602d81a4903b096c07682aa8cd7356c335481b8d1614246b647a78f4e03ca371c73f122106ce61886170e9a319c631871f036510ce04d811884d7123c21986e2831f34e40c74129850a09aa064c461019204a2159c09b01e504261598108876b02141da4095818201e604a8078901b20343454817914e19e2223c15b02b204621e0c3c1088d04260ad8108845b31146238237045a151240ac20100860822173c3b105ce1e0a27fcc4f09fd142e6ae850a89070c942414433813610ca18dc31b071920366b687739a9e355a0d0c3250341193e32789cc897f12fc53e84b28317062c3b9403f8776131c01f44d590ba1352405c36309711b5e19286d68dcb1b9427347819a3a1e02403c1850e75200e3b3867084470ec41d3822289070e9c1cd410d96ea04345b9433986a20f44175848303f60ce40e848018e92118439a41a396e6043c0d140c5823603141c24501828e16f2113c501088d089621a819484430944079421d93aa0a9c10e82270db2311462382250442096a3e7c6a91bd114063dc850086532d345e787cf06c6001419447fd99d227544eb8cfd06121e823f6cd0505d11fa61ad8c4e8fcb090c45f84848cff1f0c33f47e182e21212125c24b04b11f7e633871e8fbb37c438b8df2898b1af43a48738875b13c41d684c48fb705ec22947d98ece19fc338456f8f8e220c2b747d787b6245216ecbff09cd0b6e16d82dc8fab2444544890c8fa70f6c48a47d18df622fc48a47cf969a27345e789cf06c607942c884348f9b0c0409747cb824a188a21dc43b17ed0ba668d878085b70ba416d431b86361c22189c45b06c5072e0e381cb023106ce23981b306250a8e18082a2840728b410147c58daa19c20f8c1ef143607c23ddc36318491b6636c817c8f730d8c27e453d9a22344c29e87b78fd627a23dac48306711dbe3b785048f6713f43b6430f9a220c3c68945e58bca1e02313c9810c4d1cf63cc873c8f631d2438d47af97ea2fdc0da81450a5d1eb63b386708b67355c34a457f98c606ca03ec11d04b60a8a03cc07d00f10b8e4ea803d060e0b820d1c11113cd05f617189d4805f273c0d1802f02f915164ea82a70a89131612084c485cb16cc3c042e385ca27fc171443d887a111a124c5410cba15fc12447ab9be2172c6f947a993b6118c4eb4559917e15623d3c1850e651e9644687bf110906560ca81ad0a0a1e8e1848ce68f43140c28246b793ba261c35b479f8f7e245a3cec67702d5171639f85c48f3708f423a83768f1b026408e4789817e12da19ac9cf0aae24a419a4787939e248c37046d38e5e1c82009c6d300251c664e786a10aa20f62355cbe10d562742323c79108c116ce67e89d713aa33a418485b28b73191c38c40138b72004a355c0310d551e1613d85a307550e762ec839c8f070ef444883968eeb11442f143938b4e0e4a3b1c55b0957228c3cc84aa8ea3049c0ab46ab86c617340f245e599fa275c6798d050bc9189e3cc83a48b071b6c38545778f220e92297c6ab0d62048228ac1250bf5143e2c684db0931060612d80650e9e0602118cc450462311a094c129023511f64ee83250aed011e0a28120804b009402344418a2a0ce2194c7750ec50c4e18983290a5d07963ba875103c908fe194850e82930c4c3ba87510291075e18987510eea075a0b3c3130ea21dd4313823f0b06059c23e84411af9063e1898329031d183e194860e8c0f1dd43a8860684930ca4124450586261412298c3130a610d3e189834e83cf0c4c3a887750c4e079a0cac7510eea0652149c7510eea0a4a11ec3130eea1d44313823c80631d44018443d8ea21dd421e43c18ea21dd41e041d58ea207520b4c75102d10d8e3ba83628a3b1dd428e400b8eea002c60c8c2c85d70ca4175433986520ce23c0c3131a6115d63ba8c1689cf1dd460a416f862634ca044c2e502de02241c64393914615d2023c04709750a5e27382970bb60e4a1cec3cd07250e561ca8a170739151636c85448e23071439a45558e2215523bfc119091e00dc0064109806e160207cc24d021203e23bec48f072506b63ba83130ea233f40d645e38652145c2f14181939e049c0c0806b03e5172e38b81450b951dee491890e8ef308b44f344ff89fe06ca3bbc6fb121d1cae49088bf121d138e3cc872a871324544868a7d07122752194c9db1c86138c72243139a4e0c4c69387fb1a510c4e4ec83291a5108d618989d682db176c1e6802681a727540b680d314fa12fa118c23504620472267c9d90fe622442674775981607146064617986230f430b403380660472396c7510e5919ae6b8866a8ee319746f4456982c215a23b7c5030edb14042234045896a01144e747698a0e) (ReplayFast.packedGroup 6 0x117c23689810caa136c1d681c3031e00441fe81988023275c4ed89cd011e27541538525130222fc32a846d08be090c4e787d1075a063c0e184db00220f343838199018e050409d803d03660e5c60d82230e921b2434d879108c21c6a0d9c01113b6275c23889d1139a070c0478981117e195426d84071a7227541848cfd19d22f3c3a9846b17c2116c2738c3116c60ca43a689cf04861f4462d857f19e234141748d430e0e0f3436d82a70a4a0eb4236845f043a0b8c23a8e03091e0ec421d803d1af2372422b408d8fca090c04641a18d660e920c7c215041e151201ec2430faa28ec45f87c90f8e0b643388185007a046402a80410711029646186d10c5e190c131408f831e276c04783f31be237246ee83eb07fa0fa47188475048600440d98c5b091e33a44ea8bcf0ea611ac4e68e0302ea05cc00589cf01ba1f542408c3103920b6c5b1835b17c235e40d0852108b6353c69c82eb09ce02920d9c9d108e2275a0c7c9db0366275c4ea808f07da120421481c3139e00444ed8bcf02ea05cc60d8c27075a0fcc6f88dc91bba0fac1fe83e9149a38c43a9846b048611b4238845f06120b8c1168be108b6139c61181b90faa316c2478ce913aa11d47018bcf02ea05cc005856f1af2068467e8d4f031d06e60cc831b042a083c36c41b393a211c44eb408f811e275a052cc29065206ca047cce913aa2f3c3a9846b139a11d412189db1c0600440ba81730016273c23883cd13a22f8422d87d509ce30a428f8c5b05d6023c16d80dd1af21b5c5b18d390652136c22f846d1c6233a40e1837b1a9e09346e4825907ee37c46ee81b2811f316c4ea830908be11b47188ce908ea380c60d81c306f6308c6a7847d187e116469c8dc90fbe11cc295834f0a66023c6bc869703720d8c11b857f19e217cc2ba8d5b1ae21ab432e860f0d1635b46ab8d4305d233f4682408f88da070c22f837b014a27541d682a7011e0a04384837505da07f21bdc9d5054e0eb401f85f90db10ce635784c8802310dc008431f9ba637946fe843906a207ec0e883038f6a0f446fc82ef9b921432176c30102f90a8e6738228846f306c61184b90fd108ae6ae8d7083732fd40dc8bf68453112c3c08cfd0a05028e6fb83388023004405189da83bf136c0e1845303be06620e7cc1b05261db41ad40a3814627320e4c1090232027e0e7809e824b1d943b5859681bb1af43d640a38fca090c046c8a30f322484242891107da1f0c3eb859f0119025e2638452811b114c35984c70749004600889cc807f134c26082d48023276c046803f139e0e2c1bd817d0e92176c4ea87350e6e071436486bd030a136c1c58a4909e2028c4eb80110602030406180c7091e05ec09d82d50402025c04c85f90432102a048c709063e0c6a01fc03f0386276c26d89cf04861f5415f808d06f605f40488a4909e2275405189d700220c1c18d80c7891e04ec0cc403f939e02342ed83c50026090c4ed87d5057e0dec0be8a4909e2275405189d708e200444e881c30ece1eb4379838509ea031c06583db0fb21e442478301060e00fc26d83eb024a1acc04984d110ba09ec32d80dd11d1049609281c903ea1304073c22b045217e2062c02100cf0264033409f84a209e2046c9cf13b60bb404f89d51322070c2d3874909b6292427882430146275c51d847108be0a9c11b89d105ce1f5438382db011a120c38483ab074a066442f80e702820fdc151840b03fa026434184670c2a174406242db8bb21f243e386d2811b27541d1839b011a05f204fcce918b60bb41ad8c31179e05d40b98c1b184e30f462987df08e6002c29082eb139e276c4ea84750486380c4eb8cfd08e20c2415382371a122f842968d1f05ce2fac0b7809f0486273c4eb87d5046e27541538a490022117c0e184db09e2028c1be87c90f8e05f4183831b06062754153817d05de176423889d104861f4416c867105b61e9c31b813b006e10ca181c9d50146275c4e782a706fa05f418384f108be0c6c180830303f9027e6bc872d0906116c69c84e70cda308c2bf8cf11a0a0ba46a1809f13021f4436d82e30876372422b409f93ae08dc04f445799fa33a46188bcf02ea05cc005852105d627544eb83090a5a309c61e8c530fbe11cc6848d1f02de15d429a8d5d1ae21ab429d8b4d08e22f844e88b63065213f46ee876d0e3a1ff440d443b816e02c438541fd93ae117c0e184db0e0e066420583fd013207f422942ed93b60bb435e87ad13a211c44eb42ed93b6023c62d8c1b08ea380c4eb847113a21d9c33886d51c62372467e8ce9179e05d40b9800b184e147c17589d513ae0c242968be117d60a9c396845b09ce308c61f84590fbe11cc6848d1f02de27446bc8b63079a120c1948d3909721fa42ba857f0a6a33c468282e91a8635746b886ad0a761974307868b1ada353c6ab40138ba2004a04fcc391b9238c44eb89d5054e0c2422f8cfd1af2316c52484f119d211d40518483073634e41d18575013e14d462786970afe33c468282e91a8635746b886ad0cba183c3458d6d1a9e355a11bc9d5054e0bb41b8817c813f311462382370ef1023e12189d708e227442b787d480fb10ec5fa406f97ea14bc5fb403d88be28ec236824313aa09e404d845707ee04d413280fd007a0174037825b023a01f40be809f011d115e4ea813f04f2026c3e9813504ca)) (q (ReplayFast.packedGroup 6 0x22c0f845f39aba14e434b85410a26074422084391bf637a432e86ad0bc71dcc6b945b78792131c24e45b59242243a2d2c2dd090e1b92189cbe113a2273c5e6848706251676430886513d108fe4ed84db0cb104a66ee86a91bd208fa03fc9d7025201fc23189da8b2f275c231828b05e5059e0f3837702ce11d469d426d84da0a1a1efcd6f0d150a16128862081eb1c0c17b804f00aa04741428118805b03642dd4029805a00a407a432186da273218ec70707bd0246108821301220c74190811c8ae7275c3838545823a096c144870286170c2c384452f93a2067c08e8133032d14563b2876b063113764e8846900b21372286ca3d05e911663e486cd07b61162280cc230c2e30fc2ce41ab8d4a06ac4e844ef80ca071439a44ed8232123c02a804089a70afc153872b13a912de21c85e28917155c49986748783248c487423b914608ea110cc310781026e04d822088a304641618580888b27344518190836b2fd45fb81b5139e121c4e885b50a5d082608c83c70276082220dc1c50d9207c207fc0ff0241053e3aa897d029d0f2e15d816c8787306c618835b0f6508fe6e9823e875f223c33c42ff8032006c00e840a85df1cfc276811a849711441778df8846b15a4227844480130aec004413793ba260409b422f8fd6140210ac55707b104de0f6849281c3038411a413185ee038603b82f280f71d3c20d4071830a08ba006c27d08ad0026070800d00122732019c9dd092612640e2862080130f3402c89dd130211a43fb807513b604f4128800907da0f941f184930a1e071402f81310066096c14482fe801327744c087f700e222fc03a825113b6002409e80590e9e277423484930932143c0e28621079601ec02f824b040204c410a828b061e026c019825b075e08cc09b848b033a02fc35284ee875f12d42ab82e10c5a0e8c1e143079262205a006c0e1001a070c02c83cd04a20cf41838301071a11dc4ed400d89f603844e6800d0e9e0ebc5398734875f27343a780e10e6e003623485db0bb201641e6839d067a0e5c393833105960b34006844481cf0c0418380e6852f0a2418082fe81c327544e6874f0f32016428689d5139a228c49987990aae12cc14b874f03220f3427d8235096e0ebc31c867501c2134c201450d93ba0f3428a89da896f273406c816d04c50a5e4e688a30e9e155c49987990ff60f3427d8235052e1f9c3f885a3103214340904311871a0c44384430f82ba08a60cf819c83631d1c31e84b681cf06c407340d581aa275205ec2e904520c3c05e82310ed9138e3f9898910b6138a26ec25109150ece2d687850c15003600683b288672754451869913a9106608f837985120472038c2bb00e10ab63a7853a82c724cc31988c9055903de247804080eb277436a86c28067094402c8469079a123c15980f7008200cc0ce40738466046402b829080e3058c4ee87f708d226044ed813d04a201c41f6807307ca184424c84930a1e071403a862104020e3404d84190466123c012407188d2058c219825100b2276c09e89dd130227343a787f704ea0f3427089990796163403885ab05660de40ce86a50a2207144b386210402192c1098217071a027447e864d033e000c13d823b0b46186430084dc8a77118439a452f8356047203ac08300e909de12882768a57014417b441980e61ae2204c41f0832279a03ac07508111496247839a8a2b27542ab88a30fee2604499823b0966173c286c63911ca038433a4433810601d421944e18d4e2772129c423071100262708253001110ce4ed813d0819086610c85f885930944148423382ca10ca117c1410d1205da0d8c233045e04720b1c2bb09f60f340d889db02c61c9c1f085d3059208d2285c633095906c60b189d5126609d44e688a30aae0d0402c83cd09660ccc131833d075e18e43a781910cea06c41ed80e111d5071e0e3856482c713ec0b145018fde27a20b1c16307c2276a0b1c2bb02c627343a7827513aa228c2ab8573032214020b1c3cd08d2012c11a8071058e0b24171816308891406234804b00e20e7a27ac6cd110913564ea81830ae5134e0d883da88fb136c09e820088ef136c30d44678e8e1cbc39a41bb889e06ea22cc63311cd01fe03a807f0e050ace0b281630232123c1594457879a1df2219c163023109a64c886350d36169c3a4814104d20822214c7490837176439a4407989e189a116c0b50c7608b2107c9cd0baa083a1d8c75307610ff653f874087e7347c0b743d18eda11dc0e743b188d60b721cfc73f053a050c247438b88c213121c4c5bd028a1bfa1bdc37b0e150e164eb8cfd06121fb215bc2b70a490dee3c9858e83f7118439041d183f607421b1c7bf12210d466a1850a865b071436484b08347070c203410383462dd206dc0db02060d62122cd6d04890c6e3148d08860735bc12242ed8a021bfa171c48f073d098e2d184d484b32dd41c18b728477168c42e8838846f057c28a422999fa275c67982291a0a339c18482e880231ea4008422d8d7a155437341e383c608ea111c6c90e9215ea10ec59f0749083e4e688a30a9a193a0fec5a50b6e1372046c47d149a02320e4ca4d083506e60b4845a8367347c2ba418f9a9e141a047c27d05010236192832c807b374c6f28dfd08720d440f18303047500464ed89cd011a023c45f824313b6275c4e789d50fa2) (q (ReplayFast.packedGroup 6 0x380c40489d7079a0aec19d84fb1c5e110c21b843f0fee276440983990bba34ec0038ce718b601345a687530a3205cc01c806917c22fac2d28c290c2e1f7c239800b0a3e149c67e8d090a520d3c4e6880f102227546188d79150e045c3e1873f120a242c16c8143093a19c40c287650ed62d8c4c1814f12f619b429e83b50afe347c67885751a0a0ba46a18d5d0a72276c077880f150e204c40489d705b20f3415d833b09f612744ed87f71a7633f462d89d913060ed45b183c9028638bc27c839907420ea46bc8055009e046403f838d05160ae46e48275069a0d1c0f88d631bba07fc07288eb0e2e03e420440ef8b2e0bdc17980fb0082353c08c8077006a04743ee8d570976051c6b9855b0d5a091c077822f09661e5421a8dc90d5619741e185030a0a141c4718d6f0dda1a2c2a186770d0a04a40a58377070613241b44117917e245c003892113a9044e08c805b0b2d03de1b480e481df275446c84b302261eda072c7530a3205cc5f585a51852185c3ef84731a12347c2ba8c310cda15fc6788d0505d2350c6ae8d710d5a1974005851f0a4e14a41a785390d2e37a42a4863311b62f3c6f9845b1bf60ca43ba83c31bee140c6f285050b81038e1e684ec81c337dc71787748197276c2088a23081901a64e68e030072001c4ea87f713b220445438813101e032c2ed80e1030a1a24347864b0186030416b817105b2162436981430e6a02fc08c82c300ca16dc03489db07c609bc09e8465061e01644eb40e18ce225ac36e82d90e7e192c3498921122d032e4e68e0302ba203c00389d50fee276407081850195038633881c50d921b7416c84610c961cdc02d89d700ca094415d8469079a04e41dd833d01c2276c15a811c8197380c4eb82bb08d20f3402c813901c20c3c09e89da8073380c4e8803902ba275c02c82c913b502464e789290aae0cda01cc9cd000e27544e789291022203c2ab874f07b201344e882511c06275c15d80e30886024436e853f027201641e6803881231d3c4ea892902361cfc15684610c9625ac39b80cb122e039408b809081c7001c02689d5139e24a4408880f0aae1d3c1ec8e0313ae0aec409839d0e6a124439b896b05b21cfc07289170c96045c06580918506062c0d2408b939e24a407b40878d760f62034c21303d5018e27d84db034501866b2854f0af9001e4048e030562204c3fb89d9074e0e5427d8a87117e001c3648983093900a633b8674800f001c01481d903c2074c143402980520f344eb402980ca273440788091c060ac440987f713b20e9c1ca8443086e13cc27c804d0ce618d429f80c301821cdc277818500c20b64701842d00b603b432580870052024413289da80530b7c014838d04ca276a030c2d900ca380c17b809113ae09744e7854b12460b4c05f89db0b2e17ec08c4007800e06fc4048e030562204c3fb89d9074e275c292864313b5001e4e68811101e202470182b110261fdc4ec83a7072a01340c08e03086e10b427984f9056227641d383810182001c04882110426275c17b80f500b6013c0a1838d0236192c09740078702380c21b84f309f20ac400383811c06110c21b843f0116283403181f2800f0ee40fa89d7000e275c7018061091e190c4ed4007800e09340778068800f275c10580e301da026417b85f9000e096a0c0c673079a275a034c5f905ed001e034800680c7030470182b113ae018c14a89d70bb60614077873703020bda14ac20b13b603b42cb82ff05e61064247406393ae0184031825b01e90a1e4048e030562204c3fb89d9074e0e540268295050e19cc07680ef04ca276a14ac2951c06110c1c08e030562276c2cb85fb091d0a5633983cd13ad0a1e1e689d684bb08e420d84cb0bf1021e4ec8273025e021c1af404d9c061b54026828d139a200c4e8816b93ae0aec0b54197939e1d5c31f416b88d2012a07bc6310c19013640786d5139a03dc4e782ad06e2273436a880f01ee273c1b686250ce2176c156804d050e276c40487f713b22a1c4098e03074e0ac4339864504ba065c1ea849d08860f241ae816b06de0a541aa437193aa18cc14d42958df2213209cc3cd00b2010207bce0313b60a1c36a89cd0ce227440ae89d7057603dc4eb404d8daa204440789cd0ce2061470189db050e274423288090fee2764409846f02ba01341b8852f052a10bc216842b089e09bc4ea839f0272115c4eb446f8daa273470189cf06da0ab40a1808501160b0c0cb816b08860f2c4eb4139828604e408d846100b615aa1b8c08b13b10a560428e0313a211940ae86d50ce20614026852f052a0cac4eb42959c060b0c0ae829508de380c1618465087e0dc4137811900a60382237c5c707c6115c4eb42959c060b0c1ca843f04de14944eb4197939a380c21683cb13ad05ae4e7874f1c06274423289230c660d540b58295095a05044ea84b5032e0e9c0d5846f0c9913a627984e8850f1b5440189cc83d7022c0f5426f84de0a1a24fca5b093d193608e819f035e05aa325c7c30ddd190e13882b88c2b18544ed4525879a149231dc73714e21cca038c0710c6f28940c946358bb617641cd40f793a2061419583cd00b200e42cb80f68c4318844ee450d93ae11c402c850d0df918b645f877a8827273c3a784128c4f2774404862180ea2a2c308461b93b605ec30ac2890165183e12d80e70c17) (ReplayFast.packedGroup 6 0xecc3dc41b998620d6c61c840682d305a416e84e70de206e21fec3b517d6139c1f18bcf03710e4e1c989d88763273c5e6848707610e4e3cc899107fa0e4a1eac51d07a9115e236846f0a3e185c22b43cf8b7e0f3a251cd210ae9127e690866482df34840b743b98c520ee224ec6291a1511ce23983b8892731442bf417582ea30a2005c175001505ce0b98c2688df05cc614446d82e6002a0f2c1e5097111ae0f284fc88cb0794612445d8ea611aa0d2c7530a3105a60b4846a831306944eb40cd819a27320c3c189030d08b6053822c88130aec20442998532275222dc7cd13a90d7645f835c864f0304193436586ca2752027c8c9009d0096061802487ab147c1ea44578fbe14c21eac3d50a611146618835b0a410ed60b48518870330c41ad838086431b3448b42938bb60c82110c29304410c9e19383b481370f3404d407193a206140a08070889f1d9c3e2443d854e120a21dc05f060d0f462cd89d484430f44110409b80b2026a217c4bf13a9069e11e80fb8216043422e843481ef2744238813d073e094402c8636819b27542a980cd09c903664e6855701b1036e6f88df311f610845fa8bf701ee011c3d589cf0d62069c4e8403581be036a015c02b006a03ea215c4c707a713ec1f084bc83b70f4c23681da873f274402c8471073d0ea60b687490e6902ce4ed828b016509062668241075213a2208c5d90d01103e2ed873282ef18dc0bb4085810a0462206ccfd13ae0ee429687a308e5102615f82a70b6a27521f3c5e51a850ede26d83b6861b0c34185416b93ae0f3419d407793ae05ac15d83cd00b201dc19e43e393a22f8424381f887ab14043ef436592421e3c1b243cf93aa12ec3b189cc805b00b41ec404d809a13f21e1c9d5139a155c3a78433088a1cfa1ddc7450eaa27a2034c06900c10ade15b8d62838f0fac0e343b98a5233f468443b38ea6116a0e9c7490b4e26440e943a18ece16e41c5422f833e08ba1cfc9d1027a19221ccc7130afd061e0c3840e83f32fac16e40af8fee143a027c0a7015602bc36e804e83ef07e40fb819c870727643f9835881ab27543df89cf13aa24a406a4381987a314a1bdc8f311ee27a210ac92904290cd61ed83c085531efc2da40d5939a275444b8557066a03542e142a193ae0a8417a824305510dce39f872a808f1c54023437198360d6c21e436f8eaa0f3a1afc92312290d7649189148693260439e434792421e7a154c2bf05521f5219dc9d705161bf219cc6010bfa0eaa047c08f13b90cde2a682de80ff01fc4e743298c72122a189c3ed08561dda183c9d704b611c429581a485bf12ac4ea42c98e7e0392162c91f0eaa226c4be84a2858724ec48c891484e709cc0be426384c6277215bc59d1ac90a664518298856b1534365429587c209a2143cd4f08ea355c6b88d6d0d5a1a2c12386be837b1efc39541658a920c7a029c9d102ca014c0de42839a860bb4174426f8042008c4eb82a904b60a24231870283fb155413d81fd0241011e2d780470369098e45f826280070da4001806084d3113c15485d2826f27743fb8136804b0b140124263930604e211ac2b10469080e4ee87ff026d06962fb811c801300240d289ce8403080c100418f8d16063c6b7425d830a18ea0e4c9dd03920f9a0a6c373029908ce451898b125e1d54251422f84a201640ce403989b600e2116c0af015602fc376420b93aa127c2614045808a2752026c7530099079630381e5139d06a64ec80b1016e09ec3fb84d082eb06a45fa817302ea2f3c5e68a2917ed07fe362826881eb03d44eb4039807227720f5c9d911460dea039c07313a1077e0ef89dc80db276c09a819900da16aa0f0c23308a1035606a89ce817b02f44eb41d9876627620e9c0bb045906f616489d083770aec269414f9156053a0d2c2a90375023604689dc8317098c4ec403f807e27720c0c0b90875025e04b89dc82f30fac0e68622829727741a484b08273277424e8a87092504be27189d882531d64183411787d20ada009c7f9002501860308d6281ef007400c81b481df1d1439b40e5917e16d2033c70705fe019c20540cb82f2273a03fc74f0dc101a60a3836880c726244c589e8809b1aac18940398b1a06f4545849a800f203c0038039009a27544e789cd0536016c31982ac80b7273c3a7855712521b7416c84610c960bc439b404f8c8218bc2c4404d800e27543fb89d9150e203c03f8063139a00e400389d512c2257c338804d0f86192c3468921122d01363fb8d3b000e380c409880913ae316c02682bb007201a45f089cd00fe176c4b0872116c61cd43aa86710ed61d944b18e2f12be0f346bc82d70286123c4ed859700b6273467e89d719ce275470189db1bba118c1f1859705160ae40278703019609d4490897b045e14f407285530966180c19c85c881cb37242e588eb0c5e03da031c8bf01ca275c4e683cd13b6380c4eb82bb07c6165c031805b093a192c16c40e59c06123c11b89da81a31b24390407f9c06204c40489d70fee276415d89cd079a33f40348be10072001c4ea804d150e203c1cc833b0bba13ec717807f120e240c48489db01a2380c16c812b0c960ed411b811281a312744e689d5029e377449e8c5b101e204467388091af21fdc69d8961130625ec33886870eca1a345b1853d0c960b5c376862f11c603446e480f680ff))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab43b88547084e13620f1cddd13b60c0c3b88547082a078c1cd84391bf637f46f88df30b5a37942118dd10006112205ac0b50a0d109e6ee89db1bf637f46f88df30b5a379421184268ad7061439d45398a82355c23282450a7114fe6a7853e8ab714dc0e841f98bc207e22a6c39b03a1136620a854c850713b467884f91a0a1a5c2a0841503c60e6c21c8dfb0ee21ab42c384d91aca355c4338282849314cc2c38697049115360f1854988720e6a2a1c66b088114fe27c8d570d2e13642a086ad08ca14e63b881d11bf614de21c8440829308f46b78148889335b422445318d52150a28fc6a91bd5145e32e85428a2735746b944f99ab614da26ccd5b1ae511b6236851e88cb38bc289444d9c5e145a220ce2f088110567188512873738c4220430d812610520bbc17713a10c2e1cd89d8852f0c341854215854e0a5a053c0a71399079610a81e484831134120425789f2275a10ac2dd08c9076e10a89ce839b06543b44039901200e2059c4d904ae076a04fc05904a2276c059813d013d02ce30d89db016604f426d847102b2073411440b393b605ec059811884e727541d3827288a3277419384c707f903564e685d901a9002e00584508433086412d45298b5e1c54294449f91820e1a17ac2f5093d14be5ba861f16e514ae13a817c8197049c065421799e60e1205ac0b10f41008e6238217188900860118021068502c605880b5068902ee05c80bb0689006e00c801b0685098e4ee86c904c514a638681b48897339c151844b093d09263568e3104910ebe3a5891f075d138e01884e282970fb445f814a845320541144521821209f228ec80b09a5138e61884e28a371eec0dc451993ba0f8427d808e8137123c04d8118896f06cc71884b68a0b176c39a450392420f6c487429188860a4227ec3cd08790efe1738791077d0b8e1d382a705c513e618d84a289df16bc21a44ed99e2132a271c7bb09c513a60a3834282ef04f4238817689cf042c1a144e5939e18f414d43d185760f42265c49d09950ff63ed89dc818b006406243bf8fea0e92188c3bf0b3e211c41c40a98486118c48640a7814e02a418840ad97c227441fe80310159089e618835b044d109e2138dd0894706cc2f484a2896f356c33084b689c730e4269c35b0dd1133660d8468899333cc67e85e51a0a350c24f8d5d0a7207a423a8d70840f06143b38206897f17741d383a4897b0ddc0b2c6a91bd20592241c46b0f72042c03e429788e201641e682968837008401183e393ae0a9c1e68306876b1e343ad439b9146175a1a2c6ff13aa0c244eb43438b7a275a1a0c9dd101e18420b7c2f502dd0a1e16e83e3179d06ee26689d5097e0d0c4ed86c90daa0d6c62d8c31183627345b181bb179a05a46118c390dd20ed40b983810fbe33a4678849d139e1474228820d08e618942648d790bb607147018923078210744eb8cfd05ca0afc1e683091a0a127c24183f31a9e38bc1a28ce906b630c40b48c2318721ba46788cfd1a0a0ed40b983810fbe1274172849f0a3a1144106847313aa275c18483f31a9e356c29c89db13020a1c0578d450ae61ff408583410ed90d1669d8d4309790d0e4ed86c90daa0d6c62d8c31183627345b181bb179a05a46118c390dd20ed40b983810fbe13346748cf1093a273c28e8451041a11cc4ea86dd08c2203c31284c9097e35e42ed81c513b234e423a834f12460f044c08791083a275c67e82e5057e1b6c057858f079a341424f8d430ae6217429a8d5d09ca017c17389d1074a16ec2f84341969a11aa0ddc4bf099a1b744e6846100022d8c31284c91c06139c4ed89d513ae0c2436a86c918360ed40b983810a3a114462d87df041a33a42398cfd0e860fcc1e681bb1af2176c1ad8c31038a0c9c1d384831a9e0e6c71784d307fa308c61c86e919e20b94682849f097a350c69d898106820d141a180af02fa106c38384e289cf33f42668ce90d921b541ad8c5b1862306c4e68b63038a176c25f84c90dba118400089d513b6139c4eb809b09a5139e1fe8c2318721ba46788d05076a05cc1c087df0e860b9424f89d701ee0c2428e8451041a11cc1f981bb101e276423a89810f2214d436d858f10ba01bc6e489d91af21a5c23a8d391bba27544eb8309079a33f46748e0317c20ff46118c390dd20b946a18d5d1ae21ab432e8de90a92139417383a5169a17ac5ba80310f721db43d085091ada1a2c18f83771a9e141a109c2130c1513967018e2f050d138e109825a89a7275c1e68109027a14340558560899b1b7436f873f0e550ff65f083fc8997128c17accfd1a09054e0a98a4105e9132636f86dd09921cfc39544c993aa0bfc4ed44bf8bb22732170c9d50bf20b820b5c9d9100a0872056c7bb0b9a1192055c28908020ffc33d4017815602b436f82ac802b275c00b80150b2a05aa22ec1850e6d0f4615f82a707a101162ad804485bb117416e84e70de20eca25ecdc91ab614e434b8ddd1aae178c2f986ad1be237cc2d686bf0a36109a0bbc17713a112e63dc84fe82af13ec1af412d835604b40ab446990161ba41ad44278d16000c6b643d7848611a448a43b793b226442684315839a0eda188c4610e9e109a0d8c1b1139d0c2e185831507190c2e1858310858311bc30b424d93ae0b041eb81188437093410d8099040d12d62fc87028963136c0e1842a8957) (ReplayFast.packedGroup 6 0x2764451879913b606344ed89cd008e052c02789d513b2228c3cc8921079a00d415f8091079a136c238813d04a2016400a80a504ee031423b847d0262111c0cf81f681230594199832f031602441f082370a321c94359848f00aa12ec06f85cf02ad02464ea89d90f7e35e43e187bd01ee11d469c835b16c6380c0d28c1b07be339c62d82eb02e60a1c28087df08e60d3c6a78533184633f44e687d9186230e437484ab0af900d64ed804701ee0f344e6814b009e37244ea89d911461e6469c8921034a306c1ef817319ce10cc2bc820b01222f3c1998331065e0b746a7818b006a076461185010792316c293872307fa1f7c70182a9057a030c02a84731af2377467e83cf0b9e0d3c08284470b22058c23441a393aa228c3cc89210af2105c105418d87da015c35982f90439059614e828101830304061817a82c72f841d94153884e1522027c9d513b2228c3cc88bf029e054c4c087f70b3e0d6442d80f702c61ef43e1873f05b201240278671132e160c3b28553031a10ba0b1c9d513b21e6449080348297275c4ea89db09b6052c192842b03460fa41f582a904d502960e389d913aa24840098057014a0b7c0488045066209f42ca84470b0102964ec8013091e01641e689d511461e6415f87bf0e7e00343af80a502b616040c5804502c502464ea89d90f3224840e483c901be024439e41638b9e10ba05ac245016a0c0a0abc0450965054e4ec87f7061504fe6a18d570a260914123850708920592082cce713aa13b4141824881ff1a7431c848a81b31a74194409193aa27644518799124215e4261827b020a195c1f8405793aa228c46088c302361cfc15a404793aa27344e78091008e1d3c14d81db0c6613ec1e189d9098e276c06c84fb09e213dc3a7893309721cdc0c2845309b60fb41e083ef02ae107439f867d13ae04fc4e883fd027a11dc02b8193102a0a5c0a981af06f1036624f84608177273c3a789d5112e24cc2ab850b09a9011e04889cf13aa27344ed829b0c6602341e189d8804333f4296840d004202ec02384068123273c4ea89cd012213ec290409193aa273c4e685570e9e03644e789cd13aa0a6c3198091064a03244eb40d993b210cc451819102c61cfa064c8bf139a1d3c4ea89330aae0f441e6839d0eba1cd400b80d909be0d9416c873f019203fa290c62d05361ef43e18017062d13be319853a89d327544ec84330f32228c4c0816b0e7d0dae0e3852081732d341b5810b18362f3416e8c23139e11a427480b90a5113a660d8b4d179a0b7461189cf139a0dac277846883af1b7439a40bd99fa339c0b48cf11a0a2d8c60d8b4d017a075c085846a835704cc0d541d798362d3416e8c231872339c4ea89d7139a124c174846b0176075a273c54513ad01064eb80590a1a01041bc40d5939a273c3a780d486d7306c5e681e503690cf61538109001906d6374835a805f275c028802f0679008e67389d519fa275c60d83771ac635942a7836b10ce06d4176802302cd0a664ea87bd0531124e67e84930b6202f225cc74f0b0905a660d8b6302d106ae0d58192880f306c405840682d305a46118c390dd2008a1bfc74f0bb20dfc366444b83761a0c2b944458d0603140dd880687bf05cc23643dd939a155c3a78929088a1b8a1b0c055005700ac05582f2805700ac1ee405b80b6273a1a2c257097206ca05bcc1b169a0a1c6118c3913ae2f844e889cd07e6169405d82ed097202dc297414796c6306c6738cf11a0a112c17a81cf044a0ba45ba8b73028e19bc1a2422599ce33c4682822483cf2d344e6869507be04340f341718c96005c0b885c485470f342478026844b0a8c17484e70441006e60d8b4d139a1e8400d80bb028e0d8411244ab99e233f468284e883af075c17644a387761a0a118c8af1162176413f83bb0eca1cda0ebc0b70869006e60d87a10042006c1a1823103ad0f660d984a30042006c11886e886cf2f8425589d0855b2f844e889cf179e0ecc156412d825a0f6202dc0170e9e24a40ed836700b60db433885d50cfa1f82274cc1b169a273417480bd0176013421a810b09d1075e08581ac82cb075c0b24363923624ec1b145a587e605bc18485e68973306c010801b017608c43d784b88b3b1e1409042ad8f7217341564407880e0d6a28ecb6308d214745ba8b73021619bc03e459b9bba11d434a87cf1b92151c213855a8b2f0a1c6118c3918b61ba2255c9cf179a121c255458d809a1dba2b8c5d90ae107ae13d81ea889b374c12542ad969a273415687b88883036c6fd424b9bba151c6f28dfd089a0744125844089071b54401435586b630c460d8b4d139a089c3b682ad8b2211ac24180b9086900a63a78557126619c415683550c6600a22c4cdc9049114be21a8030821b043429780688a3b134c28e85cd03c9150e6ee8546807b377401e40b5816a01a229bc547063d03866fd80e0850f0694143417582ea185a070cde501c1145e6f281d11bfa14da070c51701c102c634b8d430a820ba4232801b0162074403485428ab711942ad453193ae005404d403d8a8e00f2051c7711bf610e429a86950d2e37442988de501450d466fd82e506a21dc20fcc1f905b911fe460847e8507358c2a782828aff37242d4457d9a9e095c2c386ad048e350c2be43c187da0f022becdc909b115d628381e289b3353c6ee8d570a26)) (q (ReplayFast.packedGroup 6 0x44c06940bb80020324102402d939a275401589dd00fa014c00185d9112e273c20985570e9e0abc49980ff02021864016879501d602ec25986df01ae1f8c2b8876b05f6264c3b0405393ae276c4e8805309ba14c2046c36d07960a444ed407d92fa24bc1b740579ba2147c2a184651bba145a017cd430a120332001c9cd0056055c001844f13b9000e015826313b6275c4e6802b000634ec4ee87f713aa1e6428886df0dba1cfc0464003939a00ac06189cf02ae2f3c6188c5b00ae110c21680bd1a860f3415d8c5b1af237246738c31179e0b7460d8c2318720d6c3748cf1034a0b040dc849d08de11b4293847302de353c27684f90d2e377467e84631aae024403e86ad0f9e37440708ddd19fa306c6a78bcf19ce27546f88df301b616b421084231b92000c1c487710d2a374412583770a0e1e8411383b317c204f4128802f0769055600087bd02e101f660d8bcf139e339c4ea80c50d2a358c6b2854f02aa219c176807d0f42089c1d98be1027a08ba02bc05701c727544ee89d911461fdc0588799130205ac071405788c60aec12a823704820a8c145832301161c0c1ca834b069a015a0abc9d70186273c4e8815d073e276a071c9210a22138436e88430e7e0cdc17740239bba353c01140c393ae055c4e689d50e9e03fc01589dd01c600ac0ab83cd139a030c0ad818e81c70594350848b0c6613a2014c2d9005101de23183cd0576016403b833b027a038c187415b93ba005c4ea8437087e110c4ed85df064e056c2ea81910ce21b7416c873f05ae062a0adc0170e9e1cdc248873f0ab219f4346815b0002203c0b8419193ba22fc4ea85570ed61d943988139005225ec1b287bd0e0217220c7c0c302ae00ac4ee89cd13aa0f34193818d92661d3c2ab82d30c6602fc00b8437087e110c39f89db0c4615641a9864b05ae046c0c5c00102e31154064c28d0499030e0ab89cd0796030c01589dd139a1d3c39b89d51266155c169861905e218cc33e817081870aec1e68027018627341e589d50e9e055c07f802b13ba075c06489db046e097a0b2c9d90fee26040f540cd9b9203320abc9db02ad056e3a7864b002e0c5c245415793a2275c00a8059079a0944159839e82a7277436a88bf0682053a039c9d104a20c9c26e8072829f1d3c277829a8297047c1da414795161252045c323057100d669d81471a8633f44eb8ce713aa33c40458d050069051e6ab80cd814a024434b86ad0ee2151c213855a816327644c084788047031428387cf00461132046c8bf13aa260411d83490b32068a045cd3b19e213b468280a5016214fa01acdf11be616b412982e88057275c01a802b139a2754451808b0fee169c35a874913aa1e644e688a30b4e162c066827a811727540158035041e27343a488a3011a273c2ab819113aa273c2ab808b12520a6408d408d93b627344ea8035011a13ec09280f6811b02341c940ad969a0a1c4e680ad0f762dd45b9810b0c3a01f2015c02b0576276427d8035139a051c36483a8828f00ac4ec832509f605fc4ed41318b0e355c3568247009d00ae4e6803513aa00ac09289d0805700d401589cd13aa1b24272805900e1049624f89210e92025c2ea864b0f861f543468736812f1d2439786d30e7607ec2e888c30d361a1c3e9402b93b227344ea8035028e04c44e88921024a276c1e6809708a20fb415e80c300aa184c015414789ca2732098c9cd13aa016401a813100e21b14363873f0a0604ac04f407192421d2439a873b0baa174428183db0e7e12141eb869b0d2201c2098c9cd01ba0164128817713b5049635e87ac80af0a5c0f8404f8d2a1f3c2a3841503a20e6c21c8dc9084d011e5a68287184630e43748cf11a0a0ba46a189cd0d2a0314086858c806b275c6a7804f006a0494023804f139a00d402b84f709e213ec09889da824b2d8c67381a518360f7c0b982870a02149c61189d113b211d44e689d511461e6469c89210466015c27d8105055202dc48a838718b6380c67e8d791bba30c40dc893b06b630e423987430dd20f641a784ab0a6a161c6a186ad1aae091c34a87cf0a8e051c16c87f7130204943384147882a37240a981d0826327541e6805901ee102405b82ab052e094423b405793aa2764451879907da015c4ed859f0ff20682082c7c3121d013e4eb84c7009e0fb445f82d513b6136a027c04f13b50316284818e816f16d43d683870cfd02463b98512809f275449089cd009e0afc3de87c30122025c1f483eb016e024404b83eb07d2013c15f804708e204f429883cd01ee094402c848f02b604c40c3819c816f274438287d9079a11442478360814b353c27c409193aa013c67e87bf1af21f0c3de82bf09b60d6c5a681a518360f7c673803518b60bac27d8e0309e213dc263892102e6011c4e6814f0fca0b6404884fb0fca0afc26d81c7027a14c41e680f704a201640ad844f026208a2048c9d117c20a1c338844f0052308c28089151bba2d8c0c287650ed619f461881b90e0e2f3c49d83cd064e03145fb816908e61d0c112834307660d5415b80b7028e1e8429a8d4504561ab412380911bba33f467389d50f3234ec6a785090a0e079c25e4091812234ec45189810fee0c6441c80930b3e07c408d8297028603d2048c5090d2a1f3c29b83771a9e141a027c03509f62754490890e806b275c4e689d50296) (q (ReplayFast.packedGroup 6 0x85c017404583121f94139402793ba1d9c36a8621081e19ca010cd3b1a86353c04881e90a71001e4ee8263003222fc7018003034a306c1ef817313b627344e88be303f2140461189d719fa0bfc20d82a708e20f3402c8d4f01ee273c5e6874f0c5a248c1d98251000e277436a80d70c41001e61881b9027a0e3461c820d0326316c00b8021004e06d4022837f00d20c6c2d28ce905ca35e42998cf105ea161c003806500661a544c0859280470884011824700ae353c0a4404580a60dca00cc01913ad001e4ee87f7000e34ec05a401d93ba0b1400e84f4804f273c2a88086803b222c4f482d102a1006600181a504c6306c1ef817313b62734184846300e60384618838106b600645f08287184630e40dc820d003a273c5e6841306ce121c1d984ff07722d8c1e6832718b6089c679849d02de0144034809b1af2009c0228d4f0a66273c4ee89cd002e098c2ea81ed00060ac42ed867318b6121c3a78bcd06b6306c6ee8b4d0f0e248c0458461070a33f417a85870d5a091c06a89cf031a06fc0aa40d599d21ff46a28d570d2a1f3c226837702ce141c5ba84351a7617ac2f6878b10b2260441c408b939e1b741c786330f3a19c2022c07301c2098c5a681a5183605cc1c08019050e308c0dc8c3118720d6c00e836709fe2f845e683b3139e121c4ee8c5b044e33cc24e83df041a0ee40b789cd0826014403489db004e1d3c39a81c51a9e14cc22e84f3013635e41938255079a2d8c231800301160c2415883a71bba10b4221818d08b633a417287fd19fa019c1c682f51a8a135c13285871aae02643568695008a091c3e7844d060a040c0b34027813601cc13189cd003a014407089cf13ba0f343a789db08c6000c04582b1074e05b41ca82a3004e1cdc0c28923037e04ec1f28813139e000c15883a7139a22fc1378067071a0ed43ad850f023e048c07683c9086207bc179833f07f21a8c096409b80e6273400e80e1139e277400b89db0e9e17642bd8729092207140c2876b0eca27342ec8809000622fc49186cd058a0c8413780671276143c4bd80d513d101464ed82ff0005011617e82ab0156015420c8118803b000c4ed808b046e0c9c2b4801c806f24ec1904025806e198a00cc00300e6038400c89db0116273c0ae8237003b0c9c3bf401993b604f4231800301160ac44e6874f04a200641e68059042a0c9c159819d0d4a007411b848f030d007630c80450b0207841e386c1029500664e682510e9e04f423180030116006400e8051061e0f341598025033a0f1c04d86a50ac6248c3c440e193ba120c4e640738006276c045807281af0a4c339405d813203f402e826481ab09fc445888481a727642d3819b0e320982066ccfd04ad032615389230e0a0bfc27340c5939e1d5c34f40c39be237cc3ee841f043620542fc83f707f61c0a05ec28b0969015e6e48056811709c404540b59a8616cc03240038006275a050c4fb0249008e6a780b48007008c00181c280e308ac32f8076804701c44ee87f7004627343a48003038a1adc312873480e327344ea80a1004604944e689d5004613944e689d50142008c4e8800300b2071403840bb99e23414174857c814302844ec89cd00461d2400181c509f60f2c39a40a184c6008a015c7cf0a8e00ac03b409d9bf601da046c8bf055101de20a84390a9900ae2bf8dfc8047275401187bf0006008c0e189cd13aa277403e81c500ee15ec3a288090056264c2ec8897110a09fc45f893b068d01de4ed802301aa03dc4eb40359a8604c2011c0230006070a011c9d713ba008c4e6844f13b603dc4e789cd13aa054c011402d93ba228c3fb89810f3204dc01585d10621008e4e689dd01c635e400181c5117e04e44c08d3b186200b43388c5b13aa00d45e780bd1a8601f44eb897b0eca1dac29e8ce719fa0d6c5b18c1b038206fc4ed89cf00ee0ab43b687a117c206940b983810fbe1d0c0d9809107be0bac23983f3014a1ab41238d79018a37743e7844d18b62d344e68d4f0046141c086837680ef06144eb869100ee121201ac67103220db2016c9d7000607144e689d100b209444ea80e3005a05dc4ed402d939e023424f814e805727740a3849a8007000c0158262800700ac4ee800313aa22fc154802d005627744e6844f1a9e00ac4ee8003117e27544908105005a03943de82d90272260469d8ce7169a069460d83df02e60e0429389cd13b6121402d809d050e308c0dc8473069e33f43a18c3118722f841ad807d127a24ec4bd82591bba35e47018b63009a00c427f83451b9200d204ec6910ce101963568064805b00b44eb4065848e372402b4053939e18cc14d402d93aa000c01589dd139a00b402980f713b5014e4e7862d0f7a053a016c02b000627744ea86df0dba1cfc31689db01ee273a001c02b04c6000c015862713ae273401580530006019401689da80cb27544ee889713b21ffc05880a10b3e26042ec806513b217644ea80a10b3e1b740c186cf112e1ffc058879900fa04bc41e820505b21094495823080cb080c24a87c1107e1b3a016c02d064e090415d89cd0006275401589dd079a014c404825508c608dc05d80c90af600e403287070186277401c8809064e22fc2ec83cd0aba084c07a829703e20c3404e82070ce1030e06181ed0236157410980f5052e148c0cc81410459032616c80c38256) (ReplayFast.packedGroup 6 0x308c6bc8dc918721ba41dc834f005a00bc5e7402d93b603dc70183b306aa33cc26585350d2e00b2017c48713b6372400384db09f627340e187071c06316c27883cd00060a9c52484f71a7237745a68cfd04ae14d434b802f0baa174431a83db07460324085821b0062101411385410bca350c038402f8006276c17f89cd0e9e372400384db09f6070c3838e0309e20f3415384f71a7227646ee801d08ba1a0c46180c303121504121807707ba0d42016c3b313b603dc6ee83550bca350c11586ad009e353c6ab402993b21fcc2ec823306c604bc13f87a4804f1d943a287368047001c45f89d91302276c3fb84a70952136c00189cd054e0f3401187490b4e1b24068873b0c6a061425f81ff0f222002011c9db01ee008c00384f109ee2d3414381a518b6115c5f081750fbe27344ec87f713021b6c27d88bf1c0612944ed84db095201b42468003061211d46188d390446176444881bd1836060467e840d19d20d6c6118b6300de0d3c3a18c3903661ba429a82e5003a2f3c00881ad06b633f400384f1000613dc4ed84db00da0c246188d3913b237745a680111a9e04fa011cd791a720a1c5f0817518b61f7c0d28457000e13ec206834f094a136c254806d1862306c1ad801f18462f3c61c86e9019a276400384a9091a13ec25289db09b601b407b8dc909e213dc62d8e030fee11d469c8ddd000600446a78b63169a0ecc67e835b183630c41aa83e70a6a1a5c11586ad0ee2151c6ab869501460c7c06d81cc803f22fc001801f1399007600189cd0e9e1a0c064401185fe0f3415384db16ea2dcc0858111021e102c0c481b708be004423d870901020a7a00cc9d9139e104c3a780d903d5001e00c89db13ba001c4ec89810fee01d44e8813d0006094445f850f00660804021821107c500664ed89dd000e27643fb82630a2207144c08075117e143c36f86dd000612041ad8c311a72306c4eb83cd00320b2400e8d4305ca00841438c231872316c374401d80322774131800713b226043fb80750006144436e86df09c2264c00e8d791a7233f44eb8309034a306c0b9838107be0b2467485270a5a0d3c701847518b61f7c3a181b30a6a08ac03286951a9e355a010c7070875007e3a784450191007600e89cc8033000c4ed82ff19fa277400389d90fee098c28881c5130201d445f850f0e0e13844c986df0dba0d6c0d28c1b02e60e0461889cd08ea34e41ef826f18b60e3408e87df050a0064106840d0b2e17941a782571a8614d4115801d1af21ab4123801f1326265c45f89d90fee1cfc45180b10e02215c42183bb0abe1184341401f9bba1ff428486950f9e11341bb8d4f0a0d007645f87f711220b142ec84f50462246401b401993ba098c4ec89810fee12644c9899718b601d41ad8c31139a1b6c3b68b6318362d344e682ad009a04a421a825911e618e44968402800f06941318c1b07be05cc4ed89dd0006273400c8e03117e001c240801d139e0ec4209874f06ba18b42808c230f0e090c4eb8cfd05fe0da418483cd004e30c40dc835b187208342068c5b00b6005c1bf86e919d235e4172831b19e20bd41f9801f1a761fdc4c08511015e0714225401f814a350c04880650d2a353c6ab401d8032001c00189dd04c622fc2408e03034a306c1ef81731bba276c4eb8cfd05fe0c241e6802718620e041ad832718b61f7c106840d005233a43a183f3004607140dd802d17c20a1c6118c390dd20b9467882f5014a007c4ee80230dba1b7c00c81bb000e22fc4e68809058a0b0c36687d5127a008400183a70032001c4ee8263117e12044eb8cfd079a009c61889db034a306c0b9838118b61f7c1ef820d081a00a401186dd0dbe1b3448786fb08b61f5449e82c3139a0b1440481bb038a06143b28067003a143c4bd823080431cdc3a28021003a00bc27040218006006400389dd04c622fc24089d719fa0f340138c3113b6069460d81730702316c3ef83df041a103401480230dba1b7c36687d5127a0b0c4e682c510120c24674874307e60d6c193802d050e308c61c86e919e20b9417a80a50376380c6ee8745003a0adc3048dc90041007e6bc801f08ea260405787071a9e161c35682470b36355c6a287fd007227343a78bcf07662d8c1aa40398d06096c023401f814a34ec6a1809100ca00e400f87dd1b9214fa023c273023900e6030880c805f264c118402d8006094401740238006275c1848263034a306c0b980070032277445f8481079a009c1c083df13b6316c3ef820d081a33f4618802919d21d0c1f9832706b6380c4e681390ce226040c28d3b16c606cc05280470006275c1848263169a069460d8173000e00644ee88bf09020f34013838107be276c62d87df041a103467e8c31005233a43a183f30272260469d81b3014a27343388b630eca1dac0c2897d12f60c9c1ad82ff1c063774161807b0072096415b8bcf03aa0794235835509261e846a18509012200b45f0802301b6372401040479af200bc1438c2318721ba41728d43012201940238d4f1aad00be4eb83cd027a042400a850d005a0ffc2b0402d85fe275c0848215002a0e34104402998b6098c1ad80030612277445f8e03183637745a689cd00fa0aa4072849f090a1f0c6bc8029127624f416c8bcf16c605a409c802d0ce20c6c4bd8d3b0d2219f41f981b304b22f845fb8371032a)))) (q (q (ReplayFast.packedGroup 6 0x1a7c06783db0236155413d838f0f2e0fc437585f5098900463fb88bf13021952007c9d904f6264436d833903f9002e4eb800b13b6000c00383cd054e136c0e180208017002c4e8801b001e273420989cf00060a9c3a789d9000e248c3c3863f018a09ec00883330fea0e743694011939e152c4ec89910b4e034c26885f50f221b4a007c9db000e136c0e1870706b6306c69c800b179a0b744e789d1090e0694237861717c20ecc28d846d041a30c43dd8c3918b6134c1dc834f139a104c00d83cd00060a9c3a789d908ea1e1c0118d790022003c4e689cf0e9e1e1c4918413079a000c15389d9130222fc36d870502420bfc0a28188801f372400c8e03001d006620989d9139e1d3c3c3827b03860f344ed84db07c205fc39186b3065e00642c1858f077a1e0c13a848f018e08fc0ee8089086205e2011c9d904f6000c4e685d90fe6224434183ab0e1e0c7200dc00709f627444e6800b139e1d3c4ec89230dc2104c13d801b0b4e031404b87f50045006e00589cf000e13ec4e889d9003635e469c8bcd05ba121c0d2846f0c2e2f841d9851b08da083461887bb1872316c26983b9069e2d8c23a89db09b6306c0e18707003e00ba011c791076d006e00389cd0bb2070c4ec88910fe6002c4e7874f13b6136c49186e10826160c38386b307da0072008c2f901821d7a007cd4f0a6634e46ee8b4d139a33f42be82570bca09243b685ad01b61ee407d8b630061002e00380030016042404f400b93b2003c4e68393079a000c4ed80f7000e0044184847509b634e462d8b630036380c0058991139a169c00182a70fee088c3d888bf0d92176c1ce8671072e12bc0c284bf03fe191a005c00b13b226442d385d9075e133c16d863b0a2a24ec3ea400b850e2f840ba8ce90fbe33f43a181b3169a0a1c5f08175001633a429387df08e60d3c29a8d79000e276c26d8ddd139a070c3838dc91a9e1a5c12484d90b5a036c6a180fb09c60b9200dc9cd0e92000c153800713b60f8414a8725073a0cb439a400f800e070c00889db09b62f845a6828702ea306c61181b9186230e41ad8c5b0dd234e4005820d07720d3c00d8dc90e0e000c4ec84751bba273467e802304ae380c29a802d0006276c0038011004603dc4ec84751a7227342ec800f00521d94077400f939a276c07b800700062d8c2ec80231c06070c26d8dc918b61c1c1e682a706120b946a1822b03d200ac5e7874f003a1a0c1f6840b04b603c414482ab06ea01540be808f0106003a016cd791a9e15f412485e50b5a1db407d802c80670a54392817e805b2d8c026402b99d233f400381c313b6136c6e4870706b6306c6188ddd169a27341d983550ffa142412281e30ee2151c03b8dfb0b5a036c0d3401b98b6276c00384db03861c1c00182a701ee00444ec84751a72273467e82ff04ae14d40118e03003e2f3c1d9801b0bb2299c6bc84451a9e15cc3f2802a8037276c00384db01ee070c38380030022008c00f8bcf0766380c17f88bf13b21fdc62d82a7139a00b400189db000e004401181bd05ca33f44ed80f7000e000c00889cd13b222445b18c5b18622d3426d81c30e0e008c00f8bcf07660d540de8ce90fee260436d818100de006c45f82c31c060bfc1ad8c1b054e0c2423a8d391bba00cc4e682c5179e33f44ec89810fee316c1ad8c1b08ea30c469c8ddd169a1f243e38049132e264c12c8d4f027d00ce05484e70216353c09f402d9af2353c01588a30fca02c424284e710b6215c49e893b094500ae4ec87f7139a260436d8c1b08ea34e46ee800305ca350c11586ad048e355c34a87cf007a0ddc28387fd044e16442d0806f0f5e160c2d181a906020ef4295402385fe136c0e18707075a0a9c1f08463052a09542738725043602541e98235098202f2008c00700060044084809e802327640088991139a169c00389db01ee008c27d83cd00060a9c0158bcf124600b42ea85db077e025a016c9cd000e27643a48a4908ba001c4e687490e22248c31e89910b4e0f3400182a713b6136c383806708fe007423383ed014e077c13682e70276123a015c9d908ea34e414381a5000e316c22b8be102ea1f7c4e68011072633a4239834f00060c2467e8743036614d44ed80f7005635e40118b6309f6380c6188ddd076602b461c839905ca350c11586ad048e013c6a78d56805727644c885a709f617641d782db099e009c33487d48023001c4ed80f700462d8c27d8287034a316c22b8be102ea1f7c4ec8475186234e460d802d13b6001c26d84fb01ee27340e18707079a000c15389d90bb21fcc448837d05fe009c0148011179e1d3c491801d0d060fb412d81890d6605f4121827512220e942cf8458802327344ed80f7000e13ec2ec80270052008c5b18c5b06b630c41438c1b184630e43748be102ea1f7c67e831b1a72095c00182ff034a115c1dc834f1b92070c70184f1054e13dc4ec847509b637741d983550bca13246a1822b0ffa0044284874f048a11743b880c30a8e0272008cb4d0766001c27d8cfd13b21fcc4ed8dc909b6070c383835b1836380c62d84f109ee000c1848475186234e46ee8ce90ffa00cc2848489048a004401587710892151c11e844100ed00ce00384fb139a276444887f31836380c62d84751a7237744ed86b30db606040378d4f044e355c3fe82450a0e1124015402d86b6) (ReplayFast.packedGroup 6 0x2c0ac832b02860a9c1e68005139a1d2435e89d90b4e1ce41c585db0fea1e0c006c9d9132215da004c00500161af421489cc800b27340038009038600044ec800313ae002c4ed87ad0da20bfc1e682a7000a27344ec800b00121eb43688013089e316c5a681a5183605cc00084751a9e000c4eb830919fa34e400389db00222f841438c230a020f543ef852d069e14cc0108d79001a380c00d84b9025217542308b63066a0f6c133849f01d20d7c674893d127602ec28e80310dea1bdc12c885b109d006e00189db000e00044e689d9001600243d686d1004200347018d7900220bfc009844f08ea34e46a78c5b169a069460d8173050e14043ef8cfd18462f845e783b30a3a095c2c3800313ae0c241ea852d069e14cc3568247139a001c0e18ddd13b6008c674873f006637240168502800b273c20984b912461d3c2ea85db00fe099c3c1858304f6006c1e483ab000a024c2f784ad017e07bc1c6400d93ae0a9c1f0846304d20584392815f072a00341458117058e1c0a011c1a5183605cc14385010fbe1d0c0d98be1179e0ecc6a783d50a5a0d3c2998c231bba02ec26680db0b11008600189d718b600444ed89cd13b2002c00487ad0da21d9c009844f000e070c0008d4f112210443f9856f0bb213d439b88af1162008470180328043276423a8b4d034a306c0b982870a021f7c67e8d3918462f845e783b30a3a095c2c38b630006275c18483d50a5a0d3c29980070386276c01989cd0eaa1d144ec87f3112211d469c8b4d0faa00a449d866905ca018c1d58d430db606042ff8d5700de2dd41228dc9039e091c3fe85748023273400580090006001c1d6844f038600044eb89db016611c400a81c706d6123c0e484c1006a00ba004c1a5183605cc4e88be303f214044eb805913b611c400089d908ea353c001830919fa002c69c8007139a316c00883d50fbe14b41a785330012380c01089db13a2001c0e3800113ae000c00a833d004500864e78bcd097210441d985db1af22d8c1e682a701720bdc1cb80bb059e33a2004c3e1001100064eb800b13b6000c4e6800101ba1af43a489d108e2016417f83cd004227344ed800b13ae000406e80f68043273c2b58505008206ac49181b08003273400589d90026001c4eb800300421eb436884fb079a0a9c01b89cd000e002c01087ad0da2009c6bc89d909f6380c524800313ae0a9c1e684f709e2276c17f81c30022069460d83df02e6316c23a8d4f061233f469c8ddd00020fb41f483eb016e3724292848f19d20e8c175852d069e14cc34b802b179e248c3828035050e14043ef87430366161c35687710a8e01dc6fd87dd01f21012015ccfd18b606941ef8ce905d614b41a785330d2e05cc6ee89db05ba308c28087df0e8606cc2c386ad009e1dc46ab85471a8601dc1728dfb1be2036c1fa84690dfa058a000c9cd000e002c01087ad0da2009c6bc89d909f6380c52484f709e2070c0088b4d034a306c1ef81730026316c23a8d4f0006275c1848cfd1a7237744ed803f0056248c25c85d50bb611845b183db04ce00043c8849f19d20bac296834f0a6600bc5f08287184614043ef87430366161c3568247009e355c6a182e50a3a1acc01886db01be10d2015c00713b2002c00889db139a00843d686d1038600fc0138d7909f6380c52484f709e22d340d28c1b02e6004c62d84751a9e000c4eb830919fa34e46ee8bcf05ba308c28083d50fbe14b41a7853300562f841d98039179e2f841d989d908ea353c69c8cfd0006275c1848c1b034a05cc62d82dd07aa14b41a785330a021f7c61189cd000e002c01087ad0da2009c6bc84fb1c06276c17f80111bba00ec5a6851d04ad00ee2c386ad048e3724016403987b602dc67487430366161c3568247009e355c6a1851d05c900de4e78413124604a425c874f0dc217542ed846104f60f6c19a826705ce1e4407483ab0ca60d5c1af801b0be217bc4c4811505f612b408388db09d500d61f483eb091e275c15383cd00b2106c0258109030e0aac20083f502f6039c04a8751060d00be4eb82a7079a01642b281090556046407385f9012a08e4127830701e6049c01d81f4805b316c02787711aae151c6a180771bf6036c3d584cd0ace192c172402b93ae0a9c1e680590aca005408482ab023214942fc8095059a0b2c11c80cb060d009e4ec84fb0ece004c44887f30bb21b3439b84f5004e1f543aa88af116224ec334806304fe0eac1c18653132a18143c8856d0ace160c1bd814c8043001c4ec800b0022069460d817318b611d46a7800313ae0c2467e8d391bba276c4e88be308e201640fc850107aa1f7c296834f0a66008452783e907d612847018dc9004635e41e682a700961a5c155852507ea0b3c6f88ce90a821d0c25b402193b211d46a78d3919fa000c4eb8309183606940b98c5b13a22f8c0fc83d50a5a0d3c29985010fbe0164003800b002237744ed89cd0042275c00589db139a10444e780f6804335e427d84f109ee0f341538a491c060aac01089cf179a12e41d9863516c60b3c05c82e504ae00d2011c9d70016276c4e68411139e03da010c9d713a201641e682a70556005420d8471038e042424785250232072c03c82c7059a0b2c167803f060e067c1708133049e064a00dc59d13b1006635e89d90b4e1d3c4c8863d0dce074c4918013051e)) (q (ReplayFast.packedGroup 4 0x44ed800700060a9400284a9094e12344e684f109ee0e9c1e682a70c6a0aac1b680e7139e07c40e38109010900160008007064a00044ed8005000e131c0e481c2800b275c0068005000e273400480dd0e920004001832509f60e9c1e682a70c6a1c840e1863b08ba1b1c00582db066a1f543468666801b00044ed80070006275c15289cf000a273400480dd09b61d2419284fb09e213dc1d382ff079a0a9c31a81c308ba028400582db07221f5402e824309ce01b409a83eb0626066413c821f02320864012400b93b6275c15284db087a14941f5831500da026440e4009800a00244e889d700b2276c2388001000e000c4e68325074e106c1e682a70c6a12e41b6825d038a136c09e8477102a064c035840a8013273c4ed89d701ed001600381c3000a276c00384db0e0e275c00084c70006273419284f109ee0e9c17f83cd054e114c228863507da02ac02a801d0542183c4e74005800e273400089db0006275c0e184c7064a13c427b83a7079a0a9c31a84b9078a273c00282ab00aa1142002c0e70c1e049c0f940018002002c00289cd139e27640e98197003215443fa800e8003001c4eb8009079a000c15380010016001435e801113a21d9c4e687490c561d7c4ec878313b2169c00683a08023276c00380010012000c4eb8015067a) (q (ReplayFast.packedGroup 3 0xe4e68007000a275c001800100120034005800313ae27340038005001e0004004800d011a088c4ed81c309b61c1c263821304b60a9c139840a8017002c4e7400f8006001c000800913ae00340038001064a00144e6844f13a2276c4eb8411139e001c0018001038e0a9400482e2801b0f3436b400993ae0014003800100062734004822301a2176c27e4009800e001424b84a513ae12a427d89cd0012113c036848d0002276c00184f109ee0f3415382ff003e273c109860f008a102a004c9d7000a001c2548497094a276c00189d1001a274400286d500110036036805f0c2a102a005c62d002e0dfa004c9d700b2) (ReplayFast.packedGroup 0 0x1000e276c00183250961))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000860008040000800040040000000000000100840000004a0000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000860008040000800040040000000000000100840000004a0000090000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000860008040000800040040000000000000100840000004a0000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 55, 58, 86, 91, 100, 158, 170, 187, 206, 215, 229, 230, 235, 250] 0x4000860008040000800040040000000000000100840000004a0000090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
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
    exact (j9.mp hpred)
