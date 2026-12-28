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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22bc45889e88a8b21642a24549911e221c4f44547865e0cc41d045378a6e20cc2a2c85d076d150615783a08a7f136c04d82008a7b03fc08083ac8a7728cc37345398fea1fe41d1420b8416288c103453793b220bc16988328a6b0c9c19183a08a67136c4ed4531865a0cac1d0452f86020c1c1d6452d9cda39f224bc497195114ae24b8ca68a53125c6524527892e328a292c4971941100e2018bbe8a47100c5de452188062eea28fc403177114762018bb6885f10bc5d8451b885e2eba28cc42f1759145e2178baa8a2b10bc5d4444988922e4a289c449172114462248b8e8a1f11245c6450d88922e2a284c00b1705141e2418b328a0b120c598450189062cba276c483165913ae0f48b1088fb11f458044e988fa2bfa23fc47f15e5122e23f8af088d72b8c245846b15a9139e2458ad089bb272c3d144c393961932256c9cb0b79128e4e385ac8943271c2af4279938a09e224fc69d0c6e19c224dc3d70b4220042cc4497993a000464f44818fd21fb44f4447b8322274223cc8cb119a0e8a0bac1750ce511d64e7867114b219ba049c5a901262762224cb8707b22e22217cba5174e05060a089da880b2e5450e8b9688072ecc1ee8bb481db2dd45b98a19169d002e0058b6316e1002e24b80ed09062cd423b8b2709022c5c23e8b07085e1014224847508f2100c0058e7b1cf22a5a005c00b1549100e2018ab288f311e455e447588ea2b2a224c44915b510162028aea885f11ec57c40ed890611dc0f4847d08fe2d245a58b3716722ccc5918b2516322c4c5808af301da11ac2178ad315aa2b3c56181f7158103b657180ed15b9125e241847703d22d7c5b08b4f092a2d145998b2516222c245058b0a892b2d3c59b8a151671122e2458abf077e2b02245c42f1585120e59483db165511de0f48481162907a6241848b08ee11ac2178ae515ce2b7c5698ad5159e2b0c0f48ac0891711fc57a448388fa2c0a240c48108fe11ec57b448188fa2c1223fcaed00062bba23ecafb07ae2bf223dc40508ee2ba2202c449080a2b62224c47508922b2223ac47908ea2aea23cc47908f639e473b8a9488f7002c551447988062ac223bc40508d62b5a202c449080a2b1a224c47508922ae223ac47508ee39dc73a8a9288ef002c550447588062aba235c405085e2b12202c449080a2ada224c44908d639d47398a9088d7002c54f444988062ab2217c405156a10bc2248e711cde2a32224c00b153510be2018aa8880b10142178e731ce22a3a217c00b15391016555840393922a9a005c9c5153100260048a5700150fee0048a5500150fe60048a5300150fd60048a5100150fce0048a4b0015001e0048a370015001600289f9000d0f7600289f7000d0f6e00289f5000d000e00289f3000d000600089f100050f6600089ef00050f5e00089ed00050efe00089eb00050ede4e589c713c90eb64e489c513c50e8e4e389cb13c10e864e289c913bd0e4600589c300110e0600589bf00110de600589bd00110dde00589bb00110db600589b700110d9e4d9800a86b726bc005434d9346002a1a5c95700150d1e4a8800a86432534005431f9172002a18ec7b7000d0c563d9800685d71ec400342d38f5e001a167c7ab000d0b363d48006858f1e1400142ad8f06000a151c77f00050a863be8002853f1984003429d8cba001a14dc659000d0a663298006852f18a400142958c4e000a149c62500050a462e58006851f171400342698b82001a133c597000509962ca800284c3164c001425f8b22000a12ec58f000508e62c68002846f162400342338b0a001a117c583000d08b62be8006844f15e400342218a82000a10ec53f000507e629d800283ef14e400141e98a6e000a0f0c0070a6a00120ecc0070a6600120eac0070a6200120e9c0070a5e00120e8c0070a5a00120d9c0070a5600120d2c0030a5200020d0c0030a4e00020cdc0030a4a00020ccc0030a4600020cbc0030a4200020c7c0030a3e00020c6c0090a36002a0c5c0090a32002a0c1c0090a2e002a0c0c0090a2a002a0bbc0090a26002a0b8c0090a22002a0b7c0090a1e002a0aac0090a1a002a0a9c507001105462828008829f1404004414d89d600220a5c4e70011052623f8008828f11f4004414588f600220a1c479001104fe23b8008825b11d4004412b87ba002208ec2a10009046e14f800482330a74002411785360012089c2990009044614b8004821f0a54002410d85260012084c291000903be147800481cf09a400040d184ce0002065c2650001031e13080088163097400440af82aa0012056c153000902ae0a880048153053c00240a7829a0012052c14b0009028e0a480048143051c002409f828a001204bc1430009025608e800080ff02c4002407d815e001203dc0ad000901de055800480eb02a40024073814e0012038c0a5000901b6051800480d702840024069813e0012033c07700010196036800480c701ac002406180ce001202fc065000901760318004808b017c002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2562281c3fb0a051e0641a89d88eff20c44ec44ad813a12b2135c00104d51df641989d88ef70fcc45e47798fbe27523bbc7dd13a91dce1ec811e86af0d5c4ec435d86ba27621b0c36113b10f7e1f983de86bf0d7c4ec466587ba199216ec2dd13a91dc61df803085b70b6c4ea44098812276a208c41113b5103e20789da881b10344ed415787ba055a0c9c19313a1192e0be89ce80df000c037417982f2273a315c1411396192a131c3d90c55001e003826285eb0bd44eb42e585ca2752171c2e313a90b7e16f89d48cdf19bc4e746718ce2273a3b7c7d513a919ae33589ce8edb1f5c4ea476387f626b23b0c7db13a90bf617e89d685e70bcc4eb475f92ea27723aec96f13b91d6e4bb89dc8eaf25cc4ee475592e22772259c4b313b91d361eb85988e8b0024285455d882a106c4f34511939e24a43374043926613244734041808601044ea855d139d11fe288847f16fa2dd45b9810688ff2d8c23f473d9ac617346b2417b82f6273a396c2b905820e82395c0c301820e82393c3b5111a0e5a392c9d102c604dc23d472393a204c40d481928e432fd43528bf68aef019402e85768e3f018c1d6471d922a29f448646e58dca2b8223fc47f16d51a8e3518e408e371a8c71f46958d2a2c32342c68516391c664ea803d00ca0b7a38bc9d90f32229441747158fb22752387ce1b1c3a11cc4ed470d88da117c4f3470b93b20ebc1da89d50e131e6441b47079a220c24689468187ae0c9c3404705988a1c5c62347039ac6217c6b246fb93aa0b7408882de8df314d41d5839a8de31ac40de83b7000a0eb2377cc8304b23202376cc5318aa31146238c39146a30c21cec39314260e72170c2e113a91bae06b8a1101a91ba609e840e8c7f275417289fd05c116562a384bc8aa7275c15383cd0cb1150e42d885713d1144e3fb87fb0a13154c4ee450581be27f406d44eb841e082224ac46902ba1112241c7c308ef153c3eb425984b21db44e844498b2a2772217c1290bd9102e4e78129047e05ea1b5c36b10be276217cc2f913ad101620589da88070efc2a14129825218fc4e741e990021ff41d140e39242231448740c59a220c64689400b880a144c201842f08fa2e8c224850509d6002c0f4847709062e0c5c2849501c62cdc5b98b090189038e5888b250a122cdc5b980e3163114265998b2116622d1c5ad8b6316d913ae2758b410a1203b45ab45058a1203b42828b5b16de002c5c2451397822f2a202cbdf17ba144c5e68405179d144e23e8b9f0a36148c280cbc1179111f6289850108fe2dbc23e850516b914065c0847f16c62daa23fc47d16b22d5c24a846b167911f623584eb168511ae28086e90dd611f423f86e508d51bae34a8b0e8dd31a1458f46e595ba016c56f46e3991e001c64846db9996001466646d793ae336415f8cda87a336741e88d9e8d831b0470989351c211b064ea86c11c2224dc70946c1939e384422b8e128d4738f42648e3a8d3f39741fd8e5e8a0f39940048e668a0b13ac5a385070d0a11dc59144eb8a0a1a7c34a84ea8d3f1a1459046959612023c585469393ae32fc65e828d13b51a1658c809d16351a0604280788cf71e5c41b46778aa219ca336c8a1113a27a2333c8050b3e1662331cdf1083237ca330c8eb14f623b232fc82d13b119764e885eb05321a5a32dc1350c09130e4e885eb0d2e050414c84c2896f12dc4ee465993ae14bc1d6804f0ae1195e46088c30745195633689ce8ca7015417944c9930a13244ee464d837e07041d042438ea6090c4e74649888e112c4f346458e921d1c3a689cf007e0362318c9e7049a083c1034629941a07ca313c211024e07d2312c0db01c21d3c01f89ce8c4714f41d6803b01c118860e080788c3f08440df812303e918761f883ef074118664eb82f914060bf230bc7e70fe20eda30ac9d90f3222343ff89810c2102864ed80a1015e1032309c52f05bd184641789d88c0b084410446038402081c050860184260eb22ffc08d01ad17f6435886d076d17d649087bd121d17b60f78a0703e517ae34a89d080b7016c4eb419193a2275c2d48469032a0bcc0c88109013e0eb22b9c8170ae5176e36e87348ba71eec1d145cf8e9e1cd22e6c86710c60eda2e5c7bd1196243a17bc2f713ad17265fd8c108b8f311410b8c468b8b20dc4ec425f84be0a541d145c390aa299442945c18c6618aa2dece2507ea389a2c7c3b70f2620da2beca0f01ed00a61cb8a45072500962c78061005200942be45bb9a6a352a2d9cdab07e636b22cece470b3916b61f084b08b57291c25c45a993ae11a417b458d8b1a39422cec58d1c9d165e3df87d68b2b12ec51784b08b27273c336829b0cd5164626384b68b1f0f344eb419593a211a40ca458d9c960fe4726458b94920e6a2c4c46313b5161e36f86dd074515fe408857e8b0b1b6c36c83a28b07099c1d14581852619aa2bfc80f074515f62b889da8af719ac4e745799326265c4f44577827a11940ce45758f32260447345378a6e27622b9c815074515c64eb82fb14760bda2b7c7bf12210bee17d89d68adb0f344eb4569939e1d3c2b4456b896a27722b4c9cf0aae24a433542ab85560a941d04091812216ac4ec456393a204f4232847a8a830ad42a0456187b21b34318862a8abf04f4203455b93ba1b344c38970832b06544e8455987c2154e26d84b08a97) (ReplayFast.packedGroup 6 0xeda1ccc39914820e523b0cc2318711c564ea855512521c5453b8760920b239c14e88ee9207155438a8237846e1952480c9d512421e64119c76d04661de22c7c9d90a6e15142d2858e91f3131c25948f793b21e644c8861091eb27542ab89330ed9010e3cc863d008523ce4ec83b70a8a16943c048df93b2264438b48d9817602f41d042758f3a09d44ec48cf93aa113c01f82dc918b081450f8206917b02ec45dc0bd107922e620183a28c7718ec47e88e4916f1d1c39f48b58a9a100a459c15f074122c61d0864d11390fb646789dd07da276a455c125113f04e43b9489d824a05643b9489b93b216844c8889993b21e6441642eb91da0bac473478f8f1e1e0a44bc3a10c9a047a1f3c3e707c2224e4c18754910f1244443488b898e221e264875490ef248c48b486d856202f441945ff847e17fa435c24b04a6279a434c033017a056c3b8486393ba131c0e584b6908b073c0e683a0907f04dc3b9483d87d60fa41d0483b82f228940bd41a3833e068c1d64837939e08fc092817a906b27744c088bf0ea920ce01a81650ee10f061e088a513b10b0e16182c5074120c646388c9074507260e4812503d920be4178893077a2762417c89913a920b64ec888d0c2120ae3a3873a9053177c399482781be282406c48258112036a3dccdcd1bc114a66df8d930a511ed66b48d7c8f6334fc6ac47af9a7e354a3d6cd171a591eae2768d008f5333b468046e399da341a36bc6e30dad1e966258c5e8f47312c63247958c6230d23bacc1f18691bbe60f8c3a8a2b145460842ab85562fb236dcbd317d91a4e1558be68a4b2f4c5f345198a321bbc68c451989da1b6c68144ed8d2613b428c852519651a4e3498cee89db1bc427687af18ed1bc636087ad18c11b0634f87ab18991a7e31887a9186d18c631887a5184118c628a87a31825147651784c5098218c228ac50d0f2a2ff2286c2ab0a3a2fa2155c5150a1a2f52018c00f001a0efc02a82ab0061194635581b50de117061ec88c90dba1702327c7750ca116fe4a389448b5f268432744ff9352250227ec9a9120113964d485be84b7269c2d7416984b605a2140c4e50501109e27f842689a313f4268427d89fa09f2235c46b0f71139e2358b6709ce1b045bd451588d6145434f8b688d471ec435145bd8b7a1ed2410c7b10f69207e6f78e00903737b470048199bde37fa408cded1bfd1ff66e38dda8feb371c6ec47f19b1216ca3f6cd611aed1fa66af8d768fcf35846ba47e59abe35d23f1cd351a991f8669b8d4a8fbf343469147dd9a1e34923edc52719f1125e63584968fb331b424b47d79886315a3eacc4118ad1f3e6218c588f973064615400b801630223e2c00b180d1ee65b3851488d71ee42358b3e8f732cec5aa45079caa141a291ce530a0d146e72a8e588a03394c72c447d88fa2fc2274c47d17dd002e23e800b17e511fe2748bd688fb1ee428085230a3611fc23e8ba08f7313a45ed47b789d22f62283ce570a0d1636724858c8d4738e435147b59c6e1a8a38dce350e351ece719871a8b7b383c2de47b19c1a16f2372ce0b0dc91a5670486e48d0b381434a45b39b361a12295cd990a550f466cb85b307a236922d9c5b31b651bbe67f86db8d2633aa293ccbb0a4d148665c85208a3f32d428f46d799621462349c5250dae1b6c657869319811b6e36d8cce8daf1b5c66e449798fe125a28bcc7d0a2d143e63c850e8dc731d427645258f5e14943718c730dde3212371c6e319251ebe62e87ad98921eae61987a9983a1e9660787a397f21e565f2851d8a1a2f4228acb7909cd143636087950a3a14545cc8b770a191e565e08bc28d832d9434fcb3b16a1122e567848a8a5b2b3424545078a5a141c34f8e628a0f141c735452d8a5a1b0434f8e608d83141c73445bd8b7a388c3608e188b7b16f471646e58dca38843608e168dcb16f471546958d2a387c3608e148d2b16f471446858d0a0f446d446858b6636da295c52b07a2369a295c5b31b6914a629483d11b4514a62d98db08a4f149c2948693199114a636d8cd68a4f1b5c67245218a42149c3498cc68a4f1b6c66a45218dae338a28fc51f0a421a4c66245218db6334a28fc6d719c1146628c851f0d26330a28fc6db19a1146636b8cde892f125c28c86ef191914663718c9a8a2f14ac28b86ef1915145e3718c988a1f14a428786ef1911143e3718c9689db149c27686ef190d13b63718c9489d313a4290847f173a1462274cbc1178d139e273851f0a2e143c5cd44e797822f12245c4ed0d0a1a54274848b09ce1b921f3c3e713b50f566c783b11b1905b61ea89d682d705ac4ea816d0156184a310c3d70136188208fc3d902c604dc08f470b87561c2a2cdc3ab13b22604385459987ae166c2cc478993b221a433d43fb87f626b203cc3d7010201e23c3c91508e6275a33bc9cf0d4219da333c3d7016a026c03c462987ae199a302c211024e18a4313455987b21702285c1310c0912e64ed899b0abd127e24f89ce893727744c188c712e1119e2ac89dc82ff1774363849a8013119c00483cb09f2142a0bec9cf02fa286c0bf44b593ba12e452484b48b0316044e7457d8afa03ea059c3db01651a5e34b89d08d371a6c4e8478589722772258c4b113b912ee25d89dc880f101c4ed46998d322742339c673139d0d661ac89d88f0700043c343f587ea))) (q (ReplayFast.packedGroup 6 0x313a484ca1712112ad62c181a2956711e43e3878292a714f44a9460184221802558c325098e12f2557c407021e103a556c63911cd2aae49d893d0a85202e4ee84db038612d2403c80710160e8a195c32b054b09c415288a895530e8c2c385dd0e652a9e08181050aba14f251cc41f13cd0a3614689da904f27541708a3905bd0186030806301a906ee5528826836f06dc0dd89e6954b02d405b83a095471bec38c83ac954336146f4852b153f285c6ea492f8e9624bc3b14a9d811a185254dc8fd13b62a6609d8714952f168c1db4a9593b611942034a9393b611942074a918842276a547c5df0bba0e8a508c08d011e20b207ac0f3142203d244fc163113d29ee2ef8a7a91cb04a44724a6f8daa1e6e4cc897884eb09d43cd89d4832b1b24537419180b216a2032c9d10322275c4e8805108d20bdc0328194951b013c2be4a83939e113c0bd4a7d91fa000c1d64a7b8e8e1cd253cc6c9130e25e2535c8e914d623ba0bdc03f02f5184e4ea82a90c2529be09182110bd929a601d89be94cb02a42024a5593b21e444c085c48b1316244eb45e18bb217840808a5494c3231c3dd4a5f93361cec36a8a5b8412283c1024a59824a08fc0f6419180b2064252bc9d50776233a3ddc7bb0f1d295601d83bb01b91e863d0840694a70eec4ea4a518d921d1c39a4a4b848e07b22bdc0410af51d4e3a9874f01aa00ea523c03b075911ee128847a948b1d9c4144a438ece20aa097c12f02be1dca2c1c0f700d603ca2b9c5df0ae50ab611082ad0b0529064ea803f08a60b7218ac3ab06520e62119c77904660c5251fc9d50f3224843bc8901062b0c541db4a3793ba25344048756837b035c03980d8836b2fd45fb81b5037a0eb2325c17b014a192a053c1ed014e07c2519c9d504e60b92517c103020a279a513c123025e1dca510c9cf0c7a248c335428d851a275a4cdc2590ece08224a7c9d505b628fc171494b898e0d623f8c8310f1d1ede4ec899b0efd1c3e2ec873488ff252c5f189d1139e2f3c0d3847f17d62ffa280c70f0a011a8e38786a287ab0f543f84529929e0f5429446858e1e1a121e8c3d507a11b5e4a587b689db24dc36b448b929624dc24584ed1a0d147e49b851e8d83252c24586c118c9148649b85208fb724dc3ed44e9929613a250fc94b08fd0aae245894b055511f64a5847c8f57122c4a589370f551e564a5848b0f291a7e4a5848b0d3d1466245894b126e146469646938916252c34946f19296122c3784a1d8916252c3608c5e8a2b252c24585148a1b252c245850c81db252c24580ec8c63252c245863118751f2e00587ca90431c3c41045bd8e1e16f2372c70f0dc91a5638786948ffb253c3fe47f5929e1fd2295c3d50a5516ce1ea8d8b0b6528664a78dc2942f253c6e24a158ba217541d1425589c211841e7825509f21d12509c1010072037a506c5d10baa11e2505c13b0ee5017e1d7805e9413276c503c13d041127be2e38c528cef273c33b85510d4227ba500c9c307be279a4fec0dd13f6036a4fcc77f14ee1df24fbc803100a0e8a4fac465027211ea4f9c0b901f127c64e7867313df29ac32a49ed875e00d406b49eb84b21d9c0e1820a93cb311411a8c4690ab0a3442a49e393aa0c1c01d82e293c3277436a89990eb916de2db884e93bf04a431e81f493a737f46ee8de4939b122c4a5850d0b9214543908be2939722fc3ad49c993860b7a4e3c23f01ad270e181830513cd1e76297828905f9024e3ce8355012618424e0c08d011e18424dfc0d9140e03724dec087042607d24ddc03f077617fa4dcccfd13ae347c69089b78e0e34146738cf0936b16343d9859d135d26ce21189da935b26043e2c79111cd002e4a587c513662f844d889ad001526ce274800a9363069c5e6494f9b720fb46dd494b972a04a45cb470f8e1e275a49bc937129e27521eac3d5129627524d7ce5b0a0d26b623f847c9357118c22249a98c2e15c24d3c721179d269623184068097012c012877091fb23f447d83b693472dd40838b7293430eac1cf499f80aa267a169c8bf12f10b3616982cd10a90b3e18a82cf10a9267e0198770933b27643ce85a70c21266e53085c4809300940248770932b24a448b48ad939e24cc31e857a91530a2c13543bd915222b41de89d4915322a44ec4947928e1de24c2c30f075925d626d84bc8c6f273c34e8637093e297433949738d3a0eda273cbf5035e2fda235c72117c61492076c46b01da139a296c0410aae035a245c52d0082122a4b8cd1b12df33c468246b997ea1ae45fb496b9be223f46f9405f81b6017c06b41a797ea069c5fb471593b6101451d840e846f155411b871492cf37446f2427b93b21e744e2827a92cb2fd43588bf692c7306c61149579196255a2fecd630bfa35924b0c28f04d21df24afc929121d25762e282910c21256645f8799124224124abc78d0f05255615e82b70741254e04c80b292a32fd43558bf6809b01340c9494f99561e6c656494d89c6276a4a5cd8d0782363a4a4c855051e212a478c79911e118b63168262928f29743bb40918122169c06b494584c60e8a4a0cd5b1ae124de6558275195924b61eb83a0924f015c434439587560e5248ec66b045e19c2489c91d124e27a2485ca690ca924266ea8de91bf5148e1e6839c86d70dac1d6450190421a542c687b30a02167429147138e26) (q (ReplayFast.packedGroup 6 0x390c2718e448653349c1948d270ff634a2194c9d9065234a25c6cc3f0dd906460c889d6846b24a448a4231846a08c41d64b8b93b21fcc448877c9713302c0e28c0c93df30c461e89ee970f0f044ea4b85875e2dca5c1c03d060e209a5c0c03d0c252dfe54f8de896fb15242e248b382c222ca5bdc7a509d92de660d85c718462ada5bbc23f13792dd61e680b9072d2dce1e680b90735213e59b8b6313461432426c84f150a2132403c3a3100e1e0a5b2c9d708d20aa41794abb902620243fb8abb07352ce65b28b37966e02fc59c4b71984a30e453e4b6f943234225b6c9d91146169c32f4b6b8f7a1f0c1d14b69924223ba5b3c6c50d8e0e8a115c52f0456270a5b2cb6301d92d864ec888d0b892d7e047808d0efd2d7609488e696b7058c0b2854696b30f141d2839696af05840af854696ab27741f0880a916b010401f87768baf175c45a4b538e921cd25a8c6c90e690d862878c4f18c501de1ac807706c1143e49b850e89db24dc2764517926e145a3ecc9370fb1125e49b84968f5724dc3d54519926e146249ac4c90eb5115e49a845713a9258e1dd89d89213030c02987708f3720243cd47e199e2342c4b187dd1a661f846a387e51ab60f546b8881115da242428049639a1626e2411c8c30c69207662986ed0e0a258a148c291104620741194b4d8992260c0f64b4b952226cc1d646bb97ea1aec5fb4a7d8b8e313a2f8c9b314f90a7e48e829f0ce117be2f885ef13e12d26262850288a3114449a89d4968f1af45214a5d90ba09a442840c59a22344c06289848ce719cc52e8670968b1d0c3a889e896872cd42174b41905e22344674a97952e276259fc005076d29f65488a7c967b021c0704b3b93b625142318aef81461042209c46308252a5e54b853693a7021c4e949a593b221645774945934a276a0cbc197033618cc323894485a301ec10342cb9192156206ac2d1059603fc04380d4952b276c09e8a94966b085410789e69667026407e4a6593b604d45324b31842204d452d4a0393ae0bf450182f88e831d043b2873a8d9f246c49d89168d9b1b3436783a28c2f344430b8d12965f275c238805905e52cb607f8ad096532ca44ed4b2b88e610a448a4b2988e2157a593c9dd10261d7222bc4571246273a3ebc9dd117e1f5a49bcc71048e31ba23ec93708fa28ac5f5447d88fa300a515cbf517ee2f8c5158be0964b175445a4945906225121cac32507292c8e264898106b92c860df83e514152c7e046823f03da2c7651681ea963722fc445435f81de04341af46cb850e09aa2d6c6c90d96277426d832509f616b258cc9cf0e8e28822afc9db09b6157a58bc161133d2c561dd803f0dd52c4e4eb8059079a0bca588c8bf0b0e25e2587c59f0e9902ce4258a7f1099022e009800f13b620f426d813b080901ce1d68601011601a6039807f00d202ca586cd5b1bd235c45768a9e96172f3c36d89cf17fe30040d38be10a492c263be89c5160f0ec44ea40ab939e1a7431c867080eb07cc03a80ab0a5d2bbe3cb87b6946b27dc3da47d78ffe1f5a50bc7c70f9216123ebc981142d1f3e3eb87cf188a311c61e8c3114692ba644687ff11092b8e3e4890e94eb13244c0880a942f27743aa8a750eb51ff605f87348feb14f456847ef9a22344c38387ef13a916ce2d987fc8a3f16cc3fa450f8a1e147a274c4e9180524de23e8c048ffb285c3fe4527942e375a1e8c3d11ad2360a290c521126e149c67d4a618a4233da50cc52119e90f461e88a188a57361c2954175808205d2239c9db08e6275a51bc65715d1282600a8ae28f6b06843da49538042254a3f8c1a10fe1126e26d8a36825f2774364849a8243048409749f59332253450449cb939627724cfc0b7133d255e0b189f491571ef44ab483382b222aa15ac2b51065120e24189d48dd3276c26d86e8899f132426742b985722bba195c3e9065528e640a8a6093f337c46f986631471227e1f2889e938b27e44ec44a3811e128a13cc27504f109de13a89c504ed1b6e36b86da81f3026407c4b058f921f1c1d14b038f3224843b64b01930e1d5a57fc9990ead2bf61f18afb87ca0e8257cc6c90ea92bde4b989f095eb26044ee4af38f32264441c4af18f322752577c3e311512bb66c2852a95d7138c3ad4ae98746191c35f863495cf00d406e4ae588f21d72571c83d11512b864ea89290aae1db256fc8bf13021d6a4c7c7f713b918d631a826281f7015407d4641931e1d8a316c6410c592b761e6839e95b71e6447a4ad98cae243a1eac3d50fe92b5e3008a5a95ab1d9c3e48ac895a7143428a85c9034e2f821b7c36f0e06276207ec0f9140603f2034c06900da07c2568c0870a092b3e6b68acd943236041e84acb8042006439b873504b229cc301809895932b0c3994ac780420064300809911892b165fa81b117ed01fe03b807f03e101ce039807b03e125ce350897295871b4c36883a2853f0a7c1db49d38042007c00c860112a50dbe6b1836f1ac9042e5ba810b16e526be6e48dd11bd6207c410858d135e16743d989d30d29262e4c587628487090c560c73714e61cd23dac6570f221e0a18bc31713ad14a63da8528957f1f1c3e483a30da21cd23e6cd130e0e1f344ea45d38f82174a55ec89111092aee1d389d894cf1ccc533873a957318f449188e6857f0afc4eb407583da01d40f94ab79872) (ReplayFast.packedGroup 6 0x275452489d7054e0bb45188473139e275c54482ed13aa0a9c524895308be070c26d84f102a60df43e487c713fe0c1c18d8a3513aa0a9c4ff82ef0bb211c44e884731806161c53382db17aa266c09d803718f528d64ea815313ae273c153837d13fe0c1c278845f06360c0418183fc94630e6c1d743fd93ae117c0e184db1662296c2a983fd0132147440545b993b628c44ea89d718d50dc62e885b885db275415382ed06e227fa518c47313ae11c44e88c09151126be6f885f11be522a64cc82d28d572fd43558bf68a4f149c4d747d9865e22a21d8c891076106660cc81a514691b660cc81a11565065e0d286d9032d14863ec8520892f125c29047db8fb21f6a2c6c4970fb5146e2c6851a8fc728c43f14baf946235225d6ca311a8d13a62748bae88fb11f45d7451798d2145a5cacc01175918961238624971f2e3c4ec4b8397b2273a595cbdd13b12c3e5c189d495ab2e544ee4a0993ae05b402c82f692af1f1c56a47b583321ed24a9c0111411221e00f89528fe306643f84195838a065235fc3ed110d02de35f8b0e806302dc01847138e2627622ebc7c10bad22ae22b8b2a82eb04a40ba412187ca0482401c95713a11e5640188aa89bb0a3426e44ed8f2a13b246fc3ab11bd2f565ea80f2849f28bc12789e693e728bc4f94a8d82022a3263dc09b074131e62638b1e98ef02043334c7580aa151a639c12918bd31c619283ab073131be6b88d4f1ab50a16142826a98db14f407b4621848e1cd22c5c09b01e50ace159858a810b021431048a7914e262a0adc15b02b20e8250eca1d09d931ae15383af170a319e5248b749757049c0bc458b82b62eaa036c20100da08221d8c3b10b160ef2632c6df1609318e3b386bd0e65318612c8732989b313c3d14c4b864a312a5b8cc4d16e10c6e18d86008d83353c6ab450f8d82143a62fc9210f32239a62ec605098e01ca62cc85d0f011e962e486ee8f2b1e542e387a488ff11fc5d64b0b96162eb25d8cd1d1761315e322873a98ab096439d4c518bba2c12626cc35189d312e1d3839a98932d8c4d189cc988714bc4ff4c4193aa00fc1e1845505b530ee51780f6986f0f740624c358e0a30c2616cc2d09d930ce12880f2985f149c6f44c2d8e361e92615cce913aa275c67e8707179130865e789cf13a22f8c0d38bfc983f171c6274c1d88e622fc38e4c19899212d2163c7670e3a2a2439982c7182f1f0c5614c15849613aa609cc670a2d30466f88b4b1be51ce635e87490e71303e41e880a981b149c4d74c0b8ece2b0c5334bc593aa00fc5e24c098f8e220c56a4c078cae24525ffcbff17590b6e16d82dc95132444544890c980b195c48a4c0388ae22fc48a4a33860228ca174cd1b17610b6e17482da8b6b16d42cc406180c20eb218dc31b16692ff629285c897f7071c0e583a097f3010401f876c945b28b410147ef83de286c0f847eb8b92309238dc5c90ee91a166888d130fde1fac4f4459d8d0a1c6c2ce4b9f99e63412102cb9f04092fce6ab8bf19a362ec46a14b8f93022e3a5f7c79916d12fb65fa8bf7036a0f6c3554be98ece299a5f3cd57159d2f964c0897897bf318c28742e18b92309461c403d93aa00f418382e093ff27fc4ea497192e22ec24ffc2e513fe0b8a378c6f109d92f763cc898112b92f6e6f888fd1be52f6634e86390cdd2f5e4ed846313ad0ad602980b70569093e12780f6806300d40184bd584b21cca5e9c0350ee12d2612283c316911eb644687bf11091eae3d585190f5a2f463838ce6979713043c24bc98f521eb25e3c85d13892f164ea83af05b92be64ee898715f12f0e3df8916978314f42be4b09872e00a45844225988a08946234bbf8d921cd25dec9cf124602aa5ddcb6716a51b4e3cc865e8b6f21742db45b98da616e22a8c9cf0d42154432a4bb9838a1cd25d9cbe1176627425dbc6110f2228524b8ccfd13ae2754674870712e12c3e32388228b7316e45874bb38d262eca1dec3bd11220e5a4dac6e513691c4e2d38712976b2cd40fa4bb38b92269c4e64b8f8f3218425c4c9a5152d2cde3c886108d571aac35883b695a7049459048f9929a136c3ad4231988a08c46234773824a1dca3f0c9dd064a23e2023c3db076d009601280468f671ecc2ce432986522e3c3f049cd97122cdc56949af971e26ba49bcb89166e2732280cb8f0a011eb619487ac89172e2459b893709151b0659b8b890d811f8e19487e28b770ca42dd42ab966e0aaa3d5cb3717121eaa3cacb3717121e5234fcb3717121a7a349cb370d251bc659b8b890de1287659b8b891439145659b8b890a29143659b850c81db2cdc07645c997121722318cb89166e18c23e5cb890f95002e5c4800b183230b22c6cb8f0b1916765c7859c97630ca46984baf9712305a5d6cb89182928c61948d3291ef016c2be4713914623da023c0470ee112ee4ee84bb146212ca388c7110e252eae01b89089753176439f48cf93aa0ebc467451997120ca459b8cfd0a3126d65c785bd136923f65a583db11f92d365d28b4c974f248c487417b9242275422b892302f6273a5d2c981011a27625d1c9dd0ffe20d25d0cb89166e1a4c2e489b10a291e8e3d1850e973f05042f54b9d88ae243a5cdc9dd13062be25ccca3d05b52e5e49088bf121d2e563ab8a8b164d2e4e05783ac97231e645b04b0193ba1ffc5804b8f93b6)))) (q (q (ReplayFast.packedGroup 6 0x1e60e580788523021c06f40b38a460a44224805908d20aec1e686ed124620bc1d983a5075e2f1c05c827509be02cc43c8a090ef20c5c16c40b3817202cc04e80f304a1148e15d852291eb2c14442486993aa174c47a4727865e151c46c80570ee221a402089d5072e1c9c1d9876f08b20c5c17b4069810e01a25e3c28d05e5097e473825f0c212a064ea8a81100207a42e98476976b091c3a780d6975315543b7427d84fa0cda5bcc4db027a0802503c4db140d2db63a38b670e692ade6118ab717bd125622784949693112c5a4446b8db62ffc2358b94966704446364af197820446077811105fd2b7607f8b32956703bc0888a028b1704f4104856300a218020b1c16502c60e84395858a9133058c1d0486d93aa155c4948b6b0ed90a4614889d5075e0aec27d886d09561bb2436c29113aa0d3c15d84fb04ea11a44368331065e2d6c2228457130222fc4738129112d21b614889d5075e0aec27d86ec869f015c43642d993b6134c26c824e85230a441f089da852324cc4c08ab3057613ec3fb8469069e0c945ad88991722111416c87bf12b20a421a7cab3057613ec4998981111a1fdc3df89590dda0b5613a834f05aa1c42569c251079a02e402c8c3a95672acc25582bb08d22d6c4948493095e0cbc1988275130222fc55c88e714d604a4217811f112e084c46c804b16961ba2559c4fb05760f341ce4ab1917e2da45378c1513ce106454940f981fe03e2554c749152f176439a4517989e145a149c29311cd099e13381f70cad2a0e01f83af01b101fe03f83ac94ff2d3c4274a6394fe2db2520cd1f0fc51c165bd870502a528d6228844f14632bc43b649b9939e08fc54149538ece091c39d48df818a0f6c30b47938f262a5a357c5450d5e150a467c767119d1f6615b87d88f271e4c3db451b942a2d4a283c51b0a0d234e3df8910919f1d245d4481f83862ac2405c9911015143e3d18c350a1d1c5e0478716901716945e3471192ba08cc2e2470d9ada14aa376c0b915b91b9e5308d088d5335bc2954667986e185a0e7c1cf0ccd0c6e262831a8d4f1824387429d88a2113c47788e7053a08ca34cc5a318b1190e0af8ad2806f2f5c01b462f93aa0ac446746038d7a1c4437345b98d921d2438745918b3e18422b7c8c9155114064c0879a87fb1a9c35489e8872b27045da43298fc2293409f42db949a12ca163c0ed0a49097668f8bac8373353c3d7414b8a8e142209fc3250b2100de4eb803708e60b6c38e8a8911860afc3df8b6b027e16840dc413f979e287c4ed847117c22fac01b82db167214945ca84731512353c3df8d790e3a377415f83ed183a1c0c7018c1b027e2f3c50f847d13b611c45f08beb006e0b6c0a58b4f167214945ca8c291836308c61f86ed00161f3c23989d11512353c3df8d790e3a37744618b6b057e307471889cf0e06380c05c83951a72316c1638c1304ba2d8c29089a318d62dd44e68ce70e2e08a450c88d317be3724194413f98622de409f83a516e906e646f8b74827f2f3c50f847d08e22f845f58b390a4a2e546148c23187e1bb400587cf0a2e14840e48d39101613146e481c3027e171c26d8c3119fa117c2368e31139e2cd438681b90b921dd43d18a611a121f744dc85bb175a1f946ad83d51ae22bb454f8de9103e14046fd8df107ee296a194cdf306510e2e01f83af01ad0b6e4e789d5007e0ebc1c582db13ad0e2e4eb89db0716276c23889d513a211cc5448c0918d50e2e4ea83af139e0a9c4ff846d1882117c1808303166a0ff21bdc4c7011a07c218dc4c1145d0b6e2398c0305b50a6e2698bca82973074239814a80df230c368862f0c86098a01bc437006d013e027806e8453306c61186ef183d077e6ae8d7083732fd40dc8bf681e31b245068b52806f00dc07889da82e7136c0e1880b03be296a0a9cc1b0d3e2dec2e340f188e62924490871d151215bc46182bf16d6275c07889910b420a6c5b940f188e608a454489d708e21c74490856f057e0fb460e8a4909e21e640a989cf01e2274454489d70e3a230c5b582bf07da0b1c12e8b7307561c5c53a40f1838629d4405813f0386136c11f845f079a02e45b98a2f07820e942be89c10a3a2cd438680df03ea03c40b9800685370eac38b422b839e0bba114cc1d08e6052e451879912421c7448883ed0f86301c2cf814a8393131c405414b901629d42638610825722345b080b194c61e0201bc0b90296070c4ed84db08e6273c54482bf006e08fc4ea803f02a613c41d78bc513fe06f452089bf180622ac09583ed027e279c058865b0a5e275a0a5c47313b62a244ea89d708e231ac60489d0827f134c26084b4806f276c01b813f139e0e2c1bd89ff0e9202fc4ea87350e6e071436486bd04b2136c1c58a4909e2054c4eb89530602030406182290e5620f409d84b50402052c04c89c30432154a09fc1c90386276c26d89cf08e62a2415f803706f627fc09f8a4909e227540a989d712a60c1c18d82298e56087609d8a5a8393273c01b80bf04860dc423989db15120afc1bd89ff149213c44ea815313ae11c44a989d103861d9c5f486f30bd61a6410e822d0cae302c3c8872b06020c1c62e84db07d6072453a808f0efe21742a28a9b053623a20e4c125039207d4260822b0452270a29fc0990c050bbe128853e85db17643e487c7177500de2dc89cf13b6) (q (ReplayFast.packedGroup 6 0x1a9442e854515361994344873312d212d2059c2b505162fec181830518d60164234811f08d20f8412182b505162fec1838303060a016436a8a7301661cdc05a8aa50e9e116443480d50889047e399811f04b21d9c4018aa5117e02ca08fc2b517f61ccc28082590ece02cc4018aa480af03d44ed800918d6047c4488056823f31ac3f9888500ae1d3c1b88abe81eb002463589db0bb2015a059cb490502093c26c806784ae1d1202bc3e118d6016423484fb075e0f343768923092a0a6c144830105fd00264ea827713ba158c4c0800912661e6423487f700ae223423b805900ce0fb413d875480af015c21f800880cf27744c087f704a201644ed813d0f3211a420c828d05160a2451c8a8f0b0e0e8c1e6849b07ae03d45498459013a02640ce85990be202b4472853d1642262202bc00909f213cc13b89dd13021fdc26f89d512661e64059811f00a2015c45f8066823f02cc004827713ba275418988a509f213cc45f89dd13021fdc26f89db12661e642348af911ce1d6c3aa81290972071408f828b11b20e6c2b889db08d227744c087f70eb612e4145879903fe06040c5813d11f22abc3aa81c51266239c18883b300ce10bc0068343066a133c26883368167275400484f909e609dc4ee89810fee137c3cc83c501650c4e13b89dd0fee26044ea8799001213e427984df12660c4c13b89dd0fee26044ea8799001213e427984df078a02ca189c31300a2015c03388bf13b9019e4ed813d13ba11a4473875b0eaa23e40ff81290972071455783a5023e0a2c30088d907422314033839a862727744c087f709be27543cc85a9117e276c09e89d5126629ac47c81ff15260c4c1888ba911f910664ed89dd152a12e447c87570dbe20c20ffc1ff0a150ece3008311166909de27d8008828b0574088c1a30339010e58b83a0801327544998043111a1e6423b84690fe600241f6811100120f844ed411193ba26043aa8587114228e2004c04313aa24cc3cc8469022200244ed411193b604f444c400988d227540218933111a1e641e6805905e60a243f987bf113e09dc37683a50766070c26d8a75027a00244ba846709822ac2021c9d50f32010c4ee89810fee276c26f800900b20f3405c8b7500522d641d98947016727744c08835117e0714285404b8ea20442021c043117e276c1f0846900122d5437481c3098a13042338b5b088a051456940438166276c1f087d913aa24cc3cc8469008626042ba87f714d604a431e8a6f00122ca437481c309b6047c14489b311b22d6428584c5048a25d42ca8a8100d1010e05989db07c21f644ea89db07c224cc3cc846914ea00245aa86e90386239c53584c50086119c0948b5b066220fc44b88d900962d645a58419047626f2540cb5b0095292e3a3863d0ce126a654087109207240c4ea4989954a03da4bfc7f31312216c5c8472584a21c924a3c3af13aa0ed41f6898112661e642cd8b2b14d62ab418e83b713522ea213ec24704f923566f98bdb11aa2472476c6a10cdd08ce4ea8799130228c4119854f10622ab2450c28d1625227e4ea88a315b62752434ca270f830a241d6429f853e23b2059c2bb01651eee499863d0ae907fe0e2875480d3180403483ac83f707ec0ff81f283531d3c0d44563926618cc464857489bf277436a8afe822b180408a8b34869f276c09e8a9283af11641d080570ac506a650a873481d306ac1d640e7822e137a02fc60103ae017a059c9db01d202cc234834f00b2094405c83cd15e203d404d80e713ba260410882510fee06a44fa883281cf039c57d4763924622fc473411191420442285c9db027a29ac47c8715182a106620f841913cd06a64ee81c50c9a1d5c06584b881d303a421f81a889bf03bc20442d98ba62ba216acacd17e635b213ecb1d149506a607489db027a11a427984f900b2094405c83cd0afa2ccc08282d909be2a4c06581a884f71b7c2c3838310622f1c3dd41a989ae058c12781a9033904464bf876281d30444074846901661f02088c0b313ba1fdc234805904a2148c1e6811101ea03441a0827b013609f2074c0b313ba1fdc1f689e101ce094402c89d5111a09d423489811266276c3aa8aad11f204f41f281c50dba1b7c2858201154a21a42e98af101d21db416a8041137d1f0613a89d51252276c09e889888ef27543e08476913327744c089d5111a1fdc5d187bf0906272c45f86dd0dbe161c403894d0f4121b6451886c90672b7c4ee44e193ce2cd411d81f08013138412980088e4f02a40f544df93b604f4206427d84fa0cd210cc2191385116e12885628163163c2a280b088b3059444c42c9928e27520a3c7470e7502ce15d84fb079a051c4ed80b316b60f844d582c903210b6620b845885370f8415a8b5b07120dd42a381c7144e227c09482d885030f8414d414784ea275449982810aae228c3b687bf09f6051a140c4fb0501116620e824e850302cc4ea893300b209d42348147111a0a040a3837f01650a0608889db04ef0f844ea8b5b07120dd43df876d008224244df85470a7a071c513414781660d0406882770502116c02c8275079a137c2d48b7507660f345ad89d5126611a422281470e4e276c235845889bf0f844ed446b838e20ca1efc46b13622ffa059c4fb01650c5e08283de85b314f44df8041007619ac1d680870c4902ce05983e113b5) (ReplayFast.packedGroup 6 0x20c45cd4bd7889e0aa44d542c593ba1fdc1404025858a00925eac8311797260c4bb429787561e8a149c29705252f1e2ea85d110612ece1f88546975327743ff828097232754227803f0df50bae31e892305d52e063bf87b7011e035a3cec79d07592df60948b4c80d701ac4624a2d817226fa100ca2d04012de656681b9837235ba577c4fb057626a216dc9dd05b612da514c7f7117e2f924e6c1290ae926a619284d0929b094402c819c8453136c11447a38a7a1e8c1d648fd967223f249bc937139a273a271c4e313b513a62748bf508fa287c5e78bcd14522fda2f1c0bf0bc5128602084a08d131a244ec44cf93522762114c94d13b9076e267822881670a9c059405f83b6017a3c9c9d911461e4a0ebc1d713a102c605889d882e705cc4ee451587c22bba287c5150a1d2a1e4ed813514b602bc38a441988b2106244cc5151131240e48189ce8a031b5428048a9901222a222dc45b13a1157e15d855e827f04fc4ee43298652277234cc69913b1202e40589d8919f1af446741c983922772505c44f180525fe5c889d8927f11cc49f45ab87d6073450544b193ba16ac258497793ba1d7c5438754927325dc4ee4083865a020a079c25901e5012e49c804a924f25fc4ec4759857a249a06ac75901a92c5e0e08c7685830b0458b47d987d21f621b8c7f906e11b6640a86d886d70dac6b1490992120f7a5b8c01d003203a25b2c023003e03a241bc03f106d2d6602080d6969313244c18ba514b104ae09589d8966722fc4984b2585fa01741794b1d917e2e6a29fcb3105fe14fc2a9483b9076273a58ac8ab05bd14ae2958d6d1ade1c0c69d87ae960f1d3c0554ae995d2276257fc4db13b50cde19b89dc859b0b341db4afb87ba1cf223ac63908e92bc623989149447288c4ec48fd976623f24a6c94d09362a2c3ae416382c62772502c9d705f6281417e47e193ba2fec3f04a23898e070c4ec808d06b20d74053811300d126d66fb8e2f136908464ed8411144610320cfc2bb152d055e108819f02ad2bbe27d84db103d0dae6b2836f06d505760ae89ce95d309c41ac4adb93ae0aec56d4adf808226fa56dc46916252b4e1e680590b05140e2798502957f03fc41246cb84de1b2a558c7c316492ab613882b89537113c41341f383862cd40f94985930a276a54cc73714e21cca512ca2503252a5e1d58b729317262c4ee4a93838a1b243134a81924624844e78a73807e2752535c0bf0bb226ea17ac9d708e2016417a8b2e947b23644f683a0943b22fc5d343df87be2c2a4f0c9cf0e9e19da4e3c9dd1012262e26f8a8b13c1142e41889dc839f260428540838106073a4c4c9db107a26161448b2892eb35743f683d51022208428387b30d2a37ec6f48a9f15da25a63608d72928f1324263875e92632484487490997fe1c8458548fd97c227444e78bcd0e422ff2230caef080d117622e8461145d2196430886513d123964ed84db1531235604b801f00d123464ea89d715660c0431f48a793ae118c14582f2812f18041d685ed012e296a452c26d0d952286364882a913700ec08080d89133143c5ef423393b22754446898112662e445958232912f06bc0c9488f84a227d2173c27305cd221e1288adc90d32cc432c40939122024a41fc9d7166220761d6852f0512280a401c9d5089e006400d8b80900304f4128820c8f4702244fe40438e5a010a0a2c1310289088e443821b0446279a3a2c5d9017e271a392c7650ed6150a344c54316f9199611f860100d2049c2f6463192620c4214dc29b13b917264e8846900b21c922ccc2470e8e1d2458a89ce85eb28f417a459793aa24842cb43df8dae27445f18beb07bd165661189ef187e20722c5c6a5035627422bbc247038a1cd22b1c8a5160d157e15f82a7172e2752287cb390dae2fac5ff8c250c622dc4114450b93ba1ffc3aa44e78aae24cc33a44d187561bb2147c923121d09a6134828f1389133e34f850e892b30c450e4477813630ca20cc3a1058624221d9cb6313461a4a1c5c3ed18bd06d64ec8801113503a65fa8bf7036a273c39089d109ce03a2079c09d01e50cde36a875c866b071436487ee86330c945934313811a08fc58a4153969e2d8c4d181528623223c4c5422996721b5c5f58bff0a4a17241148c1b0d3e171c3d142ff8032006c00e855285ef2dac3da83a285df15544f840098576002214dc4db0ad50a064ee898110621d5213dc4fb0a4507fe07b81ff0a7909de18c898483ff07fc0c84257815a028c0ce424f80b2315407b421785ee07fe08482f283bb1d3c54b411f93ba1d543ad81c513e9015e6f988d111a9002600482b500ae27744c087f709be276c09e8251023e0fb41f283e311f219340ee83a0823f015c08f800883bb026c10041638b0e1d5208fc46913ba26043fb82b513b6047c128805901720f3456e8a8d01e6026c0ff83cd04a20164144828b075a058c0ee41ff897220ca0eeca270741062e11f838a823f27740e2864d0eae0a2c25c40f58b761f9206ac931114d02d60e2873481670ebc2a386ec80af002463587f3056a016423489db07c203d405a80f513b6002402c846900ae05b45048b6509f602ca05ac1c30abe094426d813d05de0a34144828b016a04240e18a070516180422c8576816b2de450384590742225c2c58a09013a180410b81dd033a04a4429884b0006))) (q (ReplayFast.packedGroup 6 0x73e0e789dc8d1f260462244b79466275224bc8bf188111fe4c6892e862b202418a40c1963a2772042c0c101090d6625b89dc826f06fc09b402581860092078c0f1169e316c59c86d708fa2d8c64889a31212324c23f84970d7a304c64e8359126e290c5e745618aaa1f4c3e880b087bf257c4e740f181e227741ef85d918d6275a1efcc5b0e9203c44ee8c9b19d20f7c5b180ed0dae11f423f86bd0e6911fe6498ca887bf1d245b180ed0dae0f7c5858c7d0e6a1cdc36386c50d1e1a4423f85d30bae21da23fcc6b13ad116e4e7874718050d665f189d116c6268c5d040f181e227441ac88cd11962f8c27486c918b6116c0d48b4f16c62ce44d183df1742329a1acc47f01e22f8c27489d10d921d1c62483df19262f5462d8c8d0e76125c5b18c131346328c5d086ff0dfa2d3c2b085d513ee276418c808d128e0d62624cb6301d92f560788be309d2324c64e852118b6304a23fc0f108b72f8c274847f1926316c24b8c1308b63272078cc9b19d2316c3648c490e8e2ce436b847d01e232b42dc8c490d9229442ea85d1195613ec5ea40f18e761d9c64a84971826328c4848c7d19221a445a780f1046932b63648c4916721b5c23e8c5b169e290c6488c95121232a2655cb3d13ad31265e78a1f08fa273c3648c5b16722c2c64984971826328c64e8be9169e312263dc7cf18f532a624b8ca31825329e64e8c931826125a63dcc7b092d329649487bf121d328e61489ee994330c42e387d4993f03b436b4c9d985230945c64c9b98b6163464d800b192632543e78c2718362d8c0768b0b168e0f7a64dc47d16721b5a64ccc310b8e30f264bc0ff0112038264acc310016171c3ea4c93801630a43e741f3898207ca648cb6313460aaa647c53d01c1245e2748c1b0016309c3e7469f960a245a0aec00902b9017602e83ac892b1a7c24a4c8d8e8e2efa042c327010919ce33989ce970f14145c380da88ef0f3423b4a5d854e312a3c0ca5d0f01308602a857c96e305b443d83af05620e5a548c08d098e29e60e38a588e0b257c4ea44958e0a1252253c39b094e0e5a23bc05908ed289615f8a9713ad0d664ec83bb13060d6413a8ab893ef27dc53c41af815e17b2026c9d1035e013247dc9d108e204f423d825100b22892026c9d104a20132369c9910da51c4613a87990c5d19ae020803f0cd51ac6552853d01122b9a0dccd3b0f6206e2023cdf11be623ec5488bf517ee2dc40238bdb139e1ac40d3c1a713a10c36482871080c7275c18682fc80bb0174031857c9763204c4ee44bd898e13ec1f084bc8f532ec467e87a896530ebc3764ae980122d1c4e84ac9984227624b1c96315d111ee4e8805908e211ea281c9db05162ca20c7c1a1031e066c5478ac8875302040c54241899a09041d485028ee70fc43b94c8b847e189a47fc9cf1266153c335434d857e21fc1cd432183a606cc0e8834d064217c447f4c8987c2243a643ccfd13ae1f743ef8bd11431321615f82a7126227520b5c16b02f1320e0938be498430eec6104b0396062752640c08d17e7040401c80e08b5327645c789810b512cf61d782a716e92cbe4eb83cd165d2b6e07f8b3c8b532fcc308410993ae2b6c15d83cd00b204242d44c7f93aa00fc22783af05621bea63ec9d117c21c8462e4c7b8b2a304a527c3b5073112de25b8a4f0ad531de422850880e70064010807291fb23f43ba4c7396ce22da24cc3ed09c6126449c4afb95f60daa432c8651ac511ae1f5846a8fbb1f7467e8d0898db25544d4452596721492634c32518a52f7e27884f713cd1ce62ec873888f7274409e847a94fb29f45ef4abd827a039a55ac7f31579061e0c38ab498bb2fac5ff4c59879a275a62ac3ed121e0f844ed42af8fee23e2135c2af04d524d604681f106f624d25c0c9d90b8a158c5c04c5392aa2a5a56ac9830936276a54ec4e31026127456a4205918a08124f9c08f1539080e12c876704051e7e12689f28f171e7c3c58806987b30f46294c4f8cae0a3a623c7bf12612e664908b9892b326044ac4b7d91d62df447740478d76011a378cc1b0b8e1bc230dc5a70c351d7e36a875e988b13245d283589887248c48a4c41924624525e1c921178530fe239846912292e665408457173227520fdc773024a07ea597c9d705162cba5ebcbd7139d30ce09481250cd52e665cc8c32987714d4574489d899201d20a5c14b13b904de09b889c84df09bc1424b07960e273a5cec63909cd10ae1f6842b173930de0f881f5099231ca61ac9d5024e310a171c30105c530ce22b8a8105b930864ec808d098e2ba260fcb6b1665307649d8919122929b64778a6d11d5305613989fe97972f2c4ee486590ca35920c2c09f03092f5e2ab866a954f153458144038f92100a456c3e117ad1ca64e78747115918664eb83ad04ee0a2430c46519a9e1c0c6ab8d711ada2bb456685b30a4d105e5538417083a28ba112cbf717ea311462382250e521942605c7bf172d300e31e866a88b72ce461042e384e60b8a0b2c9d102ca014c22d4b6996962da2564c767159120de41b89ce9803008401189d7055214bc144846314052ff628a89da8a5b0eac2964bf384ea18ba18ac7f7062a2762032c06513ad2f960e185ec828f1af40a340478d72011c0744bdd838a1b2428448778cae21da5e5c8bf17952f6639e800306d52f565ea89dc9737) (q (ReplayFast.packedGroup 6 0xca21cec9a3169e2d8c62d89cf0e422f340a984ed168e30c2168c2d101f90e6e4e787470c6d0e5e1da8396868b33cc371434393b61024526840c85c70b8c4ea4341815e1c9a190c89313b90bd64518b8e856727742bf898a84b7185c4ea870713ad031606289d683431234249839c83331b5c63e8bce8187096c4ea819905660e9c4ed86c90daa171c62d8c311836030c5b181a1179a03b46118c3906c2327c23e8c99182633a467888cd139e1f2c6508521119628342008d79017e07147018923051e1e1c4eb8cfd12e20afc1e687071a0a24bc625839b1482353c71782f513aa276c4c0833d055e20fc4e942f59a76350c29342b393b61b2436a85c718b630c460d80c316c606845e680ed184630e41b08c9f08fa3264609825b19d233c446689cf0f96328429088cb13aa1b7450a880f141a10040cc8d79017e07144ec8d390e0616ec491828f13021e443c389d719fa25c415f89a5055e1edc1e68d05125e350c41f885d0fce357417a8ac70762274430889730bdd06860cc825b0dba030c50a800116c628342008e030642276c4ea89d70e0e1b543648c1b193e11f464c87cb1942316c609852119d2232c67e8b6f14820f342af8d79017e171c61881c5010a0e9c6258d4f073638bc0d081b9184630e41b08cf112e2341449785271a8634ec4c08341068a0d0c15789ff066a2cc4159432199fa096c67486c90daa171c62d8c311836030c5b181c5017e066420086dd142a00044ea89db0642275c23b81a0864306e46118c3906c233c46828c9f08fa32646098b6f12e224bc4eb87070f96328429088cb1482276438187e713b235e469c89d513ae06e46118c3906c225c46a18d5d18d60bd67018e2f0ca10ace109852e8343275c1e682b3027a0bd40d088b084b71b7436f8b6b172d030e36f86dd01862dac5cb41b997c227da061c6d50d920664200872f017e1b7c36e81c5183619e423e8c990f96328462d8c130a4233a446589d51862275c67e8707054e2e145b78a410372115c4ea82a7079a2aec45f89db075e0f144918a81173226044e786fb01a223e41d480c311f506e64ea89d718d638bc15383cd15762e143838cfd117e37244d18b6319d22d3c6bc85c71836380c487891504420e8c2f182a30bce179427e825b037222fc1d7823f007e17fc0de8b7d0ae62764190883283732f3436b877518462dec61c8c2b06c225c44848d450b2237cc6088bdb07b60dbc4e9891d094606e442f833d11b61dfa2c8cddd12e90f164ec89bb1246273a129c93719fa3412038c25300e221ac1e28a008ae717fc0c589d9174a2d7c482854488031b7c36e840116d62e5a200c9d505fe276a1efc3cd1519066605f86df0dba2c142ef85d908f206641ef89d68333275c20089d10dba1b7c58285df08f2243c22b890d08e602fc4438921051e06644ea44018dba1b7c58285df08f2176405f89d707be10020ccc9db027a1b7c2ef84790dba2a3c2b98b05139e08fc01f8a6b10762764094812713021e440cc88e9075a23e4146842108110f7e546810106e626fc01d803907be2752200c9d70abe21d42ec86d50d921b7436f85df08f2276c582890f08ae24342398a8f000215cc39780bf038a16440408b17010a0dd44ec880513ae2344144840112be1e3450180d7139e0c3c45a48058c0220142008c36900b27541d4828f139d164623c89db160a243c22b890d08e6164460588d08b2311e44eb83cd160a243c48684730c02030c47c84c90bda164402a83a1024a0a3c4e7459185e60a3446e8806818718041e68b3114be0eb429e813b0132030c1d04401847e257c4e740fb93b220142c840c3818603ea1ffc7eb134e1b6a0d4c9cf12662f5a0d0c28908020ffc56b419b8336068436f81a88bff0eac2ff401593ae005c00a8955165d28ae12c87368e0b0afc153870492d3071412c87328ca7047432946d78dae2ffc5ca8a2b0a491fb615389d68a4f37246ad87ed07aa37746ab896912ea2bb46f88df312d6149c4d98acc94871af4521452d811a14b2032c3cd13ae2744569806496531e941b085c6959b2b345ec8d6c8e372ffc4d880ec8ce7222444241ab8e3626c43ba41a383460eb40d58672963b0f8c14589449617276c231821091e324cc47846af96c603b21fec85b07fa1aba22dc9cf1266116a525ca4b139d298e6098c8694c315144264a338f3a27ba329c55d02360c5a126c9d70e5a194c1d0421b849a086c04c82068373372469d825d17921f9c0dc83d51aba25a45668aed181912f626d81c30979153e292871a88b7153c22d47798f3222343bc4a258daa1cca50ccc310b8e30e428b40ed81da2ffc5ca8a2b058d27de64f8beb172a31f45e782c6928f251c4ec498d8a9e195a0d3c6db0fd62f3c39081a71799251e3cc899114c61c4a4a1c7cb18f50aae64f82aa926f34845d6492f9a422eba3f1cd210fc5242668f8bae8fbb29843ee48cd94c2342a465ca190fb91f4e50c8d0a89d313a461347d189d230a2005c4e9001511f623e8c268f3b11f4614478b88fa002a377c9370ddd1dd649b87748db724dc61246d796721b6a33ccb390dad03b607686da8c571e2c1d1450f8f3a275a0c4cc7713b9061e0c4818683b7143c0ed45af8f7e289214cc679068e0a6449f862b0b5e250a369c6d313b11dce15d8c848dff0a9c59446fd82be1dca039c01f00e5) (ReplayFast.packedGroup 6 0xa3a2f4c36506d2279a1efc0b907bd178e4d88c5c8b7f0bac28341d19aae07445f840af81da26c405745bd84b21cea1e8cd6d07a116463dc8df88a072a7c40c44d99aba35ca23fcd5b0fd111ee6ad8d7288ef1e2c3ea444d8f161f3a005c00b0f9d0ff63e587ce87d338bc41043cf9c5e16f21a8ce2f0f650d2e718882085eb38c42de42eb9c621eca173c2e713b10af600886b0827304e44ea41fb837e07ea155c85707f90a8e40289d8849f1b0c1e7406789ee019a120c59113b108de17a89d883f32c744ed41b182b21bba0d1c44d048105ce0e386fc82b71b644eb41598dae1b6a09cc929046d040e3a589250c8102be1558bfe80db319c5b94051915e19ca016c893005a275c026875913b61cac05c805080bb16ec3f3405187d6056a026c9db07d2140a017c351053500b602e89cf13b600b447c81590d8a1b1c35e8b05009900b64ed802d027a00bc45f806c805f224c017899113ae273c31e8c5f18d62752016c05d112600bc4c889d7139e248c52587470c7a247458c802d1582051c52181f70bee1da463589d50c0601444788c070bc60d2c49f85bf0bd101b61f6817280a326444e789230e8e18f448e8814805f275c4ed847100ba273c4918a4b1126276401684db027a00bc47c8159038a1b143638b05174e0fb446086e9130a2a3c0288a98805f276402e8893064a276c4e78b190e8e00bc05f87fd177e1b1c08181390cad00be4ec805d11260c944ed89d7139e248c5258b190c7a1d1c01786c90d8e040c09c8656805f276c09e8325075611c439d82590cfe11dc44383df00b211ec5b98651032600bc4ea89890345014612c806d140e02bc1d68051112d05663a3873514f6220c2ee8657174d04e60fc88d08207248c31e828f03f22d9c15186e111cd00b602e889305d613dc278832513b6275c4e7892314962c643a386bd0172051c5218ac104b207dc2fb83cd00b2093c0828103082e056427889db08e20adc15e870507da195c1eb83a10272064c38a81b10059056654b815910d50bae02e8893064a0eac4ed89d7139e136c0e184b10e0a1bb20c8c73d0d6a136202ec05d09f6224a0a2c75911e901761758251017211fc4eb8109079a01640c8846900ba2b4c0a2447f8576275a175c2eb139e00244eb42eb93b2224c19282eb13ad0b9e42e85a510161b4c3fd8a4e84570c0417341cd817e2b720acc74714f611fa088c05904a2276c088813d045504464c489db11ea04f426d847102b2073408848f9939e248c52586830cfe245454488c111861f246288c7291eb276c41e8503074123464ec8893139e2e9c0e183ed098e0a6a026c2511126136c09e8a8908e6273c3a38923174e292c1f688c1118601343748aaf151e2ee452d806d172521ae4e78747124618f448e8a4b14421af453d87350e7612842ee87690aca195c27f834712290e9e4ea83a71829061e2a588f482b7276c23883cd130a140c09e847711f6061c0ad894c8d7704a42d54219843214ba35cc6b90d7621aa45ac8c10be90a5e010801f003202e414b48b185c60eb20f0c023004203120e8c1b303a2096a0ecc1d903c2096a454c019003603121f3c9db13ba1d5c1f384e3155d224e4ee86c917951de63bc89d490d72cfc074447f8f7e1cd42ee86e28623225423f422d8e96247c1884227845a089c4f847878f0e30e2258c3ed117e12c240ac8ff0cae180e2d0880510b2180a402c5a10ff22712175c2bb09a104460368110853f273c491863d05d60a7a3d2c7a508611fae3d48d428fa7020c629471b97d61c6a3c6c6c913b9110661884408f0f1b6c4d887ea8eff05141d647758fd628620a5c9dd07c213ec0a546cb8d960e8207bc10701ed1cae395847707411c9e174892e8dd72364638406593ae0aec03246e39242195c4874651879a297226cc6510e790f3e4c188a880cf13641e78066868f0d1c49f46d98dce1792129ccf104a511063f584408d6f1fac3d246518d6e219231bc2bb0e09094e4668252878b228c1e24629981e277230dc60113e9185e54d89d48b3f18a42cf8847107106de26081b682bb27440ae847a8bff11cc231890c80c3275401f844f1722018416f43ff97c227440dc869307fd160e3fb8978830b049c0c2405d8b0601722f7cc310b8e30b22f3c9ef0b2a2d1c60d45e584ba26dc49b44d38b8e2ada168c7210fd61c8462d82d1168e30c4220cc390863171c1b042d198362ca2079c09905a100b626c84d313cd009e4ee85e508621cec016802b13ae0efc017802702c2273c0ee8735079a03cc404887b001a003c4ed846300220934146884b09c6096456e821707be0eb409a857d04aa17744188ba912ee27645d283ab0dd609142208417081d10c6007800d13ba00444ed83bf0b0e275c23188c70dba1b7c3e385ef13ba0efc2c389d7005e009c2f389d504ea1e444ec83a708620b722f7c807051a0f3412645e78022003c0068a3913b60a3423183cd04990bbe4e78933015625cc17783b68bcb05844e7802d004e0efc2f389dd0b0e20542f289d9048e231c4c0879112722e0442186d88bcf05844e7802d004e179c04683ab1769179e5d189d88bcb02341d58bb4852303fc1484591811a252a2bfc2590ece081a2b9c74704f9149e5cd89dc89fb141406f8b87008228c2206cb6b160501ae03d806a880333c43e943c58e92186a1d8c9dd17f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2322181c6ff13a9088e4ea82970aa5086e36488a114a2125c147868705963142090c6c91796273c4ea89d90db60eec120402f93ae276c4ec89d5155a0aa41dd894b13ba136c1f0894d09ea13bc01789d913ae252c4a6802d13a21d1c5a3863d043500be4e7803f089e295c30b8303060a020c1608043108a04841ac802f0c260d24111421b93ba13bc27a89db07c2136c4ea8aad055210b42218923006219ac4228827097e2a1c4e1821b0a5d25364ed89dd07c2136c224494b93b21b244ed84bd179525264788bd117e11b364ee8b3317961f0c3de86cc845f08bc34d493f811e22a248fc63d0ec5225e30688968dcb0d443728694918f231c4d644bf897e277229ac53509a123ce31d88f2922b091c5ac4867837a226c4ed8a870a5e0eb446482bf162a219a464c9db051217fc4878411022e2e6245bc4170ce5219e44d81bd0f2510164ed813514ca10140568178904b097448f47c18e4e241c3c389148ce7276c38a8b0b0af704d43e040dd8112209406e82470af517f6047860716b115fe0208af68ab723242ad40b18c7a2764499888d0f3223b4058453b9186310a19fc923132218f43398a8f0e8e1f245828b6702fe08e445b809d0a7615fa017c33f005d013e6188867086100ee080803b060e013a2a0c541154511ee600865883a334e4129896f1a7227644a0847b03a217f2485c9cf0aaa1a8448588ec923f241c5f884d9122923b647689ce8e7f273c22d8a4b0e8e2d9c33e873e833306645f089d10d26247a49bc13b074124be2ee85df08f124965b181b917c227441d9891f8c6a269c17048ed8aaa23b247cc88d0b4220e2185c30b062d219e0dc8be113a2273c5e68721058e0b8235cc70303bd1ac65e68a1f139e25043c38d631aca0dbc4b788670d721ac22c8c28b00850f3e47c881b079e164428346e59b92259a2c8c3510dca37242c841e9958607a41d1400b80161f462f187d08e371c6c3e846b78d6e10c23c3c94109b21c0c3c3491b95da194223bcc310b8e11da48cc94112290b364a482cc8ca316cc328491587aa2bb428144958e4e11fc17a83d51a762044381849491e30d143f546d98e0623c2281cb7f0a060fa447e86d88eeb275c22f830505f9089633c80af0f3a27bc618850d0c6a1dd411285168b3b206c34a859c85eb1c9c5f8890709b20bd23c3cd3b17e11a8e05787868b3b1674351850688eb273c4b98475076d242632b8646920f353c3f146479586191a17ac3d515da0bd247fcb7f11f91946617881b0696141c17586510d2912564a0834b15da125428345bf9836069a17acb7f0a060bd447e85be892b2dfc245c8fd05d5076e0ed849519e6122a15ec01f001e0af22f1c6790bc6066238dc1b9193e1c6a1e7cdfd079d1a566fe86948dcb37f437242f59bf60bd247ecdfb0d2923e66e98de4919b33cc466459d9c0616721a5ce0306950fa670183e88d47380c351447f948211fa3f1c7e308fd16ee2dd847e8fcb29043f248f58fc61f923f3ca410fcd23c63f187e682b305645c647a98f5224ba3f4c7a91a890ba61748d448f57091c39a474b8f56275a0d3c1a70e95180e27d87e8826704cc4e841398272273a273c74f09cd11be1f08602835706ac47e406788de019a0d3c0af034d234e4bd899312f122b645988ac91a3131c0e1829b097a180a454c9d913222cda33bc9cf0e9e19dc0558b888c8f191c1d14897939e27644918991093d1f2e543852e8ed327644e789e10e9e1f2c3b4486b93ba25ec4c9875a840b15fc102480f9232203a410c557129d203e49d869e8813102408e835680f7026407e807b041515464ee880f118e24e224fc9d90b4e127c2a8853689ab33f40ad43ff87fe1352384c2710e1102be0578198903b277445f87f70641146e27d851a90331d944f44815917e311a323c6470ab1174600a84188b3f277445187f713021e6416287130ba2167a389c9dd0e261d72402c28d14051fee4ee88bf0eb910364e786330ad1055e20689d4826304c40ab47e993ba260c3648977178e2d4a3eac9d90fee26043b4473993a2094404285c903ad1c4e54587568e130c8c15c444193b2260438441d984ba094c0f081d917da110231ac15918710e4e1c9802910261c4a26acc3914f912fe25f84d506b117563b387388a3722d449087490a36175455887c315121a3439b451b8e922d9c5dd873b0a36174446186350d0e30123e7c7c3121d1b063d88b788beb24c45f485f5182d136636084d882af049c0ab47b393b221743d944e78d3a18e427347cb8d3a2e723e2c9d51146230446183a316d62a9a3dccb5d03d91ece2d1865e8f4b0aec4d5458b8dba1cd2099c1330b151e4e40e89d68363306c5e681b106c2171a2c5c58b032517960e285ce846309742f281e1115208c41b0454f97c2153c4e845b5923624ec46941e983d216d22a7c9cf179a1c842a7478b917e1c123b4c5450f251bbe6fd86ee8e9710c43d289a703611c16491891482eb25cc0ba41998cf2066237ec7d113dd1bbe28189b4851f22fc14746e996c6268c0d846e192522dac48746db84ea18f44c187628db30d4428341ad97ea2fdc56280e9035a17a2369c9d7002a1caa361c9bf15a2291a1fac90707e9178e2f186d68d2b380c34a46b5843e0862358cc5d156d19fe46f8bf08ce723043e246519b92259a320c9cf15722634510460387da) (q (ReplayFast.packedGroup 6 0x1fcc058417f8b5a276a07bc02f0bb22eec2eb854d00b603dc1e2412199fa056a083c7e5136e23d2078c17f108223e2048c9db13ae0f8426d802d13a21dac3b28259005e0aec27d83cd01720f7c4d480f913b219cc44687f30622249c3cc899116962d843448859055624ac4798a6d09020fd2017c02f0122277440980c0812300b44e889d5005e29244eb8b3d01720c944ec8333054e0ebc4ed84db01221d242ec889105da233c2d38a99156a070c12c87650ed622bc4c88add133a2e2c42d80f1178a27fc21587ca81e3273c489849e8123077c4ea802f0666353c19289d91a721c0c52489d7167a04844d1802d17c227445b18b4f0d2606ec01f89db05fe02e41d78ddd1b9203c435e8a45031e318c4a98a3710ea024445440f193aa00fc4d1802d17c2274401789d716c62d3c3498d4f064a34e44ec870301e21c1c67e87df01ea06e41d78ce918b630c437e8925182629f45b781d912de25045f881070a3e2dfc40d834b0a0e122c60880ff1459077e0178d4f064a276469c870313aa29244eb8b3d0242268c0168be116c62d3c34981bb13b6136c25584af0d92275401f80b9075e276c4eb824f117e2a1c43382250c42220c46441bb93aa03c44eb870719fa1f7c07a802d17c227445b1871b037237746748c5b139e086c1ce85e705a20d1461587eb1826094c3d887af0d721aa41e88650824327540178a4913ae0c9419783310666276c45681bb005e27544eb802d13a229244ed832f066222b44e78b471802048426d80b9079a0a9c0e18b5501e621a40f287f4824327540178a4913b60cbc19889d7115a2cf4192812113b1073612385bc837700b44e88b19139e1d1c44b41078e1a353c6ab402f93aa00bc1d789d7054e2dca044c0f51231013e178857c805f275c4ea82a713aa00b44e8802f039a276c08389dd09b606ec01f89d70fe60224124804f038a1af436286c714e22c141d786ff09e213dc21582df0df60c0c00f81350d6a296a027c24907da275401689d1005e07344ed810713ba136c0dd803f13ae08b44ea89d70e0e022469c81cd005a274467e8ce918b6268c5b18aa9169e2f8438d804f179e05646098b6f04ba03c43ef802f0e061f9c6e481071bba006c00f8b65182222644b78bf103be147c408834b0a0e0bac47e8b7f0e1a353c6ab422d845a007401083010f2622ac1d782de849300b44e8802f039a276c08389dd09b606ec4ea89d70fe6022412481c50d7a1b143638a71150e2c14544847307be0c0c0108792849300b44e8802f039a276c08389dd09b606ec4ea89d713221fcc044804f0492115c22a830913aa275c0e689db020e277426d81350e2a0ebc37f80b909ee105c32287350bba177c4418ad8861308b400e80210f2611cc45580371512230c46082750f920e8c2d088730c21092601689d1039a013c4ea802f13b6041c4ee84db037600fc4eb830913aa00fc4ed89dd09b604d438a80a9083a02b40bc8249047a0ebc37f84f713910c2611683af0df50c0e29e83af0172154c56e8a2b043221d449f8a8e845b2754112c53d075e02e42a98c5704b22b720ddc9cf009e071436286c7067e06ea083c02f011234e44eb81cd13b600b44e887030fe6086c5f085b9169e1b243a0898716c6268c4ea87071bba03c46748c5b1b92013c5e5822d117e0b4c1278cfd179e30744698997186208943ef8b6f0af2150c2a4819904ba1f9c1f987890efa29f42d2896f0d562fc427681df1856147c3d8870d16fe041c6a787ae820f0f444b3859d1bee37c46f984210dfe13dc083421b805a274410d89ce839b27544eb81cd043e27720e6c6c913aa275c10f8bca8243273c450825914a207343f9812115f2261c364849b15d2118c4ea82a9123e09d40e1883f075e278a10fc4fb0dfd041e05c8df11be6108c29e8a83049208f44fc40f383862cc2044c02d13a2087c4ea81070d8e1b145828089038a06ec01f86bd13ae27740798a6b13a903ce54c825901e61bfa0ddca89139e248c6278a4b0bbe19f454c410793aa2aa4083802d13a2087c02741078626273a044c02f0ffe0304364821f005e261c4ed849b13ae00b44e887410ffe16e44ea83bb06560c0c4e7803f117e08b41698501183a234c4cb85790a8615242a58359048e166404483551732243c15f81c313fe0c24297877b150e041c1f581ba86b3087c4eb8303139e275445f802f0a021b2401f873b16a2220c12c89d50dfe12a40794303805a086c4e8421f93b6087c25e89dc84472a1c1d6421f8d92276c01784bd1039086605f85d913f904864978a50805f275401789d7054e2e12017c9d513ae00b44e889d9005e00fc09089dd0432088c3a485d90baa070c1768737145603ca10cc9d70dfe2752079c9db09b600b44e889d507760a9c27b80b907be13c417180f3075a04d4543899b0856087c10c88268447275418989d8809f1d1c4158a7b0e6a1774627865718a21c143438558805f04844ea89d7005a27440178ddd19d203c462d8b6303722f8438d89cf0bce304c4658b47009e100469d82530e8e248c31e8cfd149624744b786a5120e00ec5ed8dc91a7627543838bf109b2273c3a38bbd0c7a248c48e873d0a3e20441a5850705d623f45bf870d1a9e355a090c02f13ae276409085b913aa1b2456a88bf130600fc1dd89db0f362f2c18184a9094a2a1c11182e3057e) (ReplayFast.packedGroup 6 0x44c3478b1f04ea049c1d687a304561c3c305860f0b2d03ee06888bf0ea903663648983050e275a068c809017220341fc89dd09f61fcc4ec8c59134100e60e286d5166100ce25589dd101203ec10c897713b60a9401c803313f603644ea80d109e60e0c1c384f906fa02e41fc8b170c860e841d488090bb21a9c3a688a700b6175c41843a983be27cc4fe828713ad08661528039006627ec06c89d501a20e0c1c3837d095602e426482191306277210ccb170752007c01080ff010e01a410c896901f10ea626484ab13ba276c57e8a7513e6044c4ec83ad024e2c7a152c0fb01b2275406884f3070e13e41be84ab13ba02e44f9823f15b627744048bf301ae1d140708b530e1e275c14384c904fa049c08983ac850f25dc3ab89db07da138c45b40fb81b2275406884f307060e1c27c837d0956277405c83f9038a1b2436e86df047e2c5c135820f01f612ac06c89d513ba27ca07dcbf301ae2a4c1d689d70582276c3218afd0d9603ea107c9dd13e60fe44ee86c9162e02e40e286dd0dbe09ac10780330082277436e86df0ba604941d08001151e22e402d88a713b5083e01c8033047e2a4c0fa83ad041e276c3218afd0ca60e841438b0b13ad09ae11f85d301fe2ddc0438adb024a086402080330742000447b88b881b303441be84ab13ba02e401f80d9045607143648b7714362b6a115c0b9007e08ac07f870f137d08ae1238ada81b303441c3837d017212ac1fc80d91376180c4eb823f011a2fcc01f844f13ba2024160822b0c4618040938605152607ac32686bf054a276a06cc0d1070e2c5c11f803f09e613e41be84ab13ba202405c89d91302276c32189d7058216440218afd04d62c2c20b80d90127024c07040d18956275c4ed818513b208fc05c89dd13022024388829110ba276c32180fb09621bfc1d4818b008627cc068862e8963275444684b113b903ee23189d9047e02e44c088090e220a4442f89d307f2224407d85a913821a9c30386dd152612fc2e983df0c321e4c3bb44bf93aa31fc2a941858c860fe44eb82c10a6905ce0c28172897b202436a827713a21d9c4ea83af007e22fc5378ba50e8a1cca255c9d709560cc419780430c86276a255c09109f60fe423484ab09721bb44eb44b9875e27541d5882f0fe62cac4c0870b096327543df8959147d12ae0e184fb08ce276a234c0b9047e276417b83ab19010fe615d89d685ef27641d58a22859f07e4326429192fe29cc5c0407d93b201f442f870b07f109de4eb846907be02e4084805904a2221c3bf41f78032007c010806880df220c43a8b0303ee010403785dd0cae1f5c4cc84e309f6275449089d715de0f344ed83e10bfe112424f832f0662071c2e88043049a27444e7828d0f1e2422037c88310ea2c0c0fb87d70bba195c4ea89210ef217dc0208799120221ec05f89d705762bbc16789db0bfe12ac037827705ee0a441468247047e2c4c5de89d084ef275c1ee806f04ee201417b44ab8a8a1e041db44a993b60f8427d84a50892136a252c5d90bba220c43a80bf13b612f425289cf0466087c4eb44a5930216a4388808f12ba17140c58a3f12b2275224fc4b50992195c14e448b87da3222189c9dd117e0c4a169c98113320b4a057cb63134602ba154c9d50552278a122c923048911e66ee82aa888327642988ac882272c8c089868e829b276426581f1029a0d72120c113048110b64ee875b09720a244ed44219012277220ec2170a790fe63db80da85a71b54169416b88ae05aa1fac2bf054e227a1e3c7f708810f162a2804117050e765af84c9174a1e121c6c9d90e9e18e434e8b070cea1c4430686070c210d664518b8686ab1d0c177429d93aa1efc14e434589b62cc217fc49705fe11cc3c9433f8aba0f1c329432b8082181c148431393ba266419b430d861a2772188c9dd102e1b7c3ae430d93321d7a184c9dd0daa26643ff87128607115c50e8a811756273a147c5dd0bbe11e44cc833710fa0a3a178c457124205ae4918a8102d50bb64ea8ce90e0e326c3ef42e195da355c2d98acf05550b46123873a855730bc40d83e90dca141a124c3b5075609244ec429d93b22234124424f91222702124c9d50f320c32122c9cf047e115c540883a847b0eec08085e10ea61cd20d7c6d70ec20b8460d81af0a4908b654181bd0e3d089605c8ada843700245f041e5820200e411f8a13137e0ed44e041df810e03fc06d417d939e08fc4ea803f089e20dc325854102f906ee05c83ab01b506d64d1884f16c616fc44c81af805a2f820b5c9d5139e0b7c29781270c9605ac0fa412b815206ba07bc799165617c447740f1811a091426681f0816317341ab409181621fcc0178091111a040c01689d10f7e16d449880e3151224843cc8991116a230c4ed89d708e624f454784db079a1eb46318a990e7e02e445780f104b21d94392868d01ee27a445c812b15e61c2c1fc808f0bfa27f411e8577020a12c4543838d17be14f41448062816302c44ec8091005e1efc07181c913b502c60178815012306ec4ec802f005a274404880b1036a1fcc40587990256275c4ed846307c226443cc8311111a13ec15d87bf1532177c32b8bc3053a2aac222874116ae2f72078ca850f32264407841bb95de275a058c091016105fe494890a816300bc01689d1139e0e6c05889cf0e8e05fc39d40b193b2))) (q (ReplayFast.packedGroup 6 0x1774050813f13aa177c499888107c2127a013c02707be275a013c07719ce00cc5e68a1f0bb22d3c36b879d089a024c4ee899914661f6c6ee89db139e22042ee888304660eac61889d513e6265c4c989330b8e353c271887510f602fc5b18a7f1346021431a85df0a4e145c4188ba91836232c44587551a7606ac62682530b76032c2328251027a080404e809901622bf41f183e5004e05940298419033a0104352876d11c619ba058c831139e2754499834f152a0a3408787f10746214c5a583ad0c660f741a088eb048e09d448180b0819734ec60d89a30756273c4ea89331b922d3c6a78ce7179a27445f087210de223c46ab84d90a3e02546f98c1111b603fc06e40a19102220c01989cf17fa08ca04ac9cf0e4234ec4ee88311346171c6738bcd012a316c28c4095939e27544998dc91a9e1ebc2958b7f0dde259c1e88d631aca2bec3678861168a240a03bc9db012602544ee8999075e0ac42718881017e17742ef85d90166034406c89d9010a01dc13882730c0220c4190888b01ca0af4326810080ef03644ec80d1017e0ebc049809513ba26642ec85df0bba095406582b109c62204075809513ba03644ec85d90bbe17741d78881017e0284418837f111601da075c83106421d54445868f06ae0e1c191812f088e112c072836901d617a2097c0bf075e176405985df0bba0ac44418033139e21dc2398445004e193441f4101843a0e82075ca2f04761412072c0b3075a025c09a864d004e2f4c57380eb01ca080206cc0950bbe1774440828081a302542ef85dd1102023414089d8819702544ee888107da1d544c089db13b2021457e80270062275a04ac5df0bba195c44185dd0066273c2ef887708e6248c27d809301a2036406585d909c6220443a80bf09520dfc1978331012a276c1d783d90c66098c2a38661028200d4557840f137e108c29e4095951e1e443c1828d10861e841268a550b8a025460c40d987c2276a068c9d915de275a065c4e3103d02ce0808a6881432afc0e680f8812717742ef8657025e275c44085dd0bbe024c57789d901a2032c44180a101a213244ed8b54814304e400089d715de27641e684fb0122220444188750066273c14682a10b8a276c42f83e108c6280c1798b2500aa2fec05985470142048c06c41398f221e0a097c9d7110217742ef809315de27642548033139e275c44085dd0bbe024c57789d900122744547862d07b20f3406585d9110621ec05f83750a8e015409789d5132a1b3c239893d13b60bcc42a885b10ae15145a28138825f275c02a8031006a191c21d89bf0a66276c10b80ff038621a2091cc01061e0b2206cc3ad13a502864ed846307c22cec09180a1090a17b2068c8810bba177c04980cb01a20c9451489d881a313ec44084a513b213444eb40cb8576275a059c8810fc212a44ec409395ca2772037c23f024e2a4c4458b1e80c7180411f8c8300d100ce03189dd0166018c03784c9012600cc4ee8091047e070c06582c113ad032e2a38bb303f612d2059c9d915de275a019c06313ba02e4019809d00f202cc1f783f10086275a059c06313ba01bc26484fb0975024e03784c900c6277427d80b9006602740b08b5700f2187425d406f80c6277411f84fb01720344049871100c62774048823f01720344019888d142203644eb8aef052209a441687bf108208e406584a3110a062c2d8806f09ca12b2049c9d518fe113c1d7803f012614f44eb82c1043e02cc5ab817281f700fc1d7887513821d1206cc9db00c627740e284fb08ce190c19783310086275a065c5d90c121cd2031c0d10066018c07d89810e22032c01786c9160204bc2ad8a8f108e212447c82d8819703ec03183090e22260406c80b901a200cc04e827713a208fc4ed8255031a06141be838309e6032c093853d012628445f980e113fa18040c1820f1052167a065c18d047e018c3888981017203441be80cb17e6093c0f240cb89e60e0c07d8063061226044ed825501b22c5c11f871101720344019809d04ee2744300818302fa10d421e88b30002068c0e281f513e627044ea862f11222a0c06584170421068e0e788290add05f6300823f0e222604068803307f2068c1be871113020344019827713a2021c4f989c116be0eb40be887310ea211c1ee87330e6e15442a282610dba19a42c385671171068e0f581f5038a1c4c0e78829108e20c4148823906a62d0441c418580c603ec4c089db047e1c4405c80d10066061414888471395024e4ea862f007e024c541418d93b6190c06c8b1707f2275c231804315660ae20c1c25901f2082c1d681c5026a126c101414d831a060c3cf40d9870e03ec03180b901a200cc11f89810e2203641488847139503ee07d849d092612bc1ba8091047e018c05c814d092612bc1928091047e00cc4c087110c2a27cc490823903da29645ae8547077e20c20a6c9d518fe00fc56d84bd012e200c4eb40fb89f6018c1fc84b90dda275a031c9d900c62bbc4eb406393b2018c1c380d9830a276a031c063079a275a031c0b9047e27641d5808d17e6068c06883f9134213e403185b903be036406d406393b20fe405c89a109f208fc1d5808d17e6068c58b803301f6071413086dd152605344ed8063192e09ac5394063875a31fc1af820f01c228bc22e806281f708fc4ec808d01720eac5f980fb0992) (q (ReplayFast.packedGroup 6 0x2e5a03ac04900ea1efc5cb407580c60a540248129117e1b7c5828075048a243a03ac9d70092018c14a86df160a0ebc4e7803f012208fc0948073117e243c544845702f6235c4708b9913b611cc0bc84db00ea0a34077828b100e09e41df827f0506109c0b4816702760fac2078149015a10940aa8171030207ca03ac04900c60a5436f8b05117e243c22b89d7075e07143f689db09b6273c01f8091047e018c0948179137a0b7c551807509221012031c07313b2018c3fb82d280c703dc024807313b222fc4c08c5f13aa1fdc0e1809f00e6276445f898118be27543f68062813f273c4918763143a231c13a89d7057e1f245788b1113c6161c27181dd13b603cc05c8b2d107d018e04f845700e6276445f80f71302317c473827513fe275404889d700c6124c24686ec813f02e44eb807313b2260402488bf18be275401f80f705ba09d447488e70ec60b7c37d8091047e070c3fb830700c618042438493091a131426080c713b226043e487c70b0e027c44885d90c22182439a409f860e00fc11f81bd01ae14bc5a589c103ce04c4438817913a21ccc04f899a818f03ec1cf83cb02da270c55a89bf045a031c181410193b62d2c38a857b082103de03989d9117e260462f89d5075d03ae4cc8a170b0501fe6a7870317cd01ce45f807f130201cc07b89cf0122012404684c7025218cc50e87c90f8e314413e85870e6901ce62f8a53009203dc4e7892300fe260404884c7117e317c3b188c713aa09d450e89d7057e1f2457881c313c6161c0ee89db01e603ac039879281ef024403f88bf130231e40948c5f13aa0eec0e1823f098e01cc075808d01ee01a44eb810104ea2d74153816a820327541dd82a713c503de048807f117e260463c812918be27540e1823f098e01cc13989d713aa0eec1538c3481d7024404684c7014e070a03fc04901ee0244263808d00fe29e411f83250756032c4b1803f14d603ac07240f793aa1efc5cb406f811a01ba03fc0910092131c192808d0756032c1ae89cf143a1efc3e487c7038627542c3823d03ba03cc053807e81e701244e78a1d0f921f1c2c387bf092e248c45f82470f560b4454783670ab218cc3438581123a19c4250834709fe1592075c0910092023426381c31916029c4e782470f5628742ed8c6481cb2a9464740dd875e1b0a06cc79301a3006400e8658819709041ae40498092276a031c1c3060e0c0403140b186622c5a050c9d301fe084c19c842f01b902664e885c904a2075a04ac6d50ece1cca024c1c309b60f8427d80a10092025404c89ce8143207c4ec409993ae13ec45f8523167a0b045ab89d50a8e248435d8574812b275c27d82bb0fee01245ba859b10be274c02489d709f62cf44ea87f7057626a45ba83b513020f7c1f0892309b619cc45f80f68093275c15d846309b60f8427d80330002273c28a89d90fee00244e88095013202e41e686ed162e01242cd81350276217c04989d300aa0eb433983a1022e0a1204cc9d707bd02561bf8033139e275c28a89d90012274415d800109b60f841ef8049026a04ec63a89d706fe0e2415d84630125012623180490c020a24209811b05f9024e20e857c8093266c5128a5a804f071401381c313ba20240e289db045204f44e382510402026423281c1037e275c39680590e6a07e4049845907422a94021819d00920ad43b889cf0d4a275402089f312660f34337812903fe15cc12b86bf0ce5024e4ed81f903ad019627184db106500060138265038a220444180bf0066273c2ef85d90e5e00044eb8aef07be276400489d100ca1b5436e896d0466276c1a2862b075e300405040658066273c4eb800115de276400489d107be13ec013872f0e6217640e28881110621d405f8065034a1e444ed83e11246119c53a80ab099e0dd402985c512ba30042a289730142089c1a286f30d35019600089d715de276401380330bb2273c00489d1079a0f7c15d84fb0e5e177c13281c5110221d405f83a315860f644ed83e109b6118c23380f3029629d41ba805500a6085c050405393b2216433d40018002009c2ef89dd0b0e0714065809300a615445f080b1111e042430040539346009c0298c1b0b8e00cc4e7872118b62f344ee86d518622d8c2ec8b4f03b637246a788830dba177c13288310c56220443581b1143e03b43ce8159182629fc0d58b7b119a161c22685210fba1cbc43a80bf13b234ec1d581210fc602c4049855109c6265c4ed8ddd00720dac4a0851f014200840f08c1117e2355c6008094800302c4000810913a100064e88251004e177c4ee85870002071405f861b0aa226044ec808508b20192065c883004e277436e85df04ca20c431585870e5e17644408875017e00cc4e789810f22154440389db13ae138c14688430b1200e415d83df0b36280c09180a1939e0eb429e83db0afe26fa049c9d90162023404984c9004e014c0428033139e02341d588830dba177c13288310c561cbc2ec81c5017e18040f7842f01420eb429e83db02ea26fa058c3df13ad0286013895b099209942ef85870dba1cbc440888310f600cc1ee819501420a8446e891d059902862b688310002201c14685890499024e26489d90756044c1c2837f0126043408c858905f9024e1ab8589156501de2c389dc80a702443c64027804e276c01989cf00ee070c27d809309c6) (ReplayFast.packedGroup 6 0x2bd418083a713b100f606380210046007400b89db13ae062c4918637194a1f243e3887f15e227540b183af0a1e0dfc0894027802e091c3d5823f032a035c4e78b050315005e01989cf004e27444eb89db0012276400b89d50e121ce2013c0c713ae276c01989cf002e275404a8027040600f40468709084221ac0428c0100a21cdc39a819504b21d943b581c501ae14fc4078241015a27a201ec033139e248c063802713b203445d1806301ae1a7c407893d10d600f2028c0b9075e091c3a78625147a187c29e403d968a18c440c8736804f031c1c0837907e60ddc1c8801713aa00cc4e7820313ae276c15d89c7004e27640468421115e02644e3802713b20234210838106f20ddc1c8801713aa276c271803d00c6035c0288186807b275c01989cf138e009c10189d9011a108400b89d513b61c243d5823d07be021460088d5037e00f204cc75d13960c440e280630992061c18f885507be01441e682551802135c3ba860101e21382028c1c5075e275c23182bb07be02e401c8c01107e14f406d8aca807b179451e402787020de41bb836d072203445d1806301ae00f200bc033139e005c4e880c7178624f43df86cf125210844358051168a009c44a80ad07f5009e4f487650e6d005e4ed80270022005c36940278066273c07b8033139e009c4eb800913b2026405d809b0d0102664ed809913ad03de063842110d62f0c3df86cf0d2224f434587330e6e2d1407b80d70e861d44444818682ef01045da416f817601e20a6c17702de0532140c6cd005d07960088017088106760f2819d07d109fe446839681b7091c30780da80771f0401d849484f3209401d82f4825711841a18489025509261d7824884ef00bc1c989dc84d70b9c01741e9951e07a2134c641005d09962b0802e84c7163c0174113827e044c4ee42618f162772083c10713ad095e28d802e849f02fc5b8424589b60abc4ee424189b62baa11ec4c71636277211cc02f0f76277211bc90b005d06663518198846b0a8c017423383c20d32116c1bd066d08ae394802e845322844ee4227901600ba10fc32d0076218a10ec94913ad08664a3802e841f0e6c017420b88b600ba101cc8d13b908062ca894314c507fe59e89d483f7199c0e7c81104ba06744a0850715da23fc0e741f993aa0dc443641f39bba276c69c89d91b922dfc40d819d0a0e073c47e86951be237cc4b58967084619fc03f41ef97c2274434985be83db20440ce88fd03cb073c28341e186662ec20eecbe313a200b448b41d797c627440168c1b09d1073e1a8803b05d501be03789dc807300e44ee41cd8b9627720e4c28f13b9025604a89dc837b26644ee41b7972e27720d2c55b13b9068e01d891a834300ec468419d80760d2a0cdc81513b9065e3ea89dc832b162c4ee418d8fee27720c5ca1d13b9052e01d814a831300ec1d84185807618a20c1c23713b9030e06189dc8303066c4ee417d807606220bdc49913b905d654e89dc82e7302c4ee4171983e27720b5c49713b905a601d82da82cf0c544ee4165969227720aaca9313b9052619a89dc828b00ec14d414380760ca20a0c03b039104fe5d289dc82732d344ee413780762d52098c03b097504be16589dc8247065c4ee41198f2a2772087c59b13b9042601d8508820700ec2244101807612d207bc5c113b903ce2c289dc81df264c4ee40eb932e277206bc6df13b903463ff89dc818f22fc4ee40ad92fa277204fc98313b9025e01d84b280eb00ec2b540638dba2772025c03b08cd01260168c1a807b15240c3403b8076012405c89d7079a0f7c03a81c3007a275445f8921009600f44ea8921117e00ec05c89d7079a0f7c03a81c3047e027c4ec87f713021e645ae87730342129c38b81ec8097273c31b8af10342129c1d589d913022bfc03180970076012405c83cd117e273c31b84a7075600f44ea83c113b21fdc595804b078e08d442c83551555025e4e8888700b2085c04b409f847e00f44ea832518f2273417b4075809200f44ea802d13a201d41e083ab13b2040c4c387f70d921d0445f871d15561c2a03ac03b13ae02e41e6855f094d01ce09b814480c7266436a8582807b00ec63589d68077012445f807313b21fdc4c08063007a00ec3198075047e2874079819b160901d60318049117e01cc4ec87f7130200f401d86330252024403a82bf01d62c140e189bd0dbe17743998aff04b2276c32d82fe80eb012445f807313b21fdc4c0803d143a00ea01ec9d512420a7201dc049117e00ec239890d057e22fc0318129139e024411f803b08e6275c03989d90fee00dc13a898100ea25e404f8999038626f401f8a0b02f2050c4ed846d068a2a8c2b183b907860e5201dc07313b21fdc4c088bf00ea25e404f8091139e018c4cc84e3015a0afc063827513b6275c11f8129038626f441f834501a2278c01e803b07a60f241e18453036e2d0a063c0ad139e08fc03989d90fee260445f807512f2275c063890511de21cc04880630252070c4de84e300e627644c087f712ba27042e281ed063a12441db80030201031e056807313b21fdc4c0809f0122273c11f80630252070c4de89d7057e0ebc43989c102d502b603989d90fee01244c088bf00ea25e404f8091139e08fc03181291332070c4de84e3007e243c22b817913ae276c1d782a70e3220fa04fc0490f7e)))) (q (q (ReplayFast.packedGroup 6 0xc944e789db034100de4ec89db0282020c4eb83eb18d100ae05c802b009e024401b89d9064a0eac1cc89d6809f00dc01589d9064a131c027802b13b2072c548803718da275a027c16913b500de02d80b9005602444ec80371242276c26d89d709ee13c4192805f07da16bc1e68a970fa62444472813b08e6105c027840680bf00ac4ec8037064a16bc498405b805627641928468808b2c340f6402b93b200dc01585af036d00ae015803700c6035c5b581b68057276401b80451762275c0cd80c1018e248402d806f11161dcc5788b1f079a049437c802b0125016e06080c711161dcc58f83cd133e049437c4045976200dc4ec8921018e1f3c19180bd11b219340b281630f7a243a01bc9d713b2275401f823f006e02344ea83bb054e02e41718c8e806f00dc017823f13b2023409380c7163e05542648976806f00bc4ec84c7047e02340e180a7005e276411f8a9113aa079404683bb007e039401ac9d9011a131c19283ab0195004e4eb83cd002500ce4ed84db08e22af2009c0170026136c4ed401380661efc4ea80130042008c03389d7006a28ec4ed403588e600d44eb80330f7e27541808013008a005c17d8a0513a200dc034809d141e026c02d876713aa0ebc02a81c313b611b441e818500be13141fb84eb067d016e4eb87bf13aa0c0417d8a0500b627444ec87f30f8e197434b86a10a8a21e42f5800510a2214c38084dd0f4e193c29d84c280d3275c01987bf13aa0c040098a05008a00d417d803708e6276400b89db08be11b44ed89d100b61efc4ea87c70f9200140e18923188614ec60383ed07ae01a41e183b9166a27ac102869703d225ca034c9d10f7e275418081c300be047418b8c090a3a0402033c50f13b5017e4ed805513aa022c1d0832f114900de23989d90f7e1fcc4ea83010f92005c4e7803f006e09b408b805500be1efc1d789d480bf0b7c22b8c07011624b2025cc5b06c100d64eb803508c6276a01ac021004600cc3df89d713aa004c1e6850f13b500ce00989d7002e070c01a804b006a004c02289d90fe6275c00b81c30f5a00cc0b689cf1252315402f846313b5017e10b805500bd012e4ea830109f6276c144846300960dfc17e405f93b601a40a54035806a11cc5444035808a276400987f313ae005c0e180350512276a01ac05f00ce05b41b983d70f5a27541bf8383060201d431f86fb04da045c01a808b0741019e4eb81c300be05b41b987ad13aa0dfc1c1830105f2016c03a82e5022e275403386fb008200fc2018c4f139d01d6215810913b5017e4eb821705fa046c058805513b620f410840138026275c15d82bf08e62a22009c01713ae01d4009805e80eb01d44ed883d00d2017a03ac00f00bf0e141c78955013601e2022c9d7008a017c4ea8301054e280c00b83ab098e0234139810d064a0d8a034c9db09b604ec55740678856276c144821080bf275c00b8aef0f7e005c263805f07da0c940e1814513b5017e490890e808b005c4eb83ab098e070c239804500ce005c4eb83ab0122023426382bf0f7e0b8c25b89d505ae04b445583ed00d20c941b14045808a0c9400b404580be01142198437012d017e239805f151101a604684c703860d941b4833d012e01d40a8814f09c1019e00b83ab011a131c19280ca80bf10a421c84b6808b2484488403d93b6009e4eb80b9002e024430083cd00be0f3400b8091017202c426d8601038600f4238813d04a2221c02c880100ce08244cd83ad0afa02744ab818f04861ccc1ee837b0da21bdc4ec87f3004e0a3442587b5109a16dc43783a3147e0efc153818514120c1418d403d802e024430081c300d209646308737048e0dec022834512ae063c37a86f30da21bdc00b80910386180439b824706f627643f983dd004e0a3401e4069802e024405c84db0c02070c56e83ad07ba0d1409a89570ece063c121820d0e660dec04e86f30da21bdc4ec87f3007a0a34013405f93a211c409e8251110e016403383ad0afa064c39180a506362f92022c9d90fe6091c05c83ad00d214f404389d30992217c4bf870b0c4a275201ec7b514c20e8c2b3822f1171009e09a84db0386009c1f683e101c600f40e1846f091e19944e7403d8bfe275409586fe804f251423084731511005e01e8017018e05cc4ea802f075e009c02f80bb0842275c01e801702e600bc01389d5007e0ebc15380c713b60234037809901ee278c587830704e2115c2298455121e1f243e3816300ee13240688b1f024a23640708045022a0f2c2b840f793ae005c01e817313aa0a9c1d7802f004e0264063842100de023430083ad01a2052407b8b990692274a07bc06301ae2c1448740bb802e05cc4ea803f075e275c15380c713b22e8c03180d7160a02ec18382df08ae243a05dc9c7002e05cc4ec8ba300c6035c58289d7018e276c2ff81c5084220cc271802713aa00fc1d782a701722b6c41f405f939e062c49180b915c61f1c43f816300ee132457a813f017604e40f885cf00bd02ee4ec81bf0bca27b405d40d1811a00fc1d7888b03d61fbc09280bb0022039205dcc3b0c99026601780c717462bd40e2806301ae2c1404c866506a62e644874099805e023400c89e305e209d41a987b8807b005c0b989d7018e00f44e78099002e275415383af007e1bec22b890e8133031c15f87c90f8e1efc43f816313aa) (q (ReplayFast.packedGroup 6 0x92c038403d818e25da00cc9db00b62f3450f8b6301da1e7407f803d1af202744ea89cf116a316c67389d719fa017467e89d718b6339c02d8bcd143e2d8c076879d089a163405c80ff1af227544e788b51bba248c6e4810b0056158c451806d169e0afc31b81591222304c6438019005a082c5258b6713a219f44154019979a287c076879d02162d3c0ac8c130056158c4e7892307b600640d88087137e036c020859300ae096c6a7803a80bb017402d89cf1246027401589d50f32120c31e899101320e2c0a0409980b6273c45a802b0f32248c1ed802d0e8e28845258991053e2db413485a113a21554133869d0a6d017660d820100ba02e401589d50f32248c1d5832500da16bc04c405d814a01745a7874f0ad2103450a80d3025202d44de405d9a72316c5e68a1f16c603b43ce8c1b0b2a304c5b789e51b92042c1b781b10dd201741ea8096814b02e401589d50f32248c03682bf01330fd456f876c807b008400c80990079027604e8c6b13ad027600c806f0133016c4e785df0bba220c627409583a6273c47682ef048e277a044c40d03f1020e01580c715ea0c3202dc02b01fe026402d8087047e020c4ea80b906b2084c4e981c30112217c1bd8c3709921e6432f88c30b8a0cac3fc8156812700ac4ea87991242120c1b88ae10f7a242202dc05b005a274405b80990172027410c802b132200bc49080ff010e08fc4e984fd10be08d45b5405b8132027469c8dc90132024405c89d715ba09640168a9918d6339c62d800b0b1a2f845b181b90dfa304c465802f1af2353c1b7802b01ea0f544908799132222d404a8cfd00b6285414b405b98b600b45f081b90dfa304c5b78c31012235e44e889d7005e353c085836f04322d3c034805b03b2024a04ec091017200b44e889d718e2095c14b40998056263c060802b131e08fc04189d5106a021c01581c50426031c61b403b8dce00ea04bcd391a9e0d841188092812b1b141498822812725bc4a08aed03e5022e2a3816f074102260e181f6810700fc11f83af044901ee3818c6e80bb094c02e40798e4e1b6203bcbc90fd201fa03acbe30bc500d6465840112de1ea447a803480df004c01e403b92de00ea005c02d17c2002a034cc5b005a0ffa02dc02d17c20eca027c7270f0d01165e68524806f30c4269403587aa0112015c0350056273c0c5804f13b216bc6ee89db00ea00dc4e8802d03ae01bc64c81dd18b6304c2908c870056273c01a804f00be275c49180c7187e30c43df8d7919fa306c5f18bcd1a7601a412382510ffa2d8c1ef888700b203b416380e9075a304409987610bde10c44f88b9f119a1f3402d406993b601d401589cf006a013c02f89d7006e274449180c7187e276403b8035009e1ef406387c31762058c05689d90056273c02f8b2701de05ac1ad8323064e00dc4e8806f1bba01d401681d71932316c60989d70b8e30c467e808d18362f3469d87430d0a1b5c3b0836102b61b9c034896f00a2339a034cdc9009e1efc6bc8d4f006e274401681d700de32640ee8c5b18261484643847f07aa01a44eb89d9011a00d469d803b0f0e37c44b58aed0682019c23c407784a21ff429683df110e27c402c8133075901d601589cf006a013c02f89d7006e274449180c7187e27641d58069011a25dc089817513b604f414480e7081101be4ec804f0f7a1f0c01a80c7037a03cc18c85ae80d300ac01a804f0992031c4e7897700bf062c03180d716d5013e4ec89d50776023401a805f176200ac4e7818b057e013c5b989d680bf02e40158035006e274401689d513b202341dd804f018e08b44eb87071a7633a467e8c5b03ae32646098b6f04ba30c460d8be30b8e353c35882ed0b7635e457685b307be221c6088ddd1b92140a027c9cf02d6062c4918017017e21f40e480c318a21fec097863301d60a6433881770cdd00de01a8037012a33f44eb804f1af200ac5e68a1f139e00d401b8203183611f40638d3b186232642e38069048e1cd439b819518b61abc0e280d704b2304c10087610dc2276c6ee83df06c2275467480b90dce25bc383807b00bd01a601589cf006a00dc10185c7179a287c60d847d193230c435787610a2e34ec4eb806913aa1c1c67e8ce916de0974176802b139e00d401b82030b8e013c6bc8c1b0e422f3462d816b06c224ec49e8ddd12de241c5f884d915da16cc15586c1185617bc2928be10d221cdc3a1875110ca2b3c6a78d5680d300ac01a803713ae27644e7808d0756031c491818b02d607343e780770e661cd433e80b9079a14b41198511111604a42b9406791be2f6416a405f9822016e6e48278809f00d400b80378056273c01a80c71246243c441802b139e00d413080370bf217dc4f8867d0186299a01bc035018e00ac4e78923121e34ec4ec83ab1af202fc6a78281011a013c61885c7179a287c60d847d19321c840d7851707fa148464380370c660ab40948261127a24ec6ee8c5b01860d844bb888b09aa02b446d827d1b9237cc39d80890eca219201bc9cf0e422f340d782810b8e306c063892319fa377413080c312ee02b462d836109aa16ec01b866f122a19c201bc9cf0e422f340d78361127a1a8434181910a9e00da027c035018e00ac4e78923121e088409182b2806f2dec4a08b9f043a0b8201ac03713ae00d4027888307be00f2027c9d90056) (ReplayFast.packedGroup 6 0x54c6e48034808f000c00c80c519ce002c4e8802d1836000c0158015006e316c5f18027179a00bc29286b712de075c2ca8c1316de353c02787030402041c6ee803d1af2068c0a980768077275c001803d0312003c375402f939e27543cc8088804f002c00a89d10026131c4ed846b13ae0134013401398b6002c0eb89d1005a306c01b85951826372469c800b13a200b460d8c5b19ce07742c6800300561c0c6a789d51bba00f46bc88cb16de03d41ea8049008e075400980750d6e276c01789d6806f2f8c2f1402f97c6149447d8bcc804f00b40e189d70eb20614045808103fa1fba00ac00b13a200b460d8c5b19ce07742c681d717c6000c01587031a9e00f46bc8c311932304c6e488cb16de005400189db13ae00f4192814107d61f4a00acd3901ea0f5400a85e30ec1002e4ed800b09b50056001802b0e06275467389d7007a35e462d80970b8d002e62d8ce7005e002c2c680511826232c6e4801480170ff40058c1a802b27546a7800300561c0c67e8ce718b601446098b6f0076014c69c803d1af203d41ea8049006e1e644ed8015169e228c3d98699099207840b481c2802b27546a7800300561c0c67e8ce718b601446098b6f0076014c69c803d1af203d41ea8049134600dc4ed89d716c6009c0f781b1002a1d64235872a8093000c6ee89d7007a35e400c89af03f500de0018ddd1a9e00ac3818d39008e275c5b18037015e03b40dc8b4f179a1d640248110806f2d8c4d18c5b00b62754001802b18b6095c60d80370bea0dc43e2405b969e06d45e68bcf00b6306c5218c3100d1016e5a78b6313ae268c4ed8c5b034e1a4c5f080150eb211ac3954047800600f46bc801916ca011c06281ce80a724844ed8325098e014c08085af0915014e4eb8003007a072c0e38c68807733f462d80511826000c01e8d7900561c0c6a78ce716de041c1ea803b00260c944ea892113b6131c0e181010b5e122a009cce712de353c00189d51bba00f46bc8d3903a22a840018ddd13ae00f46bc81ed002637c46f9896b12ce26cc033403b8006353c4ea8ddd19ce275c01e8d79003207544b5866700750146017805113b6326402485951836070c12b81430431014664c8b4f015e1d9c2ca8c1b028e2f3c5b189a302b10126001802b13aa228c0498bcf16c603b2017c6790fa211f40248be0804f275c001803d004a09ac11388bd03c2040a012c9d7000600f4192821f18e222ec081401390361a540ce400393ae13ec4ed83e109b6000c0f081028007276c1f084fb09b6207c4ec802502062d6c5ab89cf13a2014401782bb038604dc26489230026000c30080b9079a014c4ea8c6b0002009a029c1b30f3209fc4e0809480a3276c1f084fb09b600940818b57139e248c5ad89d1026e132440f89d900260f74055838d1706091c02080b90a7a26fc06e80df076a27543cc89c0805f02e44ed84db09f60f8440f8137099227642a280530f6e070c1ce84fb13b6136c017813709921c2c01283e102062d5c4e7832f0662207c0e182bb002601b4000897f13aa02cc0288ac11596088a029c4fb002600944ed83e109b600bc0e1881f026e13240818b5b13a2014c4ec85450e160aec13a8a770f2e0aa41db83db075a2cec146806d150e21bc2e1405393b2151438585c50a6e014c13a8799011e0edc15489d507b625843008673075a028c59d80a913360a340fa8853048e0172017c9db07c2009427d802d005e274402f8131064a2d5c02d89d9041e08dc03589db07c213ec02f8131064a276415d80910ac601b2035c99104c5017e4ed83e10282017c264802d13a200bc035826300de02440128b5704f501be0bf89ce80bf132401689d1005e276c1f0802509f6083c5ab816102fa017c14582751616248431d406b93b2024415d856300d9017e27d87d902f9010e1e68bc0804b13ec02f89d913b60f8426d802502060cc4021807313ad010e4e7800913ad00964ed801300de02e44ed813709920f8427d805f13b2070c28989d100261e6449080250c8616ac51387690252078c0f3853d11da0d6406f83c50b8900964ed892100be27643cc80b9026e13241f084fb0386144c4e880130296009402183dd075a021c4e9807d048e08fc055404393ae004c0e189db0296009430083e109f6136c08183310586248402f89d90f3202e419781370992144c4e883cd008609fc035406f93aa275c63583df0002009a035c5c51382257404a854480bf2bbc4eb405d849e1cda02dc3e109f6114449487a516ae273a009c01306620cbc4eb83cd0576276c231828905fa093408d83430275004e009827b13ad00764ec89cf041608ac107853904c9004e000801d00250086010801d04aa02e41e6805780aa19cc20b857c808b0cfc1d2855c807b275c1ef803d038601bc2ef85dd0cae176405f803d012200644418881174e243c37189cf08ae2a044ea823f075e226c15386fb17320b7c1d68275024e03ec44e8178807b017401540198056006402e8d791b9200ac02d89cf003233f40638083179a287c11c8c1b08fa326462d8c1315ea276c4eb8245007a017c6748b6f13aa1c1c23b8521190e071436b803712de01e41ea8727075e084c6ee836f1a9e263c4a08aed0a0611e46f88df3008e198c03f841f17e20ba469c8c2b01e217bc02b8be10089017600b80c31745015e08f806b118a))) (q (q (ReplayFast.packedGroup 6 0x145c22685210fba00344ed807502ba34e42318ddd05760f341ef8d4f0e0603d4017804900a201cc03e81c5006e306c090807b15da16cc008800919ce2cf406c8cfd09e62b1c62d800f17c2000c3a5807f0125002604c8005000e0aec00589db13b2057403a800d005e01f402880370022171c5b18c9f169e02bc3ce8c3d1346004c0cc85171a7201cc60d81ab024201ec6a7844d0a421f7438180f515da16cc2318ddd001202643818d4f005a02e44d183df16c6316c5bd88f100fe30bc04385290f5e14645f0805904a2221c048877e8013273c0048be10de223c403f8c2f010e14a43d78c5b0a3100464ec802d01722fd45fb872112a2259435986ad139e151411f871100762d7c2e281df0cda0182007c23f13b6095405c8a83165a22da001c00b13b2001c4e7800917c2276c0ae872100ea34e42e38005169e268c5b184ed11e2087467381db1836007400181a4801b276c00589d900ea003c271800c801f00e4044400d8016276403a802d005e0172005c00101720f3400280070022002c00682bb0052067c02789db0646021402f800f09c601ac0e28035002a005c00083cd01720aec014819f009e0efc02a80470afa24d406484430ee1005e1d08443144d00560028007002202e4021805500020f7c4ed800701720014006819f009e017c19180850742190c4e7800f00d607141d689d30676248c050401180020f3405c82bb005213cc04689db04aa0a245858417008a08ec0dd400f80020f3405c82bb005213cc0cf8323010a276c231800f13b609541e680b907be007c02b8064801f003c1d0864d02762abc0058a5a801f276c05c80550042010a006c001000e0f3405c82bb005213cc0cf804f13b60c8c0428255000a0f7c00d805f004e01ac00689db08c6008449b800307cd0036006801f00ca023c610400d875602e41d687a301f2273c12c805a800f00ac00c8014800b0014015801900290016000800501720f3415d8259000e003c00686f90022273c3a780950bee008a006c007000a09644ec8033001a005c038402393b62c844918c32801b0aec002825907be008c04a8a67004a0032011c9d5075e02e44e789b9047e2e4401f812715b60eb2003c001000a09640038085162e013c00b807113aa110c59e4007800202e41e682bb000a09444e8844300ce00a45ba8b3d13b200ec4ea802d10be1da44e98006802f18242f98736801b276401685f30bf62eda002c001000a276401583ab05762dd4221800101720f34002802b0576276400786f900220004002802b017227641e682bb001e1be456e89cf0e9e276c0068b21025206a2008c64313b5003e1e680b900aa15f40668770801b000415d819f064e0c8c1d583cd01720f7c4ea80310df2193457e8b211246289c094866b1161001600083df01722b741e689db002a0aec231825500ee0014006823f000e0704040809b0c4e053407e83ad019e0a245ba84f3087a0114108400d81720f344ed807515ba005415d815d000a00044e7802d0886248c01483bd0ced001e00089db01720f3415d846300ea00b4160815f0e22164457e86f90f6e084442e85f1088600bc5f781fe800b276c05c8add002a05741e682bb04aa118c03a802d00a6005c0118289000a0f34006800f00220932002c00515fa01b40e0808501361da40a680fd040e275406680cf020a085401e40058002276c144800502ba273c3a789e101720f3415d825508c601d4016892304222c1c23a8415023a106c08b811b0a8a168c01d8b09061613cc4f38b35082e08ec00386a50caa0104410402381722b7400a89db00ea00b40298017139e0f7c1d6806f00460efc0318047048a00e2011c07500ca138c0284017800202e456e8015079a0aec4ed8075005a014c0ae83df0582190c37c801701aa01a43a7802d0e221edc42d802318fe228c038855709ce24cc2f980790e6e1d943b5848108f61dba034c3ad00ca138c02840178e2200b4024802f002e00d401283ad18fe228c038892116d6317c3038a3517f2102a00ac9db00ea00b4024802f048a071401a802500721dcc4ed802f01060f7c03489d5075e14bc41f801515e101de000860300ed02660008d78812f2484124406593b604d41678b30807b192437d401793b6019401c4001802e000401e40958e9e1cda049cc2f0f5e14a404340838006020a00bc003002d00e600180388123000c216408f80060a1a045c003062502260018834810f000c1e7407d800621aa03cc003032d01de001827680eb000c0c640738006224a038c003030501be001818080db000c0bd406b800605d2034c00302e1019e001816680c7000c162405f8006262a02ec0031271016e001822880a7000c26f4051800620ca027c0031761013600181188093000c41a40478006142a01dc003021d00de00180ea806b000c06b40338006263a017c003018d00b60018af4804f000c04f40258006018a00dc0030f19005622b8a8105bd004e4d18b630a1a0ecc10d8bce80172a3430040038006275c005803d18d5002e67e800b13a2000c4ed89d70032004c1d58325098e023400a80e9003613dc27881ad06c600ca00dc32513ae009401d8a4d056e09ba00ac0030032011c00d8c11001627440168c1b0056005401b8c5b17c6009c5e6802f0a4a1adc0eb85951826339c0ee858d0e06353c6ee803d1af2) (ReplayFast.packedGroup 2 0x2d8c0cc804b00162764016807500062f345e7800909c600bc02e4009800e002c4ec80750e22003401683df005e0124039892316ba07145bb83ad0ce62da463f40038016276403a800300162764016807509c600bc02e40038116000404c85c716c6327c0028b4f015e1e7461e89a3000e002c4ec80130332)) (q (ReplayFast.packedGroup 1 0x2cf403389d90ac600ec4ea8051011200b442187991242025c02687c304bd000e00589d900ea000c0458c30800700145a780070016276400985c71346) (ReplayFast.packedGroup 0 0x4eb800101720f3400382bb00060fb421f802916ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000860008040000800040040000000000000100840000004a00000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000860008040000800040040000000000000100840000004a00000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000860008040000800040040000000000000100840000004a00000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 55, 58, 86, 91, 100, 158, 170, 187, 206, 215, 229, 230, 235, 250] 0x4000860008040000800040040000000000000100840000004a00000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
