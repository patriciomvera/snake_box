import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762bc568ab) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x10e1e9)) (.fork (leaf 0x15a2744888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xd159b244)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d439865) (leaf 0x138840))) (.fork (.fork (leaf 0x105145) (leaf 0xb155b2b4)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762744d893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xeadce252)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1aa34c62895)) (.fork (leaf 0xda1942682d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc5582f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f63dc79873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3c43a8730e41c630851062)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11e88c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5702e)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12e8ac)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 113 [114, 115, 117, 97, 81, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233448851)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20230440841)) (.fork (leaf 0x1da2f4568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de33c5786f)) (.fork (leaf 0x12223c46889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xd85a9248)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb956b236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x110a1f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf25dd256)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe45c124e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120890)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xffdf825e)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d21a432849) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd4da2246)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb5563234)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422744a81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xee5d53a8)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2c45782f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe0dba372)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de39c71867)) (.fork (leaf 0x18622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x107151) (leaf 0x11f88e)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xfcdf23e2)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a43c86d0d61a630849052)) (.fork (leaf 0xe21b43582d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b44682d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdbdb035e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e43a869) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219431845) (leaf 0x12d82a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ba354668c5)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22644b889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15626c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1025fd3f8)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21c434865) (leaf 0x106605262))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xde19c17827)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x15a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd2d9e33a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb355f2bc)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1422744d88d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xecdd2254)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc35867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d239c71867)) (.fork (leaf 0x2022043c841) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x73066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfbdf025c)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xee19c2b847)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4748b1)) (.fork (leaf 0x14224446889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12581a)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xee19c2b837) (leaf 0x126645274))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbc5712e0)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844e899) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf45e1258)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be35c69857)) (.fork (leaf 0x1e61dc39833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x117197) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x10615d) (leaf 0xe65c5250)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xcb58f240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x130830)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c48851)) (.fork (leaf 0xda1ac2582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2c4568ab) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de39c678af)) (.fork (leaf 0x10d18f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x107147) (leaf 0x11b806)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xf05d9256)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x108a0f) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17e2dc578a7)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16e2644b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13224444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc758730c)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xfedf625e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235469895)) (.fork (leaf 0x1da1b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10813d) (leaf 0xde1ac33863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1a625c49883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdcdb2362)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f42e83d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x14b866))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf85e925a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d439865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722844c889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1298a2)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23a473869)) (.fork (leaf 0x15a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xcf597242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1035ff3fc)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda19416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xd1d9c336)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d432855) (leaf 0x11de34270))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb255d2b8)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762744d81b) (leaf 0x1478de))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12a824)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3582f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2644a893) (leaf 0x145683504))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239c718c7)) (.fork (leaf 0x2022043f841) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc357f23c)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x6a054)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfb5ef25c)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xea1942a845)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4778e9)) (.fork (leaf 0x16224447889) (leaf 0x142854))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd95ab248)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0xb212422809) (leaf 0xba56d236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1141fb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12c8a8)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1e61d439833) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x110197) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1288a0)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xba15422815) (leaf 0xca58d240)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x15222414809)) (.fork (leaf 0x16e2bc53827) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x1005f925e)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c66851)) (.fork (leaf 0xde1b43584b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1622b41882d)) (.fork (leaf 0x10f1ab) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141852))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc33837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x101147) (leaf 0xb6565234)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13a2544681d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12b826)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2ec4e89b)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ce38c63867)) (.fork (leaf 0x18624c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12f8ae)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xda1ac3284d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xda1ac32863)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63d479873)) (.fork (leaf 0x12e25449883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdc5b1360)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023846e8a1)) (.fork (leaf 0x102a03) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c470881)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf75e725a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1378be))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c678c7)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722644a889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe7dc838e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x102dfe3fa)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21a432829) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1131ed)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x123896)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc39867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4561234)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x112a23)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xeddd4254)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2c45782f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x146685508))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe05b9370)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3a473867)) (.fork (leaf 0x12622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4d82302)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xfc5f13e0)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xda1ac2684b)) (.fork (leaf 0x15a2944682d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16228448889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdb5af24a)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x106a0b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbd5732e4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1822844e891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xf55e3258)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc5b8b3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x14c691520))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba1540e815)) (.fork (leaf 0x1722a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2b4558a5) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c5786f)) (.fork (leaf 0x11318f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x124898)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746689d)) (.fork (leaf 0xee1cc33857) (leaf 0x13a844))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb8569236)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x10ea1b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf15db256)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c436831) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c5b8a7)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14968b288))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe3dc024e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ee39c63867)) (.fork (leaf 0x19224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc8589310)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xff5f725e)) (leaf 0x1da374668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ba35469855)) (.fork (leaf 0xda1ac2682d) (leaf 0x110619268))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a626c49883) (leaf 0x144681286))) (.fork (.fork (leaf 0x108159) (leaf 0xdd5b3364)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc157b2f4)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x87)) (.fork (leaf 0x1c629451883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xea19422825) (leaf 0xf95eb25a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d439865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe9dcc252)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c54869)) (.fork (leaf 0x19a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x122894)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x103e003fe)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0x105603262))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b45588b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19a2744888d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd1d9c244)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d432855) (leaf 0x1388c0))) (.fork (.fork (leaf 0x107145) (leaf 0xb1d5c2b6)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762744d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xeb5cf252)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc35867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2c4578a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13a2644a893) (leaf 0x145683286))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1111e3)) (.fork (leaf 0x2022043f879) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5d03a)) (.fork (leaf 0x1662ac51883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfadee25c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x133836))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xba15426845)) (.fork (leaf 0x1da2b45582d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x114a27)) (.fork (leaf 0x14224447889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd8daa248)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3546685d)) (.fork (leaf 0xfe1dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb9d6c236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1121fb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe619431823) (leaf 0x12c828)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c63897)) (.fork (leaf 0x1e61d439863) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17e2ec578ab)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x10d197) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128820)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1922a444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc9d8c240)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xffdf83ee)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a432829) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd55a3246)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33857) (leaf 0x12163b272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb5d64234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xeedd63aa)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2ac5388f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12789e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x14624c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc658523e)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2b452825) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12f82e)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1181d3)) (.fork (leaf 0xfa1b435865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x20238440861)) (.fork (leaf 0x1da2f45682d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63d4798d3)) (.fork (leaf 0x340580a012223846010) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdc5b124a)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023846f8a1)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12d8aa)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be35c4b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13783e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1be35c678c7)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422644a889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe7dc8250)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x19626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcdd94242)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x102dfe260)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 40 1 5 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21a432849) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x620bc1682b)) (.fork (leaf 0x1762b45582b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10e1ed)) (.fork (leaf 0x19a2744680d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x123816)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x108175) (leaf 0x11f637270))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11a804)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ba2844e89b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xed5d3254)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de33c5788f)) (.fork (leaf 0x1de2fc588af) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2744a893) (leaf 0x146685286))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe05b924c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x20220438841) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc4581300)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x79072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xfbdf03de)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635469893)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16224446889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12589a)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1ee1dc33857) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1422744c821) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf4de2258)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13225c4a889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x10815d) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13623c45883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1308b0)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xde1ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b45582d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1de39c6786f)) (.fork (leaf 0x11018f) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x124818)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb7d68236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x10d1fb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149862))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf0dda256)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c69857)) (.fork (leaf 0x1021c437869) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c578a7)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de39c53867)) (.fork (leaf 0x15224444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xfedf63ea)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235469855)) (.fork (leaf 0xfa1b43582d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee1cc33863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16626c49883) (leaf 0x1438d6))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xdd5b324a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e639c718c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7)) (.fork (leaf 0x16629451883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf8dea25a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439855) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe95cb252)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c64869)) (.fork (leaf 0x15a2744688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122814)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x150870))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x103e00260)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433829) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x15a29416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd259d338)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d432855) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb2d5e2ba)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12a8a4)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3382f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1aa2644a893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdfdb824c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x2022043e841) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc357f2fc)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x72064)) (.fork (leaf 0x1c62cc51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfb5ef3dc)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae35469893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbe15c27847)) (.fork (leaf 0x1622b45282d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a224447889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd9dac248)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbbd702de)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1822844e899) (leaf 0x14a864))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf3de0258)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be35c69897)) (.fork (leaf 0x1e61dc39863) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x114197) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xe5dc4250)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xcad8e240)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c64851)) (.fork (leaf 0xda1ac3184b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b4558a5) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd5da4346)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc2b837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x105147) (leaf 0xb6d66234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x17a2744681d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12b8a6)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17a2d4568a5)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744a815) (leaf 0x148689510))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ce38c53867)) (.fork (leaf 0x18628c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc758723e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc548a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xfe5f525e)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b2354698c5)) (.fork (leaf 0xda1ac3282d) (leaf 0x134838))) (.fork (.fork (leaf 0x10213d) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13625449883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdcdb224a)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a85d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf7de825a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1a233c668cb)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14685c))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x129822)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13a2444688b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xced96242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722c454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1035ff260)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21e434865) (leaf 0x132834))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc5588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1181ed)) (.fork (leaf 0x19e2444788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xd45a1246)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc39857) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb4d62234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ba2844e895) (leaf 0x148860))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xee5d5254)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc4782f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x144858))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe0dba24c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d239c63867)) (.fork (leaf 0x14622c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xfcdf225c)) (leaf 0x1da334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b435865) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1a228448889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdbdb024a)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1181df)) (.fork (leaf 0x1021e43b869) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbdd742e6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xf5de4258)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe6dc638a)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1025fd260)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233464851)) (.fork (leaf 0xd618c2582b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc678af)) (.fork (leaf 0x11718f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd7da8248)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8d6a236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x10f1fb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf1ddc256)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3646b897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1622bc568ab)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe3dc037e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce31c53867)) (.fork (leaf 0x15226444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120810)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xff5f73ec)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1ea354698c5)) (.fork (leaf 0xfa1b43282d) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1a62cc49883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12681c)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ce38c51863)) (.fork (leaf 0x1021fc3783f) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e80c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5602c)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12e82c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1cc32855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x102145) (leaf 0xb0d5a2b2)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xea5cd252)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xd0d9a244)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x131832)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xda61e28a25078d0d9e453834686c7200453b87fe85df241c17789c686c326fc31a87e702ae0b2a1a1c8a70699087610e89c285570aac4e2433993920b3410a42198432270a198c3ef14520fc218ec1bb09650c4e3e3878f0fc90bbe1c8842685db271c1e083c900d20fec0cc42eb938204fc22681dc854f0ae415342e9834a1aac2e785c885cf0c94190819885c706c44e042e18e120b2a16ec80314ea201a166c8bb117a065a165c813101a066a163c9c303d605cc10c42b782f6065c45f88bd1396271c23f846e85670e4c23b42ad893e11b2154c87b05510aae14e8853055321fc0cd42a785660652152c0fd01fe0662151c97112ce11ca150c4a108d90a7e4118827032d0a764e2884f0306214a106c2b504190a6e0d182ef00dd0a5e7218e528413082464d429584123262149c209192d0a161048c948507082464941bf837e2eba140c1bf175909fe0df8baa84fb06fc5d4426d837e2e9a0e8c1d1174109ae0e88b9e84d307445ce426783a22e6a132c1d11731074e0e98b8284c7074c5c0426183a62dfa12fc1d316f909760e98b7a84a3002c5b9424983f22c9211fc1f9164508f60fc8b20846f07e458f423383b22c0a0efc1df15e508c60ef8af083df07bc57241fd83de2b8a0eacad503fa0754563422b83fa2b0a114c9bd0a2d08964dd8292809f26ec027421f92ce155436a4215939225f43d488e084230dfc078420f86ee0d12106c357068d082e65687ab195d082664780011921081e5c285d3170d07ce1b0834a83bb06b44e041db81e2009407b41d795f6155c57e41d396ee06945bc41d1972a2e5c0a0c9c10282179c4e441c197622ecc0b6c16d138106fe5d181a9174903062c280c1138503865b28b6314062cfa005c00b16a62d82005c20701c207e459381f5163207cc58481df15f207440e081d303ae076c0df800b1ca2393c544400b80162a5a0dfc1bf1549076e0ed8aae83af075c55e41d383a62b320e0c1c115b907460ee8aea81c307e40fa81d903be07bc59d8b3d16522cac5928b15162e2c2c5828af315ca08240ea81d1158a2b1c5608ab501c22aca104cad501da2b3a103c1f903ea07645a78b51167e080c59b8b25162e2c0c57d89ef15f9080e59f8b2913fa2caa0fec1fd1562068455941fd83a22ad20fccb1b034e2c720fac1d903e62c1a0ecc1f503f207640ea81d115ae2b645688ac5158e2b0455a80df156507e60f78ae683eb077c57a41f383e607bc0ee8ae883e7077c57b41ef95be000c57041df95da068c57741dd8382076456d41c183a6070456541d383ae074c55d41d783b6075c55641db83b607747278e4d150d07760058a9483b706fc55141d98382075456441c183a6070455c41d383ae074c55541d783ae07647268e4b150907660058a9283af06fc55041d58382074455b41c183a6070455441d383a607547258e49150507560058a9083a706fc54f41d183822a9c0e881d31c8e391453f41d380162a320e8c1bf153507060e081d11c92391c54041d180162a3a0e0ca9d037f26ec54c400b936e2a2a004c0091486002a0dec0091482002a0ddc009147e002a0dcc009147a002a0d5c0091466002a003c0091442002a002c00513ce001a0d4c00513ca001a0d3c00513c6001a001c00513c2001a000c00113be000a0d2c00113ba000a0d1c00113b6000a0d0c00113b2000a0cdc9bd1372274a0ccc9bb136e27420cbc9b9137a273a0cac9b7137627320c9c00b136600220c6c9af0015062e45b800a831322d400541879166002a0c2c7bd000d060e3dd800683031ee4003417f8f6e001a0bec7b1000d05ee3c3800282cf1e1400141658f06000a0b1c781000505863bf800282bf1df4001415d8eee002a0adc5fb000d05662fc800682af17dc00341558bea001a0a9c5f3000d05462f88006829f17bc003414d8bd6001a0a5c5e9000d05262de8002828f15f400341458af6001a0a1c579000d04f62ba8006826f15cc00341338ae2001a098c56f000d04ae2b68006825315ac00341258a72000a090c535000504762988006823714b400341198a52001a08bc527000d045629280068227148c00340ef8a42001a072c4ed0005038e275800281c3139c00140df89ca000a06ec00709c6001206cc00709c2001206ac00709be0012069c00709ba0012067c00709b60012065c00709b20012064c00309ae0002062c00309aa000205dc00309a6000205ac00309a20002056c003099e0002051c003099a0002050c4b10011027e2578008813b1174004409b871a002204cc3890011025e1558004812b0a840024093853e0012046c26d00010206134800880fb099c004407b84ca002203cc263001101de130800880db097c004406b829a0012034c14b0009019e0a4800480cb051c0024063828a0012030c1430009017e08e800080bb046c000405b8232000202cc1170001015e089800080a7028c002405181420012022c09f000900fe04e8004807b026c002403b8132001201cc097000900de04a8004806b01b4000403380d60002018c069000100b603180048053017c002402780b60012012c0590009008e01480008043009c000401f804a000200ec0230001006e0028021000d0066002801f000d005e002801d000d00560028019000d004e00080170005004600080130005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x272a23ac47513950fae1f589c88b2b18fc4df42f585ea27122c9c0010f1106e60dc892a8b23238c4e4458b91d627222c4c8e51391161e0dd89908aff00143e2457d91c227222bdc8e9139115e63a189c28aef1cfc4e14575834e15fa2b9c855138915c642889c484df0004137456f90a62712299c0030a6506ae0d588b887830f044e3411f834a047a179c2f313890bde17b89c485f30be44e242fd85fa271217dc2fb138915b60d1806e8057068401541b3836627021e4c3c9138d0f161e289c687870f0c4e343c7878e271a1f9c3f313910fc61f889c887df0fbc4e441af835e27022b5c1a50b9115a631d89be8acf18d44df45658c7a26fa2b1c637137d15860de89a88a7f255c4e5453d92b6272a29dc953139514e63a289c28a6f25744e5453592b2272a260c955139511be23789ca844308844e1440583461502200c7471385098639e89c280130024260423d880210144ea41ef84c208f45b680e116de2d4c5ab8b4303de2ca40608b2a847b2d4c11e4531848e088a1efcd4f07be3542258c9c30eb212c2160c55512ce174c36542bd857a0b040ca452f939625fc35984ce83eb272425489c9027e07d2296c0bd016e0652295c7530aaa167a294c9c102d204e40ee452784a601240784525873a0652291c009098113be2778ad2847b08f45ad43bf877e385a290c3bf1c29075e0eb8afe836306c4587451f8aa6147637d86ce8a3330dc37f8c388a2f1be42e886d28a2b275c15686fd0d9d144e6a788811aa1144600281988a1b31d411f8c728a03311461b8a1d187113d667f88151a0113ce1a289fb069d13c63a8873e889f246c22789c889bf04fc1f8425b889a096a22ac2cb09be066a19ac0bf044506d60da89c0855b25944b089d6851f0d2c515834484b710a4516842084a30ab44e5423f84b62702119c1ed03d60652101c335110227120fcc9c7073210d41e041f588aa0a3a0ecc1a109e9074e1878d3a811b017c046819483a3176c37c86ec837f03d44f980fa81d30c8c18f89d4801713c427981bf03a2077c5c981d3047e08cc00581d903ea07e45b98b75040603a45958b650b0e2bf2074cb03162e09445948b6301d22c2a128cb2516262c8c59c8b4b16a62d72119c233166609440708b46847f0944070823f16962d7c0058b7489e707045de44f1979e2efa131c1c11775077e13184f1047a2d7c0ef823f169913c65b8823d16a62d6a11ec1df16922d1c10181ef83aa2cba0efc1d504662cd20eac23d09e213cc0ef81ef09de0752279c1d7160113c60d88b1089df2b3c0268ad0800f32040038c8289db32ec0028cbc89d733243e58cca89d336141c18d828903271c6f384391bd10efe4e383bf1c26120470843bf877e272a273ce33037a38d2124ce3b001238f211fc233167209240d881f5162908ce11f84e703ae08ca273c1b1162507064df8bb10382270c3058bb2841732bc10589c9052232b20d8cb0b01222c320d6cb6316ca16c42d5819a80c727040d68063036113960d3819889c70a2c15e826e89c3140431f44df8f221fb2158c6fb0df20b2a139c001056209cc13744dd91f623aa26dcdcb0812373226cc82b0a96150226bc4d30e160db226ac84d1389134e38787130595134661b87171871133e4e5895314f2256a240c481138d11c623889ca81270c440498316851f0a3c1f544cd8c7226fa0b6c16d0c16270a026c04d1381132e1fd83fd033113261d683ab0329131e40f88210335131642789c4898711fc1cc8476897f224c44c819a84f7121c13d83c2897b18a431585988173022c05c80f68977272414483fb07db0fcc50483ec897316cc2da89d6896f152c2cd44b58d2a1a444eb44b38d261a644eb44b19386181c35c873e877f384470983bf12d22712257c2cb03361e2c3f544ad8eb21cfa1efc889110e066a014c8ef11ea275a010c2cb0fcd007e5f78c04803b00a400f801d00420ddc07c418587be061224ac5551389105e1c9841689230e94226842082cb057c0b287e48917050c09e85988913103c4ea447b938206dc50482e288e727244bf82cd08cf239453a88e888c7092c07d43db937e052c1ed86f0884b108451a842488c337ec0dc8dfc8437286410d445f873211d222ecd4f064e354222dcdcb1b9a23ec47e819a8887066c3c88856888327c407a443f92ae29bc4ae4021803e00844f98344887b348c69b443b9b1e06ac6c8441d9c3a107221bc24b01e910c61cc846e883f1f9c406838706c10f761e9814b081506160a581848533116414c418587720ef40c283dd07a6066a1d9c3b31c4d10761d98e2487a30f444e2441b92f225cc4eb441788fe11d2205c8e713910f9613d89c687c725fc2ed88e087c31be437943df8fea1fc43f34151937e18e40a8863687a70f4c4df43dd87ba27220c2c9c90f3e06141eec8e314fa239a1edc15702a618d20a5c14b137d0f4e0ac81550c690f4617c8a2505f50f3e0cd82cb0f8e1e2c3f443cb83720f2a1e6cdcb07fe37321e5c42f07ee110c22f43bf9c22121c70943bd8fde1fcc3f343b98fca29dc3f143b39c4206ec711414b8296053431a43b18fa61f6440143af859a254a1c5c82f07150e3e3a08a6f0e8d0e3640889030fcd0e2e4168196836f06dc4e04389920e271c1cc8422870f050c0a9819a86db203c40889d686d71eac4e44145828a0b2c0cd81830fc5)) (q (ReplayFast.packedGroup 6 0x1a064e48dbb079a182c6e18dd30cc519fe64e83e5193d19f664e8793193d0fde1fc83f6845b08b411389d48b97172c2b546698bfe17243008d6f0c060a1433446738dee19ca33dc19b08aa1e4433cca490fd518fe37c863e845f08bc36885d1137d05560aa86d08cef05b44df4675849603c2339c6fd13ad19c66a38d5c80e301c42b6466f9aba35ba336c9c3049619ae0b582188cd3182c6d186630ccf36c4332cdc31ba5080e10181988cc7176427483b30bba07f420e826a87ef0fdc4ea46618df6066a223c4471391197e60b8c2a8cbb1f9c53887e88cb71534202464d889a193232cc5d10d95111e1fb844707e1195e37d855d0ddd19562a48404823b14143f3811d0999110e0ad814f0de10aae4e282ab0552154c22146538552066c3c885728ca32284283864f8aaa1d742cd464d82d61082325c4530841121e4b8848713891926365813d0da107d616e81f48c8f1d4431a87488c8b113c22987fe8c8707a40f3817a8c831274255853a8c7f176c378462188fe188231ec9c504ee0c8417e463b84c229842bc463989fa07621a8c37701560d42233c467139118de24889c08c6b182430381968c6713fc0ec44578276047a0fac9c9027e12a40fa880710060a4422b83ea87c3176c1f0463183360b2c3cf88088c5f27142a986cf028e15ba316c16b137e1d440b684008c5710d430f46298df6189e3798a5d0ddd072603583c68387070c0e482e68c4705ac4df816d0959188624384c08c3f108c509842a8a4b0e6c2924417882e272a30dc9cb094211b430ac1e903ce0652309c27504dd175e05f837706a1173623f847687db0fb44e44487890e271a017c02f02de00aa1b2c365114627120bdc2c3058a06520b1c17b02c615f22e4cd5d1abe11746a18d251a5d0abe21a82af084d171e6d58dc08b8b36ac6de427f9b3e35ec13f45c39aaa359a2e0cd2b1a8916fe6958d3e8b7b341468d451b99b633ba275ccdb19e90a0e14184ea8a1b30f462944f1987a3162276c26d184d139e6098c2684bf304c616425d84ba3012115cbc517bd082e5e28bd8800f001c2eb8d40800f001c2e68d2c800f001c2e48d1c800f001c2868d06800f001c2768cf0800f082c115825f000e3292105c20b19b908ae240822b0b8e31aa240c4610b8a3152230c4590b8630fa22cc26d0b8230a2136c26d0b7e3052136c25d0b7a301a132c0010f4a20243ea878884bb07041368bf0838307041328bda838309740e08bc6870b05ac4e1817109e226fa0dec75f037a227c482896f13510b464d0851a80ab0e1402a428188b20b420eac1d50501075e0ea8b5703ae139c5b5425d83aa09742408b58877f11841df45df88c2177a2ecc5d90bbd18466e48dd88c1f371c6ec460d9b92375a305cdc71bad18166d28db68c0736946da46019ae60a4a2ffcd4d1ac517f66a58d628bf735346b045f99a9635822fbcd231a7117d667d8d108be733f468845f199fa344a2f7c27d19cd082662f82088bdb318410445eb986a31222f4cc331891179e61a8c4a8bcb303460f400b80162ff2140cb5704b9075614081d516610a065968b44849338ac124426b9c520922131ce2b1c5d07f67148e2e83bf077c5f1400b83be002c5f341ef83fa2f220efc5e504c60a0413581ef03be2e422f2c1fd1799178e0fe8bca849338b412443b39c3e0eca1dfce0f077d177e70683be8a43382c29045dd9c121482230cde508c117666f1846089df378427744e99bbe13ba14acddd05290a4e6c08292850b35fc142443b9afa10ec2748d88887710ec6ca45d79a52173668c85c99a06143667684ed8416336213eccab04f909a6654826884cf329c13344eb9946097a105c00709d613b4650820b196113b62768cbe89d713ac666420998e2082211bcc6f046d08c66368230850731a411540078b8e0a0c0038c670a1a31da003c0071909171e62885c59876170e61285c1982216fe60185bd97da09b65eb826583822f0a12ecb6903ad070627381c104da09945c48b6704b907060e08bb489cf2d54240cb2d168106c656081b0852f2afc0d84249852e09242738e38849309247204297852e12042738e368903092471f446188c237e42408dee88c3118470144ef89de37dc2408dec89df11847004295852a37d42408dea852b11846ff4293852613a46c6429388763662142c28509d2362a142c43b1b2d09fe13f84e91b0d09fe21d8d9284fb09f413f820b197109fe2768cc684fb13ac66a426984d209f41058cb684fb13b4662426989d6334a133c26704d2082c65a426989da330a133c4eb19a1097e12f8267041632ca133c4ed1981097e2758cce8413082412f850d18fd097e0038c8c846f0a5411b850d18f908de0038c8a84630a4c118850d18f508c60038c8884570a14115850d18f108ae0038c8683fb07f413f81ef171a09a20fec1c11771075e0eb827d04ce097c5c541d783822eda0d8c2370362075c11881fd045613ba1cfc39f138d151e6f8844f1be5107e0a1841e82fb0b2c0cd87eb02fa201226ec9c90f3e13722a0c1a30a8e1502271c35706950df61be834a814b0004271406f83460294044806e89b3068c26c445f939611fc22f44b78b0212da2ddc31714520c6207dc02d004e03ea2dcc31b13e60c522dbc59d149e168a2cbc6d314a21b42220c44101f10da61b489c6871f0e3c4e1446d88da) (q (ReplayFast.packedGroup 6 0x1ec61bb81da8f2b259c3ae86ab0fad1c566998dd31a8e370c6ae87cf0f41086e4e1821b043919f60a9819a8c0b25fc350863f0cc21bc22f5cd591ab6144c69d85be839b02cc28541c5838a073417345e78bd6179c61b8c39185e287461141378b3a04dc2cd46038f86271a149c2930c09099e1498602846308c413341df83be2fe2302c7150c0910ee38a8db284fb10ec6aa8d6c84d309a433e827d19d11e061348ce48edf09a4671443b88761dba142cd7105091c2638489c88ef30af40ca85250f611da6412879480b3067c02c46bb84961de231bc7c70d75184e0b48768857305b431b41c9938e048c0e4402f857200ba1cac395051a184a315c2b50c55137e4e4849f09bd115e2098780814b0e6c13a80a487530ea422b45718ae227120d7c1af1381151634f85450ab21012139c395051a09ca126c451049a148a31dc63b1385200e35285cf0c0e15aa3a1c74317d508ae103822a8ff3021407b47f792fa14da3fac0bf06951fce4b385348fdf260429a47e3874e0ea40ca47e18d5213023efc5030fd51f5e2e786ca8fab0a9c3e9c43508451f3e6b782848f8b141c3f247c387860f242e984390ac51e564b386a10f290e8e1d083a303291b2636486ca8f8303dc4f580f888c3118430147bf9ab21ef63b78d6b08751eee5b2810916c51ee66a3866f8cde0a123dbc3cd08b627223dac1510595170e67f8a311a0109fe2e1827e8e9f270c3b1874f0af109864e1826114aa14e23aac69f0abe1952123c24701ed1b2653286c88ccf308c28c8c2b18810fc64df85070ea90fbe4e4844d07de28a43cc40c3818605ea1f5c7150ccd08f66e984e8812b0fac04a83f082ef1d7428b41038202040c11e82a480b3016401181768e0710cc3814501988e14046118c2a8f67128426147b18516184a26dc4fb03b112266e58dcd09b612223d7cc370e2230e23b9c2cd0ee5174e2e989be8f5b022c2b6478187fe10444e4819911f61e023d5cd5d0f4f374c6b78dc3050a1e8638a8db08f3b288c17c42af88a60aba3cdc9c9089a0faa3ccc9c9089a0fc23cbc0f113ee03ca22bc16908ad049e09389bf0ea21b2a3cac98112bd1e4e4e282fd13da0bda256c9c30c6a12b23c4c0b501461e244e1478d8ea615542cd47898ea218d42bb47778eee27023c3c6b312fe257a3c2c003065606623c1c9670d951e06001819a8eff1e9c2c9477d938206cc4f581b48ef705b42134779938608fc359863a8eef010c3bac25303b91dce4be895e8ee3023c079403781ea00dc078474192fe14ea380c0fd010e03da340c8a7069d10c6080810313a9025e04b8198875f272c23f843080f7272c4bf83ae80db01ec03682e28b0b02fc0608400842f085c2c284008cd3227445289d68cc70f9433f85928a8f271c2a38700852f151c3a082971a1e348468486688c03151c34045e38a8e198a230c7410c0109fe14b874104fd0a562a3829488771d0421d4207840e178a141c67d0505099e33e82668363081c0d8846118b109a633e82688bdf19f42f741ef840e07ba0efc20703bd13b610381b109d9116610381b108b1001e0d8867d040e001a240c2070362120212ec207036209720e0c20703620702070c20703620382136c207036209b461645e5801617922ecc5470bb10efe2a383be8bbf151c2ef44ef8a8e13ba274c54709d1181614b86048c070a5c30142858e820a12149c7411aea0a4a3b7c2971b411c5614b8da2894b16042c18196889322942b043e58f260f944e24257894a11241bd8257001105d64e281970eda1e3c262417382e605d40ca47118e2a1c440cd436b92361082148c29106d51aee3d286ba8ae315c4538856e8edb20a441581968ed3113409d81dc836f02ac07b41af835e284c0db4767938a0b9c1e8476588a605bc210475f93961acc4c0853a8eaf0d6c1a541d7938a349c22e81d68443270c0b5824504411d563ae85628e9b06c4103825d17a91d1e4e082450e8b04fc0da474397d21a4c4df473f8a8e371437f86110bbe13a439ec3b30bba107439f467f8f8e1f240cb450b856a0d741a3400b840e2efc39e800a852f366c1cf8d9c840f081c4df41b18362142c14b467d8cfa19fc4e247419af2229c6bb473f9c62092239ec1ef03bd194e32989c48e67272c24e8416808f073c023847a8ddf1bec28e81290ddd16e614483210b711cc63c587238f36164a0bfc17f0af51c862ab855505f51c7e526859c8e3b155c2aa83d08e37113421647198872271a0c0c7e703021f920a9c6cb02a61b3a32cc75d0cb11c5e265833082ff05fc2be4713891e11e423b470f86e613ca385c24b13811c261f583f1051201ac0cc467b859619ea334cd1f1a6a351c334470792fe18fa33cc6790fd91a2640986888e0b127c23b4703885e2752335c9c3048a19aa380cdc50c22198c37fcdd31baa0f346dc8dbe8def36fc6e746f597d2073c5f546e7939204d41fe83308dc72f54105431d89060c72366c6fb0aa607520ebcd2f1a8635620eac6cd14ae1b3a070c1d501c2075a370ccdf19e51b6e5f4868f17d50cbe6a7832f1aa11b164df85d10d1e1592361c08f01e11b060fe826a897f092c10e41479a9e12fc6a8413d828e04f42b746bb8f1e164a35bc1e103c6065235ac1050a651abe4018a7310091a2628289070cb91a1e2e78196845f1be411746859a4e34ba341c043035d) (ReplayFast.packedGroup 6 0x4345b1441d877e0a541d9852104c61074124498d8f2220343f5498b96c6044608781108e7b13d439e44e59b96373422d84130822139230dc25301e102364e588eb0c3607a40464797811e094c3cb498588220f2239fc73f1b5236b2457c377115d0a3e0608377051d08a60268228823304642cd498385220c4222bc8fd08ad25ee679896a865b0ddc4b443299a9e3544194832d13a925e607485ba852f33ac27a829692ef14b4484497598b6221a4b9c69b0ea615e24b8cbf3123525ae684891e8ab315642a0496981160c42491c8a11245257649f8dcc92af1f3c6ac895692b714b43d64959803e3062112c09306220a4411249578f7a215a4aac01f09cd254e1bb80bf051d253e2ed88fd08cd1b063608295129b148420e49479a12247c69749458836257a337cd470cde20da39ecd3b185e216c62d88870ede30ac62085f319ee315c686823109ae337c2fb829799e60a5a18dc0050359025e62b823080730c6c01c8096890313a439e411182222752145c08f0a4d09be145826e850712041414943816e022c07846658cca178a49fc41108260662491c2cb124524f628187e6926f02ac28548b99a62350c2f588b91ab1029e04387c0805f0124053802e89a7090c07a42e189a60b82499c5d10b2d24be0478796925b25bc4b689d6925718cc0cb45bd8a3616f244cc78f0efd1f8643f85708c5f0dbc44c43c59396259c3f0435d8c5e066a1a8c35d06a109061e483c5090e0902494c0bf1211249e4e180bf0cd91c3638689d6903f1ac440f459f8122196a08cc1190b3d2496453834690eb08cc236481f8abe207a3c2c3bf0a4221d2195cd4f065635420a3cd4f1aa20cbc3c281469247197428184549243069c0cd46ad86ee0d1209ec29d027a066a355c8a102e9010635586ad02e9007600e8040920325dc4eb48f782261662246c8f311f2275a11dc23b043911e64e58479091a11d245cc45d1a491b7e014857e8dbb1b7c36e857c90eb0ecc20e86c08b8b36e46df85c48bbb177420e404f809a013a42bc90110e920de4808d1510ad082668a89010411151e48085468e7f240439f42979a2a240414b474d91ee22e43a64601920218022f1c9010bc516f668a85bc836322e447b81b08bef34542fb443d9a2a10f2276c8b911ee13b222cc8b911ee1162003cd1511ee22e441b8006890322e447b848084bb22e447b825c838322e40e040e19172038200fc8f7003d09b647b88b904d9179647b85e4801723dc0058c0d18410ece48083b2883b240420e491f9a2a347a48ec8f71815246e47b8c0889af3454690448f939611e4247847485c3135c170836c808301040154919939611d450d846e922f166c060834492270de41a2490f868e28041a746618df21982486c1131009214e06080bf0af11fe63678597090e214a120c5d30d95041e12081070ff104be097811e921714b41a2490986ee0d12050c3c101420f1204fc9c7139611e423a809f07911cf648085df0e79241e254879a89e313c41184025804a00b423d45c38b8633aa480c901139238644c48e1a920338642558e1a8a0330c428046bf901a204c165854f038b23fc34341c38386071407446878b3e291c2d1415b81820de41a2415582b60552295c6bf0a56166c08c838689f713ec34348ff8d960e1c36744d5938a1e4426a48f797fe1a8c60048ef939611fc23748eb93961284456c9cb115a11b2474c10d01e5239e016819891cb129c00448e38a4a108a470c7a11b85234e17382f68a1b143414145098a1226fa462c31913ea0c6a461c3990c5523061ce852c917f229c1a747d18fa222e659480c1165522de3b78cf689ab2714450855509a922d638c83c8916711fc1cc83af143611d2458c35b115f02ac1a548ad946e11c2451c6a50d4e065a3e8cb5301c11f363e687d10b3522661aa8348912b271c0cc827705d9224619280870b75223e1188c4118ad223602281988a6f14dc29d488b83ae1ef243ec2e70b720c5c04381988cfb147433e403f85ea00fc17e4237938a155443e4231906e08c2104c8370bce30c41048c450bde316c2fa8237087a1dbc2fc8cf708c234343058d210e2a178a141c8370505221e41b82368bdb20dc2f64885906e0822440c9c708fe0e4c1e4487d938a259c262453794d214da43cc6cf0d961664089838690eb10ec2a38da91b591e562aa87948433270c122821890e3023c123486d827e0fd201cc31b00720c420c0c719030221ae28389be90c7272c4b388250a7d217e15f8453084921762898d3a90b71464622466b85961154282865c887310e41cf83c08443270c11089f90cd51a5e5f4869717d5206667f88191a01215e41b8db904be310462b823119be33cc6848d1f1a5e350c6ac87bd0876370c30884e70a1a0a0c28d85bd0b7e09fc6d78dbf1baa13a41df83b30d82107429082950b8b37446d485c49067372c6e688fd106521562ca8a490ac9214e2e983c090a3153435686ca909f00140cd406980d20f223cdc9c9027e1e6a426c6ab0d5a065a263ccff098e3402424c5e10ad5210e243847f0a7920f64e0824502d60baa41dc5af0a06166241cc5a70b5a116a41bcc650ec2318a0efc1df17aa2f72419cdcb08ae3732418c5830c71208608d819a850f0a1c137481f8a96101240bc9d70dfa25b4367480b87060d3a3e1c383017e0d12111c16b0445)))) (q (q (ReplayFast.packedGroup 6 0x28dc3f343f786b20d4c1fb47d9870602ac1a545318fb60b2c3ec813684073544197820285bf1adc29842db85b60b7c1e44a4d937e173c1f84075938a0d6c03a82f49497291c3f44a458a9e1472521c5d306d129060da802703b928fe21a83990c3d1e164e5897f0f0928f6339869b0c4d28ee6e98dc30f421f3c503c45d1ab9108e38c84228b6f16dc2d1859d0aae229c17a45c7847e092c4e186b304c10b8e03182e301f6066218ac2910f520c5204bc35d012d10764a6841d0b8e281c14a4a398ea21e0a451c9c90332132c4514a37826e0b2a51ac13f04a608024f2c04d0ffd03f607e89e48f470a443d183109467270c3a587630af110766dc8daf1b7e17146ea841c946319240aa819a90371b3c40d867c8f3b27143ce82f6945f305c618885a9447014c01e82f6874f03041a2435d8fa2081c5ee8971183209b41ae428d93920a341d388b28d4f13a451141338d4e1012094c129026615c2516c44d074a10a23eacceb0f021f52515c37702f60d0404587c08fbf204c3ef4a298256189a053c0fd014d12362468dca8c37022430d4a27873e0e6429f42979a760a5a25bc8a1096d0bbe22682ee944b0e4422684288a8304ac2a045bd99ae16f22a8c5511429288e2ef85dd03f9156e2ad84048deb2fa45f589c10dea071a510c09101e11d064e586b30e81018603080670ef9287e1738792943b0c5c1c187fe9433073c26647d7855a1f5a07ac4cb07ee010c121810b01e9056e15f815a942f0ddc1a544819b7612044e44a159142141c2cc41679142141c50a878f02cd28562c087590c6a12940a4856282cf059c3f2406980d20f02479c8f303712126166884894231744135433584960cd24ffc23f13fd1d960e58702875b004400983ac8eb7096400443ad875a1d922b0c75b0ac1283e36d86970335244e12985288e1f0afc38789130ca11c3e15f870e941b259c1554a0b8e3210aa2b2c5d10aca055c2cb49bd8ba226f2504c5e1100501de09d861300ee06ca260c9cb0d52259c260489f8eb2227a3f7c9cb0d661fba3ccc9c9027e1e624b1c16b0859227e2528576838f071c0cc4561913e15823f9c9cb0d521fca2b0c99312c61582503c3cd1b9d0bae12982ea8def27246dd83cd0ded1f5e2c389d68d4b1a943eb4a0582da217a501c719085515ce15582a90ae518de0b78636884f1c64213406580ca01ac3be49ff828207721e3c56b0ba60f1a371c6e3177d0dfe025825306fd27f63b18538925f376c27448a3826a1e62375c6eb14d61bb23bfc751114615da371c22b0dc61af22eac2cd0efd172e2ea85ca86ff0dfc497476588a61d9431b8420934f269c6e549ad82de05a40ca852d1359242e1bc890a8c6f05a40ca4535917618da260c53514fa13024fccc41110d27de5a980e08817162c52e840a936b1dbc4da47d599ee1f524fac24b12851f5669d87d489fb160c27e49f38122189a1b7c35506de0d2a4f8c5030b3927be60b873c93db343426b49eb8a3214324f4c4ed0a3214323eaccd709ea337c68684d7052d1cf66758c2319ae1cf215dc3990fa902c637480b10de109be15d826e8b7b33ac27a85bc8cdf33ac27a85f519ee343426b85f908c219ba058c13101610d4615a835093cf0d541b8834a91c705ec4944667982e199a3c2c6b30a7d15ee6d68dc31b7e1bfc3c2444386b605fe1bb80ab069502c62bd817f0886066a057c50b056a02bc05888e284c7022c2dd4237914208da124c2630491279604380f893c702443e049e18c1634bc2f18d490f5511b635186a908d91fe62aa87530ff1277e2438967123127763e584228cdf246c337498b93162d923f0c5530fc1256e161895b02f5276e6ac828493b31e0467b49d39ab60a12037c1e900dd27462aa875302a5273e0cb85d30ad51bce52986f2934315444d049cd96ca12e45b149bd8d3619842cb426b8d36198436a41fd83fa09aa2a5c54b098926ee333809689fb228427e878c937328ec23749b781c2082a4daccf71367343448d491f86ae243a40cc0890ad90cd611983348f5f1274236451b92d6247c40c851b0f5e14324d8cd491ab9266e02184ca93130ddc4b9c08f0f81149e2968526910b13ac27a896a8ae729442b9481f8b02207a240c43b138e370c1e68dd30c2212022f6c373068909a62f682688bef221413445ef8bda17ba1d9c8850bdd098e1d9826283fb0ecc0fe44d789ae17da48ec4d71a69246e26b8d3283bf077c48e488798ba221a35ecbf5123512ae2558989139114ae35e852a92af266c4e549138182244a483c973138522ce48389c88ec322cc4e54181886a0602331c0c50192198a11ac76104690cc619889c88c27184c4e048b99172075a40ec5fb08c234bc6a48d5d0b82255a269c43109a6275240dc81d103619ca0dbc431036d26be0448194891b12346e649ad811203c24d5c55f0cb526a611f826092bb25746e549a791e6373238acc4d012d13c662084f08463182c68685e309ae1c520d8c1b10461269645480288d3b178434e86ec8e1b11fc23744d1986e30e4268870c934705642c846658c1619921d1c3a31231268643f8572933b007c12f499b909a218a4cbc105037d1e166e784e9052a1e1220ec4e90839247e685891e93230a943e046018f4218021aec5191881010614e804102a60d724c7c0910b750d361ab834c8d830ecc360452196ca) (q (ReplayFast.packedGroup 6 0x18c19f894280c70ddc1a54047816e037c07280e3138a0e444e0844d009a0ad43e58aad151e10bc21987e70fd2229c1f28751099a100411f834b08f6011c031837106f6072c0cc89d500e60bca03bc9c707221f2c15f82b50596270416e804d058605ec31b8613047e01dc071850f01ca037c318824b151e270c32e89bf138a0b6c3a8840080ef1f2c15f82b513820b0c31b89c707220b2c46684f7024229d45568a8f137e01dc351809d138a1a844774077938e04843e582b513820b0c31b8391151e0b2c03b8a4a85b71a8c35988ee813b1a8c16586890cd6066c538857f106a1c8c42687ae80ef26fc28382bf0f960b2c16e804d02f6184c35882b50f960afc4e082c30c6e271c1c88121151e0b2c3f388a70cba27141f28aad0866113416e804d02f604ec0d9809d11b601dc30981a5119e23341d482db032e0f3c0af8003022a0c441de43a9938a10cc11f86e903e209541d480e907760bf2358c9c30e150ef64df803f0ea2132c2b385d307850c46243847f087d0b6e048855f06ee049612c897882431f2c15f82b505960b74026817b0c2608fc4e0844d058618dc03b81a5138e0e44467863110121c2c07782910f4a1ea446f89c3032e244c12c83770d621ba40488121024a121c16d871914490b6e32e83bd0fd2271445383e506220bd417e849307aa0c7c38182da824b1f2c15f82cb05ba0134309870b1386202446f87a90f4a0a444e388cf024e04922b4ca610ad1233e46c88dd10110be617c82f7114e0f943f541258f960afc1bb82cb05ba18c428789c1089a233402681a50752244c30981970d4608fc38586e913860244092843f093a0c42466c8d511a2202227bc8cf119a2022216c2b50859076627b81d893370b0c1ca471f80ca01841e145a18e3e16823f9c37701ed1c4606e87108e03272c41287f285f72094237405380a600f417d456f890e15ba2f9ca2f12e90fce1fd83fd054a0ddc0df87011335094630a8250807300e41f9420394a2080a2f8c5f10be6170c67b4ac9893a21f254bcc0f145d0af622982bc943f1f44105477581b606fa38ac00f0026199a1f6c2c3058a199a081c2a502060a241f6401b938204fc3ba40178036005c50f89c48ccf08cc38a86150ccd221e4ba8887152e3132384c44f0ced119e3b58672836b290438481b482b305340ac84668a370ddc43842a19396185415044eb89d6146a552cc2f188925ee67584f512f5146e552851a92431a5c4904ac78aaa1692562c45d13892b0e25584a10a7914ee29d89ca955f1d4c557412f825e26fa560c11710112afe22582bf08412af64df85070acd2aee35486d095731a3c4df4ab7809a113c0ee4ab593820b9c520804308a2070c0d74ab391761e943314ab1864e1f5a557c54f0d0d2ab622784289557153c0cd48e9808623a2554c11d03351c3638689ca954f11fc159401f8e9a007c2b1c7bb06371b6c18d86f4890315242cd433788fe128423b42f3938a120c19b82f284df09d413743dd93921e941ee83ce880f26fc3038a4c825f141c2b14123824604ba201c7cf0f7a0a4c24041038206100c2038430930b094c09f81ae8cef19dc2104277938e09dc4c24aa58b8625aa551c391085129865308566954327040b7804905d50ace24e82b282631bc409886e8953f05ac42f40c78166031c3284a9d82760cc254dc0bf041d239e292862a80d701ac47348778aba21fc43b42bd857a10822c8c9c9130e1ea42c849218db6248437a4a99846611da205c40b13912a5e0f28667981e199a54ac3df0006080a549c37706992a464b385550d9d2a3e38c844f08512a3616183a69517271c13b83fb04812a2632b82ca8b7312742dc4a8785ce098a00ec2c500391ec64e58233075d15b604587b080ff01cc03f856c950b27241c8844d0dce12ec45182a51507010c0df4963856a258a540c7cb092129fe1c0852294fb03041bb834494f7111422889d494d3122c257424786e20d2c04d82468bdb0afc2f6471793920e4438b44f989f2076628781d8947729140cd47f79a5e178e6a485ff08c2182c51d85e28d231a44299453b92fa1fdc534853a94ef1ef4539c45d1ab126e6304863288e3272c4dc847094db20e42464a6b889a0e942144a678e1e26fa532c5490d0d1d164e0844d0e89292e52587ec918b0a443d488c494c703041bb834a86eb0dd4004484985ce09dc17b43c593961db41e246398f9218e240ac5070eb216923edc399138d0b261c182c906c515ce1ab87da878f077c0f78bbe859f2054167435d8c0e0f1a12ec573138906c60d8825d06b902b60568848812f097404b45658aca26fa03bc0771381047608e89be82cf059c4df489f913e270a2eac0c50ba926ae3e5834487c70f8c4e442eb85d62702489c9131381268641389aa913326844e247e18fc227123d7c7af139508de11b89c49047208c44c443f887e272a379c6f30de1288611f8a208ac324142b04535905214d240fc827103d0df6453837c8407080c6a747f78fee272a52fc2b5123d297600b80150de9296e00d80190de918064e38da90c01156e129855a94b3272425484ba9473173c51c4945855a25122adc08f0f61150e2a1855a91cb23940744a57873618aa0dcc9110371294e31b84908eff1dfc4e14a5183520f7a527c7cb084528de4e186350efd1f6e4df8751114e0d6c5268507094a) (ReplayFast.packedGroup 6 0x4bc17b8557031605a420c89bf14560f0428385d300d5062e00f84a5050e27144e3847f018225fc35983330b06295414789090b020b340ad8a6300ca176c09782f70aae1e9445387cb0416057c3c582e50e3226fc283838d0b321f9c0c58813059629a409585a70c4e1dac39582ad12bd0b962ab89c708fe0e643e583c1155a174c4df86d30a0e0ac4330890d0b31082e4e3847f07321e943e585931276063c1e085d30d9104be45383e5156624ec097418f8e3221ac1dc412f8f9626fc522810b859619e2032c287138a271c23f839906661e944e08a63114e030448487cb06ee0a3c2c08583059a2954359897f025e0f9455982e504c624ec085818f155a2a3c032858d0771063e2be88ed056616ec1ff808b148a05540bd82cb00ae063c1b4412f938a271c23f83990f4a298c45380c112121f2c1478a5505ee155c03283c10602174c0b489bf1456141c0bb806a82170b0c1bb81690c6e256c0458469062d01ae36985990b6229a2032ca550e3226fc28387e70b32204c20f86f10dda1c9409587b4803f0a1c4e289c708fe0e6425287a51382298c1a983590182242416183770b02160c166897f06460c8419282d305ae007c234849b060e1eb44ad81c30f8218dc1d4837106021c0c08583bb0ef9007e14389c50666298c169832506420c8c4e3847f0732056c25287a513820d4c1ac88a7018224243e58377051e16042c182cd1aca295469386b312fe007c1c5830b0e621f041d48065064a0c840a085db06e201ac0b884190ba626fc09780690a0e06642ca8003021a2aac25e406580ca0b0c31b841900d20664001856d047e1812032c3010e3226fc283838d0fce204c40786050ed61d8c39582ad0ee5007e66b89c708fe0b141cc82c315323134261851918462cfc3e8820703be303c60d8c2f188a25d43b7800b0bd20ecc1698325064636a43d2835306b2229c1bb82cd16a6117469d806517aa1b8c60b835d002225a451583a906e2376c20c89bf177e0f2410583d7003e19ba1aec141058605ec31b8057078210541ae4065938e130c6078325064211fc1cc82c306ee0b3422e86b3077a024404586e902f618dc11f805700b60f0c0328ab4877b271c23f82c507320b0c54c8c4d0f960ef411f81db033201a420c84150e3d0ef659f87d10dc6305c5ea84f519d6335c28c8c23040e077c60d8c2f188a25d43b78cf71a1a246c69d8d471aba1f3c6d4800b0bd20ecc2fa843d0bf611845a981310de218fc1658ddb137e2efc283820b14d21f9c00f80030e320bb441b43bb825a0662180c9c7155a0c021d4c9c7089e113420a8a7b0b160f24085893e86e305041ae406b87820f0c20c841500d61df21aec77d06ba09640e1435d82821c7c55a4333850e27140608326865b29ec3818428864f0ddc3ab430191da15f41ff83c8802f27044e389c5002e1e4c191831f060211dc02b805b07820f0c2198065156a0c6612182590e0501963d280648603271c180849b060e1f0408082a50e0601a2032c06508260ff4227840a85e7114400442e394f61c0c21442db8b6216ac33d42a18b8217aa148c6db0d2e19ea143c287117a178440189be850f14d4252427186b622ba0e7c9c1039e2704129868284c703241c585d4843b13342e98719078106ce69d81d6831f1c6421a87ec82f321d44e541379a4e27142e08a7282432b043ff40df8aa61bec43f857481870e441618271050d027628381368133113455140778322063c078405580aa05e2039c9cb0f2a0f12009c013001e00444e584c9054101b61c2864a80c722843ef40478f960afc03b806d00ee068c3e582bf0596233416e8073008e01dc0d187cb057e0ad416588cd09ee0b7446d8a7500c6143c4df88a10cf21e3c401819680e718c4404850f0f4a237c0cb8803137d01b64e189c105960b74026837713e9018e0cd87910afe0aa4449837704c5011e4e289c70722011c35186a111dd011e03b89c7059601b403b87cb057e0b2c4e082dd009a011c05b83770c35011e03b8011138a271c1c887cb057e0ad44e082cb05ba013402380c302d6018c28780e501be18c41258aad151e2adc23d87e70fd20f644df88a707ca0d2c3a8837106f6180c26684830ec9011e15f87cb138e0e4403b89c5008e018c20c89c1137e05b40398a7511b60b2c46788cd09ee0b740268099016e068c1c88377128608fc12182590dd221bc188809d07ee0d2a04ec35d032e198c1e440998346022c1bb85bb013a0f5c1ea832c80db27044e1816b0022030c4e28391089a1f2c15f82dd009a092c493821d006200cc03684630cea026419f837b07a210a4028870306660b8a033c06706d1027619382cb024203bc08a809d06d104860cd857f06d21e2c4e7409d937e174c3a8859480e7068c16588cd10120a443d287a911be0cb40cb83d5148615aa031c9bf0f960afc16582dd00c6066c08a80ef000601dc4e281a3138e0e4446789c1089a23340268073138a068c1c882b50f962a3c3f387e9114e0f94504819702be0c441de407390120a443d287a911be065c31a832d0ad6022c1bb84a307ce0f542e9831903660da421981c280c701dc4e383910f960afc15a82cb119a034c31888db151e26fc52581a30f16200c0cb404780ee271c3e582bf05960b74287819b0c6226fc15f87cb05ba001407189c1009a011c316823f016e))) (q (ReplayFast.packedGroup 6 0x15c23b89bf09360c3c18485070f820bf42db8359022101fe1bb89c7081e25fc29a89c50f8e22ec3d28001016a03240ca82e5011601fc3e0803105ea0bdc1a98359064a0ea41b8418b9382271c1cc818704ca14d44e2800108fe22ec3d2897f155a162c5ea87c700c21cc455983c9031606b428c81b1002e15a20d8cda9138a117469d8d2709ea33ac5a984c307b21a7c27385e719ae271c1cc828b08fe02ec2f785f5087a17e46118c0f182e30ac4fc88b71366351c6ae826704ee2cfc6dc8cd7137e2efc49082830362376c67085bd110a22e42df828504fa1e846d68dc30dfe184427483bf03fa253414a85c51aca09fa1e1c9bf0a0e16dc3e3814b0e321f741e0809d0ba612bc08d83c486d300044e0818704ca018455989c70a6a271423f8075032a271c4e2847f073222ec00b414b8a0e1f1c01088a706ee0d2a097c0b5018a0f4c0a5847280430274010407f86ee06544ad808b00fe155c3e084570b561a1a030c535138a271c00080b501920e2c4a5815f12a224241bb82c506960a1c4538353031e04bc1bb89c707321134553849d11220024119821101ea270c3a98369003e188c2bc8061047e290443e412f86c2007c311812e86c3270c119866c825f271c0af83770696229c0c78399155a1d4c45d897f0f4a0f8c2c589c70a6a27140af83770696229c0c787c70fbe254449d847f07320d841bb834b12122544097436187820f242e984dd14610a2e1bb833705161852132c9c11186271a0c5c5db11fa23b20c3c9c71382230c05f80ab000214b45a989bf1382271c32481691386007c6ed850709ea14d46938ceb19ae313461185190986303c0ef8aa512ea22dc4d983d90bd20ecc2fa843d0ea627143598da9016a03245df8207182e26ec66f8cf312d634bc6a48a070bfe099c132838b129624ec69d81b31aca15dc522845d050a1ef45ea87a11b5a26dc6e28611031609fc2df85bd0a1a25545f586db0d2e061a132c50713861d4c4e38535138a11fc3e386b3003e0e6445d87a50cc61cc42db81430f0e0d8452289951326174c2e8819b07821afc08985af0b5a1c6440287e71222163c28a41878c320f3a0a1c7c70f4a22ec2c986630a0e270c3a989c70a6a271423f86b3003e0e6449a896512c215e42bb874f0ed60db40c387dd0cd2050c48885d30c2e0f0a0a1c5070fba19a42c785670a2e1b4c34a8143079d061e3e388bb071a1f9c4a28a8f030e09921e1c8f30785192629a89c50732079c19b4361937e141c35483e71576192436585570b1e0bd41b0834107111316453835709891c8e37a89588e3f1dac483471188fe2a62150c2a1026d12fe4e180a9097d093e253824e8e0b1134436470382e22702374cd3b1171112e15f844b08551b8e4e5882d0ebd1b264db89548b8726cc2fb854b8b8633ca206c2bf017e0dcc1a2431d938a20ac2a54205840a103418e45a599ae16944d98885103907960f287b28d7b05ec248401b82da006a35cc0ff15051ac64fa89a91285081e10386bd17aa287a355c519111d1a7e5df80588d0710ec39f89c68a770e2c29d441b855a106c29e466f977e0be2325c5490b02166a30dc2530ee1181e607851913dd070e4e081c30ef90fa631b80b70689084609d83e912d20652025c04b0421134e1aa84d28c0b1d9c31e803b0331180e61589f88c031aac4e2405980b21af45ea89b68bcb08ac5df44f78bca13da1dec157077917de687891a8be7343c48e44d79a1e135a2f8cd0d123917ae3c085f08bab1e0467c45a78ede17c22d2c76f19f10f1e1e38c1c80170f1c00541df83be306a273c1df18390f660ef800a84bf1d3412f42f98e9a139a115c74d1831081e3e8822a81c31f44103405981c208aa02ac79d05f1013e05f83d88047067c011805900aa013a128c2511395118e23189c280130e04004418f886a063a2c6c6b9147115fe4a789c88abb26144e0424f849e29fa131c0b504c514de29b89ca81bf157406f401d817a0072164c44f059115d634f89a08ad7033c38844638b061e2220fcc4d078e308c20f89f70bee1b8c231456980ea06522a9c3770f2d1446417875489f71db43c244f78bce17cc2fb446388c625d2261c0e1040d02ee6118519154902b634d80bb0c0e173c05644bd87161d7a231cc1d185e216a22cc525138d107e611800b0a3217a220ec569137d0ffe38789be87cf15543c141cd839a1e544df432d8e260cb21ecc0c1095907364df8951129620ac41483d90eda20ac33f81a1105207342528377151a08cc49389c087b3270c31a889e83b311644f541cd937e13fc4a88a7911420f640e6898d0eba2a442aa85a502a61b2c0a188ff124618740ec43d9937e20a44158a7912a222843ae85550c9e13ec36543d79b5217ec23087b90c010f1642a89be877b285424588208673113c2268338877721ac301435d81de23da199c6430e090c2e2278a8f14060b0c31b4307937e1d442e8859702ae1652172c1a3059a1ea40cb838b1046198c03a42598ec628f2004c25909360022143c3590695082e3dd85210a2206b20c5c9c71b5236b437f84e9077e1074124406b914e0d2a032c06911a5007e2c08583059a007c2f08803137d007e0608909058a0b0c14389c5003e128430a84c3138d007e19984a513820a1c4e28a63114e030448487cb051e295435989c7073211fc00f80650bb6) (q (ReplayFast.packedGroup 6 0x120c30241858a0e1a04211809d03fe0614010427f8ca203340558a1684fb113421240c39396141c11f837712861d4c06085830b021c940df803706861d8c3b580c3138a1d5c00b827d072a18dc04c847b05de06043628aa884fb272416680ad12fe01ec252853d02be05944b089650cf2240c40789d681870ddc06083430b02160c4e585070ea6155418c89c9089a0e44373814b084e18dc0618199054a043450a414b86262934252402f8056141c026823f06ee250c3a9890909e60e9c4948681017a07fc1c285770b360274264827f0712152438487e50c6a05841ee402b937e00bc4a9802b138e1d4c026823f08c60c0419183850aee381462682b516a61a7c1e38377128609f44e48db902960ddc4a186c3017a1494315414b883e02ec3b1876b12ea36a41988549064a14444e28d3b152602f405585070d0e11642cd82af031233ac4e2845d1a4e2d4c6ed8d65051626ec2f589d9087a17e423084f5114a26cc246814a86630ad41bb8319138a0d5c1a7402f9396230c4e3402b809a08fc1bb89430e5600ac47389c680570ad41bb802f017a05bc015834d069214244e288a70c9d0c9641584c086470ad41bb8943018216041a689c5063227244e3831f886a0264139863686330b3429743019186271a172c9c51a4e1fda15cc115137e18d4270427d886a0e44226827d0ef50ace0a8802084eb271422e85fb08fe349c2f184611a5e19944b587a119e61f3c66f8d5d0cce351c13a8d3b061204f2153c48d08b6153c2d4881485172efc02c828a850b0a14205429d856a0d5c2eb428b981e305a142c9c9009a113c3fd891113fe24042c4425b874a096a141c8f5033509fe30986bc81df044c077808284fb184c15342778b562aba132cd3b1a4e335c2d3843d0bf233ac45b89b31a8e35743e782930d061ef40d9896b19e6337c44780bf18990336066877483ff044c4f841fb939612741d2847483f303bc2d141b58ea604f439084870d9d06c6703801f1c09062e3b587631259009e013802d0881061e26781cd12bd05ce1cc89c682a720e43db85af0919052e3058d470f561a9a0a1c5131a76350a09ec2fd0f260bdc2ab88a70ea6166a09bca0d138904be4e4844d0e2d040e3dd86f481931d4c53240c5857e0eb2041c753158d01d623f891880e307ec0ff80f080af040c4e440178b56153c2cc400f802e00344e489c1001e0acc09e800d13920acc35189c1001e015c03a81ed006600c401a89bf13861d4c1f289c513920e9422686e7093a1f1c062808300220324453833f05a619e43ef87a30b7620344168593127201c451d40c98ece298c316823f0ad9020e1f289c501060b4c1bb834a818b141c50183670fc901d64e489c1000201d45294057801a003c4e289c10f8e0004062832506460c7c02b800d13922704000800f0f8e0acc06480e1001a27241d2849d138212ec4e28001001e1f1c06283250dea2f545ee897109ce117469382b309ea335c1e68dbb19d60b1419983ed0466303c61180bb19be313428c84f7110e33cc2fa88b709ae25ac2fb8d2f0bf635245038bbf143e255428685bd026e0a14149860b13920f346dd8d651b520fac09740c9937e1d740648367006a294a09ec78f13921f1c00088a1031e04f403188a10d4607b44e1875312ce155428f81530cf626fa09ec63714d504ee1bb899080eb27244e0844d074a18dc0bd813b14d60edc1984057938201d431b89c90566113424e83a514a605ec09d8057036a0c641e0412f9b522efc50f89550a1a16f409b87bd1b5a1bdc27783bf03fa25346ed8294819327244e0844d074a26fc50185070572054453e8020818b27144e482b30f260bdc17e85570062229c1ac8353018a1c640c78181137e141c3ae859b0fce03044098377122e113400483770eba1a8c1d2817b0cfa05dc02b827b0596069c07a40c58c6e0e9438d817b00ae0f02041c3d1114e1f1203fc17b14a501c64df85d10ea21be455d4017816a0314064848708fe125430040118e322892007c00f04f20f944e281cd002d003e0078a5f1389003e52f8435056a00344e483a5001e0ad400689c9074a1f4c000812f001a27241d2807f039a0044000852d0d661d4c1f384350ff21be42aa8967056a249414e813d00060904265808300e20a3c295412f8c6e2702007c9c3001e270203fc2b500021f4c03f89c3137e1d6423286a3058207e203fc1ed02e5018635483e6802f27144b382b50aaa1314487400f82d61c6a006c9bf04ca27040c3806115661f1c3d288bb0b26271c29a89c508fe0e64000800d02d618dc38189c300ea007c35986230a0e1d6449a83c302a21c641e085d3078a055c55d400d9382005c2268265030e018455988bb12fe271c29a89c508fe0e64000807f001a003c35e407f86c20da400f86b3144a1084283875d0e320ccc0a585b702a20f6c394872702861e1a00bc187002e0b14484401784ca27040c3806115661f1c3d288bb0b2625fc4e38535138a11fc1cc800106c2007c00b86370e0601d44df85070eb20f0c0a8857f1169005e0c38909000227040c38361003e099429a89c5002e1c644df85070eb204bc193814a802f00044e0818706c209940308ab30f4a22ec4bf89c70a6a271423f839907820f2455683010b161d4c0c589c7081e10240008361003e14d44e2847f073222ec1bb807f002e) (ReplayFast.packedGroup 6 0x56c316885e822f045c49e41ab84a61b0a009c69b002506264e582cd015a14ea089c113022e140c0908183070622c42db418387ca09e4525416f8ea6264c4b2844882ab227440787e68273229c1ad8020826f141c50080ab117e008202ac9bf0a0e1d4c3e5861f121e1c64453835b080e0152088c9c5104a04da087c9cb08fe0e8a079c58b029e15f2074c49906f61d6a069c959063608aa04dccdf013503364ac8563045500ee08981f880331b1c2ca401586ee006404380f3002a00ec3b340c39b7227246938ceb19e625ac172881d1b9637342de88fd11f606b44f440af874209ba04dc5d50b85025e203819680ff10d4057402b8a0e120451b401380260134015405b8c26266c2964055890219fa027c99b0c6d00ae4e387cb06ee1a044df8507047e250c3a9802b06ee0e9a015c04f138a0d1445880bd122e14942a4861f0e32101c33f40298006044c17381108027004c393872b009a08fc1bb89430ea626fc28389c7009e2714014816f0a4a0152014c3770026013411f802b0e5626fc02789c51162349c3a98da9138e2d4c01489cb1326381466b800b0d3e0f1c2f3872f189a0ecc0c689431bb6359442f8ceb09ea17d421e8763010627246dc82050a0225d445b89b300fe004c3978c4d17aa2d4c34f83c70ea600ac4e3804d047e1cac4df804f177e0ddc4e288b10052272c42f805b128602f42928083030a0814280897502f636e44e48d651c0a36a43b1851909ea33ac22e8d271326063466b8ddb00161b9430d81390a5209dc55b809b19ae002c34f83c70bce0ecc27a8ceb0bea2cfc6ed8753019e034c34b81130a1e07fc0d680c9113a025c19c848d0fa9026e3db82091a7608542c8893102aa066c4d2863080ff26ec66f8cf312d60b9403f848d113a07fa041c44d0c2605ec212405b86ee013411f804f138a22c44a18345021e05ec30989c8809f141c4508651010602ac4cb402f819a22ba014c9bf138e00ac28380130e5e3134393872b17aa2d4c34f83c7009a08fc1bb89431bb635943a98399005e02f40558b3f0ca22714027805510be03a401580130e5600bc05586511a4e335c5ea800b16a61a7c1e385e70e5e31341d9885f09ea33ac2fa843d009a08fc1bb8943138a013c4e4800d0ea602b44a58949126a264c3b185191b7211fc22e8b3f073206346ed8d65177e06146d4834101e2081431e8c23017626ec4ba8cdf13b2170c67985fb12d611846978d49140e1f3c3d08dc30c22016c0cb850f00fe374c27483bf03fa253414a8dcf1b7e36b43de81b305421ea42de850d0306203404d8029113a16d445480c283072d4c49084ed16c614840d681a90c0903a6703876108be0ebc61180bb110e349c27a8ceb19ae22dc4d9800b078e179c1d985f5087a36e44e489c508ba141c5df8da904ea372c6e6841111f623f449081ad012e27a466f85bd0b4901560b48a130c6e05ec505800100aa243a061c883035500a64e480290509026e5a98b6301e627a404386f480ff372c6e689a7054e23e4334405b8a92195436c81d480ab05442b9404f8c26266c03f402f8732141c026823f06ee250c484817b0c26272402a848f0135004e00989be805b01f41964013938e08fc0268377128600bc0bd8613139200ac15f84f5034a335c0058b530d3e0f1c2f38ddb1aca030c074804d16a61a7c015802f057e08fc1bb894302f60b1429280c309ea05a42838cd700160f1c2f38ddb1aca1464009804d047e0ddc4a1802f02f61dac3b18b530d3e00ac15f82c50a4a030c3098db9139213d4675850719ae002c1e385e71bb635943a9800d00aa02fc055804f189a19442a4851101920ecc4e28d270b3634ec0c485f508ba10f445285f9091a03c405d8975116e26cc6a38d5d0f9e0a4c3058da90f42370c6e984e9077e09244a682951b9e36fc6d687bd036625ac6798cdf1376303c60b40139c0e123c0098c0f184602ec60b85ef185627e404d80ab068219444e2845d08fe117c1d7826500b60c3c0d781dd01e600b420a81c90c0903a64e58e0504fe271422e88b1021e02fc6268463076614640b18183047e0ddc4a1817b0c2602fc231834104fe271416285250dca186c294813908a210540d780e9005a12140e486048307308c05d897504ca30ac6078c16821f141c1bb823f0ea601340df86c314420d2c45387630ed625fc2ce809d03fe0e340e885b5055a0084165819b120a19e401484b908ce060c2c3409b82d20ddc3a981bf0696229c066809b0f1a16744e2810f050e0ebc53d805b03b903c6321833680ab25fc3b587630a0e0ddc11f8753009a06fc3618a210696074445380cd0f1a16742cd809d03fe00841c689c50b6a155c165819b120a11fc233805500522ac2061c23f0c2627240d2850706ee35943a980c10b06160439684a5037e1b0c5108c4d083e0a2c1bb80c10d8603c401b81bf034a129430989c9036236e428383c71bb61d4c0078a6300d6033400b88331b52181c4c3830f03a2117c25780c313890a2e4e5807b0a6a25fc0af89c503a201ac3f588b104fb005c16540c38f1e018a017c9c70056013411f802f01860e1413e827f138a272c1bb89430ea60ddc1a288b1030a02f422c4205981e305a0b1c9cb0a76144416640e99392272c4bf844f088a03a4064804f02c601ea088c71d0b4503a64e2810f021a04440748497040a))))) (q (q (q (ReplayFast.packedGroup 6 0x11c041809107060062061c733138d00661218124802b2714005801300321a6c4c381f90cae00540608581003e297c061836706fa011a061c9c705960e9420b89bf07aa141c03f87e70cf21c641f28880802b0064009869b130e195c0fc89c50016005422683a50c5a10a455f84910e321f2c02387a90596292c4e388ab0ffa1c6434d875308fe044c4df819b0f160604452837d10a61614072863504521444168899f133100664e2869b0016127c00c801f082e271a00cc00b002611341d2862d08420ccc23f89c6802b18b412d400b801600544e3400b9396272400c800b0a6a129405689be805f272c4be8862802b26fc061851900322d4c26183d9184617a44618cd713920ddc0608909181e077c05d85ef0f96298c00583ff1bb61a6c6b281b1114215546dc80130ea60134283811702ee26346d480f901960d7401780fd0e1620cc34f801481f315540cd86610c4e024409580f901b6285208bc0131392030c34d81f9001600644c3865705960e64461858111421d4c283807f0fd619ec3c784a50b9e0ae2061c01901820134132407f8f961f1c33f861f0c6a173c38c83f08033271c00580c31396006434d89c900261c1c45080ef00fe036411889be80ff00644e480c313961a6c0098707001618b445080ef033626fc3c8837712ce22843288507015a01fc055898d0eae045a08fc3250631045e18e867e8187271c1bb80190d36002c45080ef0aaa272400988c3137e2054061812b0c51030e34d88a10aaa194440a80ab020a26ac3e0867b01220f82016c24b017e06fa014c967104a216200cc00b009a154c32889be8017002c4e28a6306ae229c1bb80c10eae00a44e589c9009a09944bf86a900261c1c2c18581059a1d4c4df8507015a129433f803b022a1f7c1ae815f00f610fc39a8018802b3134303400b823e271c00a8b5309862efc02c84e7017626fc01489c90026030c6ed84f51c0a2cfc0168117017e02dc05e8c4d11ce2f544ba8d650015045e00989c9002a00b459f8b5309862efc02c84e7017626fc283851907b2308c2f480291396030c6758377138a376c27a8e051a4e013408b80e517aa26dc0668c2b13f209a42fa843d024e27244e580ad0d521c1c1bb84f51c0a1174125829d0e7200dc66b8163116e36a469d89b30bf2351c6ae82671aca0852093cc4d1aca138c005411f86ee22c44e2411786ee1d4c3548749080226544c98345053a19d421b834b0f96024445386270b3a0e3437e84b8802b271c69384f5018633ac5a984c30ea6004c01489cb0d5201341bb81ab17aa1a7c27389bf0f2e2cfc5df89b7019a14041ec85e7017e31344ba82690bea10f46b2861b04ee02f405b8253138a18b46ed8e051b722724473852519ae015445b818513660d0400a8c0f1066045c12f831b1339045e3558cdf19e625ac6d482e48187004c01489cb0d5206bc4e340b186e6019615f834480532714014828f19ae0304193837700d629f4026826518462d4c26183d90a3217a434d89ab1aca272400f81b109ea349c6dc80130ea6271c6d4847f02b62a34162839908be0ebc67587b10956313460783b303be17d405d843d12ea22dc4d98ddb00ca02c40618dcd08b6231c09840c385ca25ac6798cdf07da1a7a058c9c500520a3c4e4801f138e0ddc02680c104ca1a6c009845f095618fc193806b135616042c1803b137d01964e28003022e1f7c1ae871907ca155c032403b8d361d4c2838a09032e12bc534801713c6189a016c69b007500a64e3869b138a004c3a9804d06ee18b401480b108be25242bc824d005902c624d8029138e230c00989c503ce1a6c0d78ddb0c5a2d4c261837709ea27243a9804d137e2efc02c84e701763594458802d167e31342bc897512922f54703800b00771bec5148aae805327141bb875300261a6c4e3862d005222c44e4845f12fe06bc00688c3073226fc02a81850a0e0b0c16287110af2100449a894b132618d40d185490caa00ec2cd81c50d9e229c44e879f036a1b72014c9c711860e6400981e70d3618b41bb89c513921d4c02684ab093618fc458802d080207fc1bb89c7138a229c1a580b70d020b0c29682c50f9622744528a4716a61d4c0f3869b00260134316849b005a10045ea869f0af231344588b3f1aca12ac4618cd7035e376c27a89c9137e2efc10289bb19be06d4061811f028204b401480b0823f0e640068469126a18d4093811e8187349c66b8ceb0986139c05d8975116e26cc611851907b217a41d985f5087a36a44e389c508ba36e470383af001609d406181a704f107fe0ff8753137e0154283809d0b3612bc2a4863484f329744ae41278a92049a0dac9c70732004c0f3869b0c5a271423f89c9089e245448887f106162ab4339818308661bc41b881b4805b0e641bb80bf13ea24a421b834b050e05ec16182c506a607ac016833483cf079c4e3426f933a1aaa0f3c4a1138a27240098753009a0e643d981e50d46079c0f484010af218b422f82bb057a24d40068643137e108c31a85490cb226fc3a9826500aa04da132c377035508c6330819b0c4e153c0958814842b36e44e484c7106608c20fcc9870c7d077633986f2839305344d1400b936e01646938ceb19ae1464611800b0bd20ecc2fa843d1b52271c6dc89c9019a26ec66f809b19e625ac172845b10661a5c19780c2835f) (ReplayFast.packedGroup 6 0x160c16680c106ee1aa429a89c5112229f4531806b010605a402784191456022c00b85bb05a60b5417680030ab61c1c25740af815a1292039c08d002a160c2c082cd003e03044df80af056a2a4c03989c4815f26fc00a8507011a160c2c082cd003e03bc354897f015a01ec29e84a50cfe057c5318965114e1fac1c6818f101e02640b88261038a1dac20d4083872201fc28383770ea60264008818102a204740cd803b002e25ca00ac0ef036202344df80ef1aca313432889c5002a38140d580830ca227141bb8891167e2efc1038b5317aa02bc50f80d2815f19444e2845d1a76349c27a8cd719d603845df820709ce14044ba88b71366351c6ae83d90bce0ecc2fa843d0bf21f3c1498ddb013210cc01589bb19be25ec0eb87bd0876151c6d48dac8107266c1c883770d5205a4316804f0a5a08fc045856d068a0d2c2dd82e708320b4c16a806880570ddc226813f04ae023c0e185ba802b26fc32889c5011a03bc1c8849d035601540158995132624d44a5800d002a26e428386a90ea602b40cb8549080a15142cd80f903aa024444e82cb026e19ca015c08d0ca227140d5800d01de0e4402a80151372127422680e913360ddc35487530c7612c435d84ad0c4600ac05781a30a92032451688a7114a2274162808302ba10cc087834b0422145407681c3122207fa09bc91103cd03be07789c706ee0ad421a8a57026d04ae28387530aaa13f429a84b70b1a065a078c4a705e503be4e389c9137e03c470280ef138a1174693851919ae36e46b28b3f01c20f646268d3b16a606ac67584f51bb636a45df820709ce179c0d783b31b9637342fa88fb11fa104421e81ad124217e40e0812a835f08246078c168357114c15f80a5121605a42124137868a230430f412b938a11746938d6512b214044ba88b71366351c6ae87cf0526215c3de81d712d633cc66f8c0f04dd03c607889c6824b271422e8d271aca256428089750b4e10f42fc84610c1622dc4d98d471aba1f3c3d08dc31ba613a41df81fd129a0a546e78dbf1b5a1ef40eb896b19e6337c607826e81e302344e4801f021e03bc62689bf17aa335c59f80e107b206ac27385e70766376c4e480ad0732007c4e2845d1a4e002c6b28d3b16a62efc50f80cd0a0225d42d3843d0bf202bc15f80f1137606bc6a38d5d0f9e0a4c6d485070732272400f89c508ba349c66b800b1b721d4c69d87cb057e03c44dc8ceb001e26ec0cb84f519be06bc2a480c919e6351c2cd896b1aba229444e81d70f9e29b43de87a10c1615ea057c3770a0e0e643a98681015e166c007854900aa26e40cb410f932a1c7a077c08d139214d407784a5015a26fa077c651137d0236046810f13960e941bb82b5138e09cc1f480ee821f271c4e5808d06ee043c06089ab074e01ac53183a5093a11b43a981fb090e291439989c50aaa2744491871914d626fc0b48a150cf616c4515410f811a271c39989c50ca226fa046c69b138e272c46189bf06ee3594626810f018201ac1d38a8d0bda271c5a98b3f1bb60232087c9bf024a04ac4e389cb121202f405b84c906ee141c3408753122e152432889c51392043c22f84ab0c3e1c6403f81370c7e1c9c0a840af815e0314485412b938e19444e2845d1a76349c15f8ceb09ea313466b80e107b206ac27385e7076617d421e85f9139635941d7812707da376c66f809b19e6351c4b58d5d0f9e09d2092c9cb024a230c4e34125937e0ddc6b28b3f189a2d4c09280c100d60e9c54685ed1bb602344e34125937e118c3a985771bb6271c32889c508ba349c6268cd701c20f640d584e70bce0ecc1bb89cb1aca1d4c69d8a05075e33ac09384f50b4e22dc21e89b30bf2351c6ae87cf052604ac4b58cf319be0fb438a89090d0214b4000802a811b33ac66b80e107b206ac27385e7076613d42fa82c50f9614642838e071a76023461180bb181e25d460b88b7137627b466f825b19e625ac13587cf052604ac42b898d040a1ef40d688b90cde04920c2c6db0d2e0612135cd3b04d509d6149812a84d717241268d4684b734ec2fe85f91a8e1174692809a849b17c42a585f2848712741c9821101ea0fd2118cb650b622d8a031c8a100c60462114c08f06ee149a086c215064e229c2838020805b010c086802c842b0ddc3fa42058ea2033c06e89bc835f33ac4ec81ae829f20142c5857d029e14c20ffc3151439079e16e88050706260a09dc0ab027506fe4e48397153900960218025037d06de04581b6838b1d2c4fe41b586ee21f20d9cc390ad630da0d8c3910c5506be27a89b283572efc1034185909e1bd20bbc5191846256461584f1181e25520b1c955024905060fc8a2103a104c637487bc825b303c17c412b9c0e06cc3de8856824f139c54b8886824b14342de4117887a026c2fd846113c1044e2a680fd10f609aa07ec54d104e15c207cc0cf01ba2842077c44d086a10b2031c06301cb1e3c2524015802a155400580130ea60e9445080ef093a11b4316849114d62a040728643138e06044df81770461039624e88a1074a155415189c7030219f2061c9bf177e1b6c36440198a1a13aa00ac00b138a005400f8733138d005600589c5018627140058013002a01344e383a50d3618b455f800d09220b0c1628a6b093a1d4c0788711085e10cc4df8707071e15e44bf8635129624d437781a30caa)) (q (ReplayFast.packedGroup 6 0x142c1b789670d5205ac494817f11421f2c16182c5040a1b341af867b04660cd43448713044e29ec214405780821e542528650809710d44b14041938e010400180bf13960dbc0b5892902fe0b0c162835f066a05e4119822709360cb2020c9bf0096000c3a9869b040a1554020404b9396000c4e389c50e1a07ac0f688e28083272c4a98929042a1f2c16182c5114e141c50a823305b626342378a2b090e069403188fe8073021c08480f6804b09541ba4019872212a414483fb0e09005605583770202094c45789090fb603c41af80d10c860b0c03786370659000e00a80030156023c12987f301b605fa004ccd719d613d44da40038006271400a835b02fd000e00a801900463494626851918462d4c26183d90bd224dc66b83b3137e1c3c67584f50bea10f405583771bb635944b3804b089a271c1c88bbf00b2139c05d8975116e26cc0048e05004a000c0b48345115e036c5154003937e012c22689c70032000c21287cb002a24dc04c86890022002405583770046264c4ca89670ea21aa405680390eda07cc27f87e50cba210440d40398a6a02b44bf89670ea21aa429f80390a9a03e42b88507114212940a288148073235c29a897f12ce1d4435482cd0c6a13fc0a8865d05620b2c09486ec804b271c3a88d3b0dce0f5c0a3855501f100260258391002a00640558377014e24dc01189bf0e1e259c22686a9093a00240078909115e22841b789ab05860b141af80f5007202b400f821104860a2401281710c6e068c10286cd032e13e433d40258e1e003c3a8844d013200443be8689004a07344b380a30a9a010201cc35f0dce06fc02b8a2a804b065c31a84ff1432071c2664003802a24dc1bb80150156029c4df870f19d631345a984c317aa1a7c27380bb12ea335c45b841f0b4e13d44f680190ac21d4402585190d52271c1e680031c0a35940118d251366376c5df89b7004a25fc056811f0a5e0c9433f86090f1213fc07188d111ae2354464806b038a14e41c688050ed6203c158836d0dd61f5c44b898e804b36a469d8dbb07ae1cf419587228007012c1c88377002a02ac05389bf0032259c3a8844d0d52127445089ab004a1b9c5428039047e000c29c816d002208143668454807306641448038809700644e489bf015a005401189c50a6a0ddc27987cb009620ac3b68635009d012e4e480150032008c4e289bf06ee13cc3e588af015a14d405586a9094a012a028c9c90a6a1aa42aa84a51142205408287c10122136431a82cd0cfe013e00588308097002c06d89b90f82167c0cb40258d5225fc4b3818711761d4400f81cd0c761e243bf82cd0a9a196c2ac80f90db219ac30e86d4803300541a88019138a008c00a4019938e00940fd89cb08fa0e9423c8733137e1c3c2438751093a1a6c28f82050596113400a8019114205fc055837706aa24244d580a701ea0b0c335867b0cf21c64008800307ca05a431b82411456022c42284310b76024c03b833b07960cf414082ce804b00941a88014804b271c0258015004a0ddc279404b802a012c01189c48097313466b851918462efc0f783d90bd20ecc5a9805909ce02ec4ba85a70d3636e44e489bf1c0e005438789c719d613d445b89ed1aca012c6078c171376337c6d48ddb052d012e1bb80ab014e372c6e6895d1066104420986b90df604ec11f89f28057337c4bd40259396190c475402381560c9a00cc3810eb500564e380ef011a1aa43a98391137e00640d8850700562cfc07080ef072211345df820709ce26fc0d8850709ea335c6ed80150dce36ec1e68d6507b2313469d845d035633ac01180251a4e36a40258377112203841ec820709ce179c1d98b531a7616e456486f50a420704092404b9c0a14640d74023989a2cfc07789bf002a36ec22683910dce06ac0d88651004638146938ceb08ba03845df820709ce13d466b8ddb079a35941ec8d3b0a3236a40d7402b938a15544b384fd096e1944450860100fe1cd42e7898d043e0ef41e2402399d60ddc44881b119ae03841ec8bbf040e139c2f383b309ea376c1e68b531a7616e456486f50a4207046d48124803300544df80ef07220ddc226808d0d520064060802b056a10d4549877b138a171c387831f0132022c35880b90ada16ec0118051025d00ae00c8581137e023435484630ea6016c6268cd7167e03841ec80ef072211345df820709ce179c1d980190b02030400a86e7137e0ddc5a9808d0d5235944488a63114e0d641a9802b06ee22444cd844d07221b9c0748ac9121217b400780f500860b1431a81bf0d620652015ce0500560ddc2268171009e171c04586b10ada012c01187168057026438c818f080e12940b0815f0c8206d4290855b045602ec4ba8cd70b4e141c0128d27087a298c1ac845d1bb634ec01589bb01360f5a02dc9c50aaa259c45086a502e9009653188a706ee0b642dd808b009e026438c84070626129200cc0ef089a0e4400a86e7137e0ddc5a9808d0d52359459f80e107b2313469d86bb0c46376c04c8bd5177e10d42178433143e081c66b80cd09ce194428085e7138a349c4ba85ef08ba224401585a7184626ec21e851919be096c04d8d471aba00945648199036a381400284930946100c4c581d7025a0062012c04300b6009200ac9bf01de023400a807303621cac39a80af0b020e4403f87530a0e) (q (ReplayFast.packedGroup 6 0x36c51540ff9b52271c08b86ff09d203cc0fe8093877e183c08e83cd1b71021e3df84e91b5a1bfa03fc9c9089a0e4403f89c907220b0c162825080ff021c2154051938e2724226839100fe0142043c9c9089a0e444e584df076a246203fc6e7012501464e389c9072201fc0288c4c80ff110c4e389c9137e27143878bbf03de2d4c02c83910c56000c6ed8087104a259c3f08139138e27240018443138a26fc3878bbf03de2d4c02c83910c56376c043882512ce1f8407f871900fd03fe0b480ab138e27241c8861f02f60ddc04580a70f8203fc097819d033e250a09cc01100ff000c2aa881f00fe02e449141298c161f3c08088e10492374c094413788c21f3c096c60b11c204ae0808dd303fa04a627480f8824b211c4258678824726fc2b28a49060d047e21d8dc4823b1e8430641178f423712087cd491abd04366a385fc82170f642f4410987b2179a080ce050bb103f670285de81f338142ee40f79c0e176207ace070bbd03ce70385dc81e3229c1a540ef86ae04e2076c9fb09a503a60c9825881c712f44e540d78a76272a069c3a50665034634d81c4819b043c4e140c980b2033205cc75101f102c607e89c48147028c136405b8b06016a057c25f0147081c115408799d613d466b83d90a32308c2f483b30bea139c66b80bb12ea021a04dc1ed03d61af2049c08f14b204ea048cdd309d236b41df86f70d8102364c38140810f27246b2803b1376303c60b408386ee1f0203ec43d0bf500ae66b802a80f7272c4c0870080f31f2c4874075930e07e4544406f8d36077201fc03f0995015661185190c0501264548806808b29b42d48152808336a44e38e071a6235246ae87cf0f42151c6d687bd05421ccc692403b89ea33ac45b89ed1b76271c1e68da91c0e337c4bd824d05ca144c08b87331a49009603a89ca800700940018391138d000e4e38377137e0104012803b138a000c3ed89c9073e011429781a10f921cec29289b9009a27d2022c967015a13ea01dc9c7004626fc00180bf041a141c01d840d001600941ce839b0ea2010435489c9073e146c1148215011e0ddc35b88a7068a25fc4ad80170f96155c16b838d0b36166418b88c50e7616cc2d885b515860ab448a80f302f900ee4df8003017e08342838045001600941ce83990ea2010435489c9073e08541bb88a7068a1f2c515817b002e068c02487390e5e1cec31c87070b4216c401d4049939202b44bf86a90e8214f44b2896100921cb4252870702be042a024c507071a1d444e489b90b42065c25c87a502ca24540a74045817e02c2020c9cb004a0e644e3402d885e11142144025800602fc012802d000605ac28d8553009201ea012c02506ee0e9c00189c7017e00b402289bf008201bc0018025138e00b420689bf0b0202fc022858300820ad428d824506ee2a3413280490d6e088c03e8055011e0b34396873702d601ac1238a6301060d6411a82390532089424b82e280df04ac4e24025800601bc4e48025058a1932012c003138e00b403789c9051a01e4254879907f204fc223844d004a091405f86b704460dbc11640798006271c05f802d00de272422684a9027e111c3cc88b3051a09140b589bf0ca2141c4e2864d058a1adc111809908660ed41db813d05fe23941818079040101164e484a914b20a342ad851b04ca023c4518049008a1adc51a406f800602fc037802d02d6146c2a9804900f70ddc1a2817f0586035c16f407392ce14d4428819680df01ec02089c700de18ac0018993132a00b405f807280f7271432889be80e709144e3816b0a360994047821500aa0ddc0248247114e0d641a287cb058626fc35b8507044616841c6807d097206ec171406f80de271c016800303ca1d4c02086a9017e05ac2ad851b04ca08541bb804d0092229c1a287cb05861adc4bf80730d52130419284cf09fa0ada039c9bf1372141c2d0859b0212155c2a4895b059a048c4218849033101be4e28651137d0156228824e809f14644fc404b8e320fc2016c003005a1cdc39d89c700aa27244df816b089a012c00880bf009e27143a880410d52092c10a8377114e0d641a9806f1122141c20384a5077203d40b2816107ca18841dd402d938e013c4e289bf00aa272422686e71392266c001844d017e092c011821506ee229c1ac8353068a01bc448850701ea0b142d081bf032a00b45434055809e271400180bf064e0152037c4a30a4501564df8041015a013c4e286a9000602fc10680550e761cb400f85810b06129453e8a630e0e01ec03f82cd114e0cfc0af87df0075015602789c500aa26fc02789c50006271c05f850701620104056897f0ea205ac0378011151e002c4dc80730a92166c1be83b080e7065c16687a5029d01be10685070ea2000c08686a90e0e1ca40a8405b8c12136a02bca8b0331013e00189bf00b6014402089bf0006271c05f805b0a16259c354816b009e004432687cb040a1b3433588a7142d013e001804f0f962a6a027c9bf00b6000c02080bf00ae01bc39c8377009d01464e3816b1392113405f824b06ee0fcc05381bf150a124c25180990c9a10cc21781b702f5013e056896700a2013c27d406f86ee02b4028852e80b7000c02089c702d6016c4e4844d0096194428388a100221cdc0a5405b815a194429a84a480af000c4e380bf008217b400789bf00ae) (ReplayFast.packedGroup 6 0xaa445085550ca6066c06882fa82af249c4e040298aaa0aa401440c782d60042036c9bf018e05c403689c10006064c0ce89bf0ba21aa43a98181074a271c00780970c6a12941e2814d02ae200c49c8aba833b2724005801f001a061a0c9c0c700da05c44e08003137e064c0638171138206044df806d0006271c0078635154e02aa0c9c9c90016007c0068186831b18d40c588bd0b95062e31a8639032d061e28880ad023718d40cb867f1061025e4df84ad0c8e0e140918013002226e404b40ab937e1d4c4e281110aaa228427e8967142a05d408d80aa8303000c2c0851082fb229c10a4111938a22840884171924e2702068c48709a9031e4e383af138a22842aa8399018e1d4c4e080d10f961f1c30f871903010346063817d139205c44e383af0732034447580c481a305c4036817d13922704063800b138e0e6434d83af138a15543a980d10a3a121c2374181831e101c25287cc818b271445085550d36261c06281d082ff2a3c35740d18d3615543a982cb12461abc16e891512222a3c454870302d626fc06881bd102d05f64e3817987321eba06ec3af138a15543a9869b01ba033c33e848708e105c606380031381031e4e189bf138e0ebc4e280c70cda2702062c46f10de21942b740298f2200a2036c2bf13820314493815b0d3601b41d5897682cb22a44398a3c82bf170453b415d88ba26c20a9c45d0bf5053e3e5814b084205a429641238f961932061cbbf167e030c091409f9a4e34bc6b2809e82971f2c1a241378eb2141c1bb86810612245c09b83b8810f11742fd8086824b1d6453e8a6314560b6c50a8551059604920a3c9bf0a0e0aca0a2c9491282053a011cda9021a11846dc8d2f004501961bc8064811b077c08440239a8602344d88022826f0f942ab884b05ed01466d487cf11c211844e3813700a203544194141843a0f1209dc3790a5a0d1209cc9af03b503963ac89c51132039404e408d9b7227246a7832f0a261a140464091823a238404840879b52271c6dc87cf11c20a4c307810103fa03e427486ff1b5a27240438ac50f7d04d625c8870810f11843e788e10c1e04dc0808dcb1b9a07f420988fd01f2051c043412f8a420762095c009005634bc09041298a4208c41014123835a0be208fc48d008a22742ce40939b52271c6d6811f0dfe13a407c809303f9048622e809e8227272c4c08862820b272c4c0838b0a6d02c60588d2e820736ec4e489c71b520f3409640ff81f207f2058c9bb0055029e1bb80a680a3183c02881011b9637340fe8413016203e207bc227047503d64e181e10431008e3e788e10bf61efc2308dad0c1e36fc6ea802281e704d41fe83f481db02bc44740e9977e081a06fc955020619ba045c0f50115036e2de85c081971be449940a9802a270c054824b058e19b40f688e280e736a403940b1952a021a055c5cf0789028622e85fb1362099c094409f8bf626c409b408d9b52271c6a1810f0f9e03fc4708dad0c1e1efc07b8d5103fa222407988330479008e07b8022811703cc0fe40739b5a03fa011c08b03f90056011837f002a02ac1bb834480a3183c0954015937e1d4402880151396000c354897d013e218c45e808d0ba201ca046c08d00061f641af80ab06fa0ad400a89cb013e20944b387cb05860e0c354805112fa218c13887e1073e1ea401189c705960aac33586790a0a1a241f280b10ba6189405080cb04a602ac31b89ad0112013435a87c0819700b4547842901da2012058c0151396027c354875107cd01ce091860900e5027e13889c4811b000c0288015139625f43548023011a218c380882512ce0e7c4ca8993137e1d4413887e10f96154c02681f505c224cc165408d84e2271200ac9c70156008c4f38377002a25ca011c0ab00462422045c4e901e5008e4df87cb138e022c001802300f6230c02883ff0f521a6c3a881bd011a259c3b4800d003e15d432382cd0c6a1d8c3b584f9040a147c15482cb0cf6066c538889b0dbd02363a889c70116000c011807b073202ac34d812f011a0e0c102809f0a3e037c243810508ea0c3c3e0408d8006008c4e383ff025e022c03d88c3037a1d443e580510f520e644c3869b11420814090851f0cae21dc4b6883f0ec61dac09d402380462712045c08b01562422045c9bf0f96036c4e3808b10be02ac0288003130e1a6c3a880230196259c4ca89930a6a02b409c83770162033c2e8863f011a044c395804d125502c615a882512ce1f8434d8987144e02b429a87cb05960504454886110e602c40cb84ff0cba240c547867301d21abc4eb87d70a1e0a0a0a0c2b50f961ea445081208197008c3a882b50f96036c04580510006261c34d81451152032c0458003028a22ac3a882b50f96036c0558051130e1a6c433837d03a2027c28f8657107e25bc4b68140819722844398205013e032c37d851f0cae037c12e869d0e56062c2a0878f032e13fc1c6409f856a271c42f82cb0706272c1cc802d0f9602ac3ec837d06be19ac33c8719151e0f9421486af013e03b6228804d01d905164e389cb07321d4415a87cb01b60144001808b10be1ea44c3869b11420814090851f0cae21dc41f896f12da06340a0c76302770db433c41218cd619ec547812082731cd42ba863481b7008c4e2408b81561ab40b480ab02f6022c1bb834b01b61f02097c169115e)))) (q (q (ReplayFast.packedGroup 6 0x376c6dc8bd5177e287c28380e91b5235940908d2f005602144df8021007a27244e0800b0002272c0018511030e02d40c48995132620b445d878512c202b433f8507017e0ddc0be85a1071a04d2042cc4d027a0c844908959181e09ba040c121184634bc27684f1005501565f48beb0e86283c34c8669013900de4e489cd035a24441f14023967e2d4c06440218002272c01e89c1000626044df850701c203a4273810900ca13d467586a90ea6271c66b8391020a26544c98ddb004216042c1872b0e6a1cec01b8c4d0a020ecc4ba85f5116e27b402a89c1007a00842c081050e6a160c00089cb089a271c1c88003130226fc2838753027e2a8401189c501021ea405682cd094a0e2c188866302820eec0e783d5099602145118a348103270409f8257004203044e38391138a037453183ef131202041fb40558cae26ec02a8dbb0f5202b4166807503f2129433f838b0f0a198c398848712c205040cd8115096a22a416e405599ae019467588b719be00ac01e8581089a271c1c883cd137e000c00089cb0d5236a402988a112ce155408980b902ce02ac0088a0302d21f2c0924053849a271422e809e804700f42c080c1089a271c1c889bf000600044e586a90ea6259c2aa81130172059c0558011140605a416181950112206414d82c105e210e2010c9bf01c203a427380650ca2349c01180bb006e008402a8008804300f44e080030002272c2888037137e1944693806509ea33ac66b80e117aa03a42738109004602ec2f785f5087a308c4e281051bb6271c1e689810a3236a46b2815308c2014c4df8001139600f44e383910a0e1aa43a9872f0246031c1ed817d0041014e62689bb005634bc0ae81210f9e36ec08e80ad020219fc5a981fd027203e41668197071613a43988dd3022e36b40af85bd0a1a303c061403797aa2cfc5df8a1f137e2d4c0644023807a000408289c7004600dc07080e909ce303c517403792ea313409889bf0ca227044e3839102d6048c01b8099114e014a011c9c104a626fc3288d27138a00f4001800113961444082844d138e0e444c0850700ca13d46758753023e17d421e80230f5202b433f813102720b340cb838b0622198c1bb808f095216dc09e88e905ce0c1407941398ea618243198013071d04c64e08003139614444df80ad0cfe265422685070ea620f439c816b018e1d1c0268639099a055434c8693059a0e2c1568784823f038407484e7021209a46078a2e804736ec4df86511a4e019400489c1027e095c4e280011bb611344e38391079a2f545df8a1f01d236a46b281211a5e00ac1bb86e701ba00644cd83ef181e053c60b802302fa00da011cc4d04de2fa45f58a5d0dea072c0114105938e0e441e68001139600f44e0800313022f5459f8bbf143e26fc28380e101d2139c084806509ea33ac35487531b52359466b807b138a349c08f85810b062d4c0c480c91b7614042f785f5087a376c0828001007a2704001811f137e16042c18189018211344e383910dce037400c855b111a2622082c05500120484697802b137631343968123018e195c1ed840705961294082812f82c21fa208fc03d0002270400189c70722272c4df85070d5214443118097002220b43e386e302c21fbc0aa83b9149620440be80cd14660ab2029c9c71382113409f8777027e11341c883ef01ba1c5c1db8052817b141c3a98dcb1b9a011408f88fd11f62abc1658691033502de164842480cb270409789c5138e019442f80b7017a05a43bc40a5857e029409d412f8e1e26fa00ec01d027104660b18130822302fc1a240dd811e12a451a40718fc6193201bc9bf0eba270412280dc804f27241c88071006e009c45140dd937e141c4e0816b0e8a031c01085d11572159a062cb5314ba04ba058c7cf0526024a036c0c9016100f649389c080470fdc01e87668003271c00081570ea601b44e080030046044408c87a901ba002c06289491282007c0ac89bf0a0e17442ca85670e06293c5478144818b031447589c6818b27040ab802302220374005806d0002271c08c80030d3607e439580c5001e061c4df40c59382008c0888001138e055c00188ef0189053632889be81bb01b400089c702ae04644df814d093e17344e28651003e03720a6c0030d36261c0e881f90abe1cac00980dd001e063208cc85f057e114c38189bf140617441f841118046055c4e089c700021d4c03689c9022205e42268a6f1292003c0c089bf0a0e174431a81510b2a031c505814d0f960ba40cb84a51062004c2004111938e000442f844b0e0626fc2e8804a80470e644e3400182ae271c0b88023022200040078119138e055c3a981710046044455380d0823327244e0800b030e26fa088c06d138e055c011801f139205c42c08735154e02aa000c06d0046055c4e3817102b6144400089c081a32714088855511420462000c15b057e29bc1cc845310be0eb44df8a0b0c5a101c009813b0002062a011c9c711d6271c1d789c5033a271c1d78d2519ae308c59f80e10a32042c4e080e909ce02ec2f7806d02ae0e644e28a6709ea33ac2fa843d0d3622842aa81710ea60304395873b1aca31345a989750012008c4e383990f5d008e4e489870cae034411885030bca16644dd85b10056376c01188ad06ee064a0cec651137d064e0e987c082e3000c4e040d1938a) (q (ReplayFast.packedGroup 6 0x13f440f896702ea05240304017937e020427a8ceb19ae146459f80e11846042c4e08bd501d2139c05d85ef0bea022c4e58981007200043518bbf143e271c6d48017189a25d445b89ed004616046ed8b53019226ec66f802b049a00844ca89930e6a1cac32b8049139236e400587a9015a01d401e867f1b9a269c3578037100d0086045803900f6349c0104023810213d46758cd70a320384611810b13822f5407484e7017617bc2fa8017189a25d445b89ed0072272c0458da9138e2efc50f8d650a2205340668ddb1a4e00240a984610042264c01189bb005634bc0ae87cf00a6022c01c80811396359459f80e113822f5407484e70176005c6268975029a349c0048bbf143e03344e38da909ea33ac66b85191846042c2f785f5116e27b428887531bb600844c98023137600ac697815d0f9e054c23083cd024236ec056811d0cfe2d4c080813903fa0b340cb838b01f21e1439884e912c2374c02a81171b5a057c2de89e9035a01b44e64053820636e400580bd0241012604589cb1302000435186570072160c2c080811b52271c5df85070ea60f341c8803d1b761ea405682cd03f201d4252867f07161e1418886630e6225840a0819b022a012425a403d81022cfc50f803916a603244dd802b19ae337c1268ddb0182272c6b28c230ea60484698837700a616f4035814b0aaa28544b3829113d202e401e406d920623c4346881103710086626808b007202046b280010d462cfc2318189010a2d4c03640178072272c04580010d4627044e3850713021d4c00b85810b061cdc396873b0cae06244e480c70722101c0a88123094a038c165812e802f270404589cb130200e404080010d46005c4e08039138e1d4c06383910246008439c817d028d00864e080010d4600e404589cb138e0e4406385110a0e025c371816102fa0ee200bc9c90016061c00b88bb0e5e26544c981f90cae01d4010408b8072000c4e040899b762714693815302ba057c23087cf012101ce0ae87cf02a6099c0af8072807300044e1803903d607b447140058b7a1434061800501bd006600c8198809f082c0574029914200a41c340398102000435189cb009e259c2aa89bf1382270c45080390a0e1d7432c81d509160b2c0b589c702260e7c03889c90f5202243e589dd06d6063c3c888790f862002044c0810596155445080010d462634491887902fd01c64e380c70246248a01cc9c3000200e40f181e1138605ec05f820e8073020427a8ceb189e335c59f80e113822f5407484e702120ecc2fa80bb12ea22dc4f685191846272c02789670aaa270c00086a31b5226fc5df86510eba285450f8b530182092c0648d651376303c366837719be00ac12d8ddb007209ac23081850f9e0464049404f8002270c02781e103c605ec1bb8110809f376c693808109ea33ac6278cd701c22efc10384e702120ecc2fa843d138a01c44e489bf181e28bc4ba800902a6305c5ea8a1f1b72308c4dd8519005634bc0ae8089019e035436d845b12aa36a428682670b7a013c09640898102349c62780e1177e081c2738c0f145e25d400489c5182e26ec0158d2f02ba376c27a8ceb19ae04241d985f5087a054c5ea8a1f1b52099c0474071938600044e080711a4e020427a8ceb189e335c0708bbf040e139c08483b30bea10f44e289c1181e28bc4ba800902a6305c5ea8a1f138605ac125808901161ea46ed89bf0eba141c4e580010d4626ec0158d2f02ba271c6d48391018e099c0918155011e174437c8abd0da21a3c345868d055a11ec455891513c9023e28c8c23181e349c4e28c4f01022cfc6b287cf0126057c2de850d12aa296c1058b530cdd022e4e18001138201c4693808109ea33ac6278cd701c22efc10384e702120ecc2fa843d138a303c51789750012305c6dd8ddb137600ac69789c71b520f346b2812080e307840f18aa102f601c202bc1a70a9e015a044c9c306ee000404481e303c205ec0884089938a117469d80811a4e313c07080e909ce02ec4ba80090ce213d46758cd71846146408583b30bea10f42fc8ddb1aca02c4445802b1376303c60b40879a5e182c4d887a700c9020604083fe810b27246dd83cd014102064e089c7138a000442f805d01490196274808a809f170422e89da807b0b6c5b14037919622a40374021939625f42838187105a1f1c398843f0d5e0b740cd8961122222a425a85330b5a275a00bc9cb0a22062405a8186800326fc28389c1007a000c032800113961aa43a98d650042272400587a9015a376c02780c10b02160c252867f03120b341c5853504c61e2c4ca89930e561cec3c289c51a4e31344b0803706ee03c41c6808109ea33ac66b8b3f01c227045ea80e909ce04245df8a1f137e2d4c06485010bde17d421e89750012141c4c48017181e283c0ec826f0b7a00ac69885c102ba021a040c07502ca0b72027c001139600f403289bf004227246ed80ad1382000c3d4800b1b7214645ea8b3f177e287c07080e909ce042427a8ceb0ea636a44e38d6519ae144432881870cfe271469380b5105a098c45d878b03121e144ca899312c202f401185010bde17d421e803700aa2d4c051804f001202044df86511a4e019400489c1007a271c01089c9001600044e580030a22061c05a8189132a264c05e882d130222ec4e28311015a19fc131878b1566) (ReplayFast.packedGroup 6 0x150c4398046802300444e082530586271c1c8844d0ea61a8c026801305d6157400d89ad042e106431b83830066011c07d81a700ae132c03340119382271c01087cb007200043a9808b000e001409f89bf00b60b0c006850704ae0e44226897d059a004402e8703083218dc29680310066009c46d82e902360e2c55983110792050417a806907ee073c19f81071129009e040808b000e1ea401c875306c61abc041837d04f900464df805b059a141c1c889c1089a04fc4be87530eee1df4008816f080e055406b811b071626541318ab3087e0c444b084b3099a107439a85d301de00fc13d4021872211344df85071406243c453800f002f00e43a9864a801f00e44df85070ea6008c53e80ee800f27040008005000e00e4045800f0c86271c4e483a50ea6113403f867701a21604055400f9382001c4e480050002286c0078001000a001c4e481e908ca034c1468a52801f105c4e3400d8a0e00e43a980010d4622842aa89670f2a28544c6806311fd001e045803913961d4c00689c501a220942c082370f1e001c4df400d937e141c4e489c100721d4c4e38391001a008c2c0854900aa166a006c0010072022c4e589bf0ea61a8c006800f1a4e15543c18a91142a1e540318028801f020427a8ceb01c227045ea80e909ce042466b8001011600144e489c7018e31341d985f50722113450182c3181e28bc4ba88b713da305c0088637006a0f346d48bbf143e04fc6b28ddb1b7600240908d2f005609bc5f481f103ee06443cd8095061a009a006c0010072272c4df85070ea61a8c0068d2711422a442458922801b00144e48aa116a6020427a8ceb19ae2cfc07089c101d2139c084844d0002271c1c88c0f145e17bc2fa83cd1b522efc6b28ddb1b7610f400682c30d6e31344ba8009024234bc01586e7009e1aaa006c039137e141c3a9890f14fa03ba002c0390ea600043518005138a003406589be801b00840078d65002e022c00289c70732020401c8ddb1b52271440f85130aaa349428c8b3f01c2308c08587530002335c4e08bd501d2139c05d81270bde169c004843d0bf611844df8bbf0ca2285450f8b53019200346dc8023006e1dac396872b189a06f44dd80450056021a01bc08b001e261c00086a30cae020403a8039138200340058005138a26fc28387a90aaa22843a9838d0cf6201432e80631076245448285e100dd008e3e5867f0c3e1c64203400d8002020401c808b002e00144e289c1177e26fc5a98b3f17aa287c06486510182141c6d48d650a263494070851901d2049c0048cd71846042c27380bb0bde169c21e85fb08c200846ed88a1001a31344dd802b008216f42868909181e1f2c4c680c28043003c0028017011600e43a9801f01a1003e4e480810072022c00b8ddb000a271c4e2881f0a322cfc0708c230216000466b89c117aa00340748c4d137e2efc09383b3143e169c6b28b53019226ec01d800f000f18d405540058072270400b89c707321d4c4df8507000a1f2c3e387c90c3e1c642038197094a152402a859a800b26fc2838bbf138200844e380231b5236e400b83990116261c3d480391bb600dc06780d50ba21edc5a9803d010213d466b8519167e0384611810b17aa03a427380bb0bde000400b81270b4e33ac45b89ed143e1b6c0bb802b19be09340a98005011600e43a986a3058a0b0c60780cb046625546938c4d0a1a34bc2de815d0b82099c30580651ba623844ed89d30252001a01ec61f00a61c0c02540379bb62f545df8a1f137e141c4e08021138e008c6d4803900160014040801708be0e6423f808b0f5213d466b851901c2308c08580e909ce02ec2f78001024e169c67588b713da1d4c3518d65007a084c02e8a13189a01841f6841902f6303c66f802b006a00cc126803705960b744028383115622a41be891100ee1f9c3f58be9120a0f944aa8673078214342e985bd0b2e34c402440619406022c09b8038807b008401c89c10046002c4df8d651bb6141c4e38da9000a020400b845f073211fc04587a919ae03840748001024e33ac45b803d07da0b141618cdf005608cc1268c4d006e0b2c4028a8f03061f9c32e88a706120bf202ac8a700f1014e211836b0392107201bcc0f0116261c04087a909ea335c28c8b3f01c2308c08580e909ce02ec2f78001002e049c2d38ceb116e27b401c87530d46036432b8a45035a2d4c3b1876b0cde00dc28682dd100a16f445489111a6224b4024cd2700e500f628380390ea6108421186450592202c1d380ee806f303c0408811101a203c27a8cd70a322cfc0708c23021603a427380bb0bde000400b81270b4e33ac45b89ed00721d4c35182cb035a2914337892d0a1a349c2de8d2f00e5008e0028733138d008600289c90e66271a006c213013500164e08017011600e40408001000a007c00689c70042002c0c389be800b022c01c80811aca000400b846b09ea335c28c8b3f01c2308c08589c117aa03a427380bb0bde049c2d38ceb116e27b44e4844d138e003c1e68021094a2d4c0118c4d137e2efc2038a1f1b52376c50183ed181e1e5466f802b1a4e093469780050111008e0d2821303da1af2010c46b0ea61a8c2888021042607b40f586bc804326fc04b8635129224d420080130316173c17486d70da1005e04580390ea6000435189cb002e271445085550226))) (q (ReplayFast.packedGroup 5 0x4c01c89c1001a002c6dc80010102022c00280070022376c0708bd501d2139c08489c7019e035422d87a91aca06cc27a8ceb19ae26fc5df85070db6287c4ac8da90a0217bc2fa80171396022c01c875300021a8c27e802f096e0b3200bcd27087a303c4ce89f900120484697802b04de313410981e103c605ec05b8110802727140178535029a22f4252400d8002020400280070022376c59f80e113822f5407484e70212272c4e380cf01aa116c6b281a909ea33ac66b8391089a26fc5df85d10db6287c6d4800f12b21f2c16282c30a021adc2f78c4d181e00342fa897504de2714693843d001200ac0a98d2f08c205743e7811d020207f407c84e91ba6045c6d6815f0b7a2d4c06281d90f760062008c0391396001c00086a30022271c01c89cb000e1d4c00086a3137e174400983e71a4d004e04089c9138211341c88007137e174400782c309ea33ac66b80e117aa03a427381090db62efc50f89590a0217bc2fa8001000a36a406a80cf0f6e376c6dd8d65087a2a8435b8c4d181e25d4137812a802327144b389d0801f10ac33b804a800f022c00789c70072271427e88a1000e272c4e080050ea600043218399137e141c30f84b70e32008c203866b053e0392007c007139600040028a1b08be271a003c007011600e43a9897d0026270400280010022190c00789c68027271406884fd0a6a160400f82cd12ad0046045803901023594003897d01c227045ea80e909ce04243d4800509ea33ac0008cd7138e36a40088db90016004c3e582c505861adc5a98c4d181e094c1d98c17145e17d44ba88b713da26fc5df8507001a287c6ed8d270012005c0a98d27167e2d4c6d489c7000e022c0408813101a0b2c1ef81ad034e02bc355802b013e34bc272815d018a036c02840178d5e201c4888915070622a400d83830a0e094c60786b7189a01744d6852d008606441be8be90fce09bc482802b1a5e005c090401b8036017c296801d06fa1f9c48280170102022c45480e117aa03a42738a2f12ea00245df8a1f09ea33ac0848cd7076617d445b89ed182e359400086a3024234bc434802b144e09bc3a182ac8037020404587a9100e22a435789151222113c00280010d6e313460789bf001a349c01c8507177e2a3c0b787e709a20df40408b3f01c203a42738a2f12ea002401c8ddb09ea33ac0848cd7076617d445b89ed1aca0014060852d017a244c09080eb1a5e2d8c076802a802f1234022869109c9004e4e089c7001f0004007805f073614b41bb8344801f26fc283861f0e32243c4538017001d00464e3808b0072001c4e0800500021a8c01089bf002216042a4882f0266) (q (ReplayFast.packedGroup 4 0x88410d81e302f6039c1a34007800e2efa004c9bf002605ac4e3802d002a02cc07b8d65153e36a460780a913961a8400789c512ce1b3400587cb13ba0d1c3178425086611445df832909120024073821a80172efc6b280b30152272c350800f138a259c0b58015000e088410d80f503c608bc0bd834708460d94335400999d613d466b8015189e07bc04683b30bea077c6dc8519001e34940548c23017625d4004807d08c2002c3e789b1128e00443704007938e2a7c67584f519ae005462781ef011a0ecc2fa81df1b7227240598da90a32003c69289c50152308c05d8975001222dc5a980a700b220cc32f888f0dc2001c4a3846100161f3c4d88143021d004e4df800f002a02a44e589c512ce1a84366816b097e08bc038401196a6223c02c865e801f0d6c10a400d92a60002005c8e1023a003400780fe80072704001800112a6270a003c00710ba002a007cdd301f900366e9892e8017135c086400789ae17ea002c9c9000227044e383910c550006045800f000a0004005800700721a8c0068173138e00944e289df13a100364be864308d61ea43a989c1001a187c38c89bf0a0e17440a8816d00a5003e00289c1001e0004002800b000e00344e4400f80fe271a006c46b1382190c22689bf0ba2003a005c9cb0116004401c80010d46) (ReplayFast.packedGroup 2 0x4e08001000e00544e14001800200344e140018006001400489cb0016271c412800112fa1aa44b38a270c562702005c9c500020ad448f40099382000415a8a3f138d001e4e080070166142a003c9bf0166271c05489cb00121a8400789c512ce0e441ce801502d6359460786cd000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4100400a00000a040006000000004000800088400000010100080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4100400a00000a040006000000004000800088400000010100080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4100400a00000a040006000000004000800088400000010100080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 44, 52, 82, 87, 91, 107, 122, 157, 158, 174, 181, 183, 205, 207, 218, 228, 234] 0x4100400a00000a040006000000004000800088400000010100080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j17.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j15.mp hpred)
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
