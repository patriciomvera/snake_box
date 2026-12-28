import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe619c31843) (leaf 0x13666527e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xcbd9031e)) (leaf 0x1b62ec4d81b))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19222424809)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1025fd260)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe65c5388)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x17e2ec5b8b3)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11862926c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239c718c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12589a)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xde19c27847)) (.fork (leaf 0x1021e43a859) (leaf 0x15687c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x10d613424)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023e47a8b9)) (.fork (leaf 0xde19c2782f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb613425843) (leaf 0xf4de2258)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xbcd722e2)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13b846)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 29 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x123816)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x7e0dc17827)) (.fork (leaf 0xea1942a835) (leaf 0x1528f4))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1328b4)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1da1b43584d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x109147) (leaf 0xed5d3254)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11a804)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x139842)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x1d21e434865) (leaf 0x146685508))) (.fork (.fork (leaf 0x10a13f) (leaf 0xe05b9370)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3345688d)) (.fork (leaf 0x1021fc3d877) (leaf 0x63e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x13583a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x73066)) (.fork (leaf 0x1e61dc39853) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfbdf03de)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xc4581300)) (leaf 0x10d197)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x12f65727a)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(prev h 13 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 10 1 0 (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xea1a432825) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x122814)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x13e25c0f817)) (.fork (leaf 0xea1cc32835) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x131832)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xe21b43582d) (leaf 0x14785e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe95cb252)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc6b8d3)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11c63126e)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xe21a433829) (leaf 0x143856))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xdd5b324a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd219c32863)) (.fork (leaf 0xfe1ec3986b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x110619268)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf8dea25a)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xc0d7a2f2)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13c8c8)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 27 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ce19c31827) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x124818)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x720dc1a833)) (.fork (leaf 0xee1cc33837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x10ae0e264)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xe21bc3384f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf0dda256)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb7d68236)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13a8c4)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023c4778e9)) (.fork (leaf 0xf61b43584b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe3dc024e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x17e2dc578a7)) (leaf 0x20220430841)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11562326a)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e61cc31833) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xff5f725e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xc7d8830e)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13365f4bc)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 2 2 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 64 [48, 32, 128] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b634c4d85b)) (.fork (leaf 0xd219431845) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xcdd94242)) (leaf 0x340380600a113c2704c020))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0xfa1d439865) (leaf 0x150870))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1035ff260)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e634c59873)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe7dc8250)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b235c6a8d3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11a62d26e)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce38c638a7)) (.fork (leaf 0xd219c32849) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdc5b124a)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x15787e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x10e615428)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021c436869) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12d8aa)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x11d88a)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12964b276)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(low h 80 [79, 78, 76, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 26 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 34 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee1a433847) (leaf 0x141852))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd55a3246)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xda1ac1682b)) (.fork (leaf 0xf21dc39837) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x109e0c264)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xda1942682d) (leaf 0x149862))) (.fork (.fork (leaf 0xb212423809) (leaf 0xeedd63aa)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb5d64234)) (leaf 0x11318f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12263d272)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23bc738af)) (.fork (leaf 0x107169) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xe2dbe24e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c5b897)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xea15422815) (leaf 0x11462126a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x610a212422843084)) (.fork (leaf 0xf61cc29833) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12f82e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc658523e)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13165b27a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 6 1 3 (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 28 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xd1d9c244)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7a0d416825)) (.fork (leaf 0xf21d432835) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x105e04406)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da1b435865) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xeb5cf252)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb1d5c2b6)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11e635270)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21a432829) (leaf 0x145683504))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023c440871)) (.fork (leaf 0x10317b) (leaf 0x2b9))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11161b268)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x5602c)) (.fork (leaf 0x1e61d439853) (leaf 0x14c868))) (.fork (.fork (leaf 0xba14426845) (leaf 0xfadee25c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xc2d7e23c)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x12d653278)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 9 5 (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 21 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 35 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd8daa248)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x20230440841)) (.fork (leaf 0x1021e43b875) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0x10c611266)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1de1bc35867) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12c828)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb9d6c236)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x125e44274)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xf61bc3582b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x128820)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x17e2ec578ab)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x116e2626c)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x18620c21803)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1005f93f0)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc9d8c240)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1346614c0)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 26 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 29 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6585b)) (.fork (leaf 0xe61ac31843) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x121892)) (leaf 0x1be27c4b81f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xba1340e80d)) (.fork (leaf 0xf21d439855) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x102dfe260)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e638c69873)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14685c))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe75c7250)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee39c6b8c7)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13783e)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de39c71867)) (.fork (leaf 0xe21a433865) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdbdb024a)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xda1ac2684b)) (.fork (leaf 0x1021e434839) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xe615429813) (leaf 0x10de14426)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x110a1f)) (.fork (leaf 0x1021c437869) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf5de4258)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xbdd742e6)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x128649276)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 26 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1a433827) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xd45a1246)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xee19c1b827)) (.fork (leaf 0x1ea1d432835) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10960b264)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3545a875)) (.fork (leaf 0xe21b43282d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee5d5254)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb4d62234)) (leaf 0x31c3384f09011e2284300e)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12163b272)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d21a432829) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x12789e)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3545a895)) (leaf 0x1021fc3d83f)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x113e2026a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x79072)) (.fork (leaf 0xf61cc31853) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xfcdf225c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11f80e)) (leaf 0x114197)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13065927a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 1 3 (by decide))⟩,(low h 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 63 [64, 61, 31] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xda19422825) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd0d9a244)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13e26c0f81b)) (.fork (leaf 0xea1cc2a835) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x105603262)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xda1ac3284d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xea5cd252)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xb0d5a2b2)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1388c0)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21a433829) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12689c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xea1cc32863)) (.fork (leaf 0xf61cc3585b) (leaf 0x2b5))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x110e1a268)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x7)) (.fork (leaf 0xf61d439853) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12e82c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x11e80c)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x10aa13) (leaf 0x12c651278)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 0 2 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 27 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 35 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x116a2b)) (.fork (leaf 0x1ce19c23827) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd7da8248)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xee1cc1b833)) (.fork (leaf 0xfe1dc33837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc214426849) (leaf 0x133836)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xde1ac3384f) (leaf 0x14a864))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf1ddc256)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb8d6a236)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x125643274)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf61bc35863) (leaf 0x14585a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xe45c124e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1622bc568ab)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13683c)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x12620c09803)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xffdf825e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x120810)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x133e604be)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 4 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xca18c22825) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xced96242)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xba1540e815)) (.fork (leaf 0xfa1d439835) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x103e00260)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xe21b435865) (leaf 0x15069928c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x129822)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a8d3)) (leaf 0x19623445883)) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x11b62f26e)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce38c53867)) (.fork (leaf 0x1d21a433865) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdcdb224a)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf61cc2d853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x109153) (leaf 0x1348b8)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1021c434851) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf7de825a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbfd782ee)) (leaf 0x115195)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12a64d276)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 69 [70, 65, 101] (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ce1a433827) (leaf 0x13d673282))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xd5da4346)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1622b41882d)) (.fork (leaf 0xfe1dc39867) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10a60d264)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xe21bc35867) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12b8a6)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb6d66234)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12363f272)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de39c5786f)) (.fork (leaf 0xde1b43582b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xe35bf24e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c4f89b)) (leaf 0x2022043c841)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x114e2226a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x640a813024043084)) (.fork (leaf 0x1e61ec39833) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xfedf625e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc758723e)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xce19431823) (leaf 0x132e5e27c)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 14 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 64 [60, 32, 128] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 28 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x390360680ca18822024) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd259d338)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15a29416825)) (.fork (leaf 0xfa1d432835) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x106e06262)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1b43582d) (leaf 0x148860))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x12a8a4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb2d5e2ba)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11f637270)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23a473869)) (.fork (leaf 0xf21a432849) (leaf 0x145e84506))) (.fork (.fork (leaf 0x10413f) (leaf 0xdfdb824c)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023f44087d)) (.fork (leaf 0x1021f43d83d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x111e1c268)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x6a054)) (.fork (leaf 0x1e61ec3b873) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xfb5ef3dc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xc357f2fc)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13d84a)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 24 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 6 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 5 4 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e639c718a3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1428d4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd9dac248)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xda19426845)) (.fork (leaf 0x1021e43b859) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb615429843) (leaf 0x10ce12422)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee35c5b877)) (.fork (leaf 0xde1ac2782f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf3de0258)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0xbbd702de)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x126e46274)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc69873)) (.fork (leaf 0xf61ac2582b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xe5dc4250)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x17a2ec5a8b3)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11762744c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1308b0)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xcad8e240)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x134e624c2)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(prev h 3 3 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 33 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 29 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6589b)) (.fork (leaf 0xe619c31823) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x121812)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7a0b40e80d)) (.fork (leaf 0xf21d439865) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1025fd3f8)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14d693524))) (.fork (.fork (leaf 0xca13422843) (leaf 0xe6dc6250)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba354668c5)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x118e2a26c)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xdb5af24a)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xa213c2684b)) (.fork (leaf 0x1021e434859) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe615429843) (leaf 0x10de14266)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x10ea1b)) (.fork (leaf 0x108a0f) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf55e3258)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xbd5732e4)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x13b8c6)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 26 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(conC h 6 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x123896)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xde19c17827)) (.fork (leaf 0x1ea1d432855) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x108e0a264)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xe21b43284d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10c147) (leaf 0xeddd4254)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb4561234)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1398c2)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c54869)) (.fork (leaf 0x1d21a432849) (leaf 0x144858))) (.fork (.fork (leaf 0x10ca17) (leaf 0xe0dba24c)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x17e2bc4f88f)) (leaf 0x1021fc3d85f)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x11361f26a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x7506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xfc5f13e0)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xc4d82302)) (leaf 0x110197)) (.fork (.fork (leaf 0x10218428821) (leaf 0x12fe5827a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 13 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 63 [64, 61, 47] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 10 1 1 (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xd219422825) (leaf 0x140850))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x122894)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea1d439865) (leaf 0x151872))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1318b2)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1b435865) (leaf 0x1478de))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe9dcc252)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3cc738e3)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x138840)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21a433849) (leaf 0x144e82286))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdd5b3364)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda1ac32863)) (.fork (leaf 0xfe1ec3585b) (leaf 0x2b3))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x110619430)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x85)) (.fork (leaf 0xee1d439853) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf95eb25a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xc157b2f4)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12be50278)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 27 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 20 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ce1dc33847) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x124898)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x10ae0e41a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1bc35867) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf15db256)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb8569236)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x124e42274)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023c4768b1)) (.fork (leaf 0xf61b43582b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xe3dc037e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1de39c578a7)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x115623444)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x1e61cc29833) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xff5f73ec)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xc8589310)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xd619431823) (leaf 0x133e6027c)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b632c4d85b)) (.fork (leaf 0xea19431845) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xce595242)) (leaf 0x1101a1))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x7a0d40e815)) (.fork (leaf 0xfa1d439855) (leaf 0x1508f0))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1035ff3fc)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe7dc838e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c6a8d3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11ae2e26e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce38c63867)) (.fork (leaf 0xd219c32829) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdc5b1360)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xea1cc2a853)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x134838)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1021c436851) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf75e725a)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xbf57723a)) (leaf 0x10e195)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x129e4c276)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 9 1 0 (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ce1a433847) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd5da4246)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xde1ac1782b)) (.fork (leaf 0xf21dc33837) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x109e0c416)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xfa1b42682d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12b826)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xb6565234)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122e3e272)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf61bc3686b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe2dbe37a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x17e2ec4f89b)) (leaf 0x2022043c861)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x114621440)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x2402803004003004)) (.fork (leaf 0x1e61ec39853) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xfe5f525e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc6d8623e)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13e8cc)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 64 [60, 48, 128] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd1d9c336)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xda19416825)) (.fork (leaf 0xf21d42a835) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x106605262)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1b43584d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x12a824)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xb255d2b8)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x11ee36270)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1d21c434865) (leaf 0x145e84286))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xdf5b736c)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e440879)) (.fork (leaf 0x104a07) (leaf 0x2bb))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11161b434)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5b036)) (.fork (leaf 0xf61dc39853) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfb5ef25c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xc357f23c)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12de54278)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 24 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 21 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 5 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 35 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e639c718c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x142854))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd95ab248)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xba15426845)) (.fork (leaf 0x1021e43b869) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe214426811) (leaf 0x10ce12266)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee39c6b877)) (.fork (leaf 0xfe1bc3584f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12c8a8)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba56d236)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x126645274)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3cc71873)) (.fork (leaf 0xf61ac3182b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1288a0)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1722dc5a8b3)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11762726c)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x12222408809)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x130830)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xca58d240)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x134e6227c)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 11 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 26 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 29 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be36c4d85b)) (.fork (leaf 0xe61ac31823) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xcd593242)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xf21d439835) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x102dfe3fa)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e638c59873)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1468dc))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xe75c738c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba36c668cb)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1378be)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee39c71867)) (.fork (leaf 0xf21a433865) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xdbdb035e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xde1ac2784b)) (.fork (leaf 0x1021e42c839) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x10e615266)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1021c437851) (leaf 0x14b866))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12d82a)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11d80a)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x128e4a276)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 26 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 34 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ce1bc34867) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd4da2246)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x620bc1682b)) (.fork (leaf 0xf21dc39867) (leaf 0x153876))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10960b414)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23dc798e7)) (.fork (leaf 0xfa1b43282d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee5d53a8)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb5563234)) (leaf 0x10d18f)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x121e3c272)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xe25bd24e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be35c4f897)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x113e2043e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2102202402803004)) (.fork (leaf 0x1e61ec39863) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xda17426845) (leaf 0xfcdf23e2)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11f88e)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x130e5a27a)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 14 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd159b244)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14227c1081f)) (.fork (leaf 0xf21d432855) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x105e04262)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1f23d4798d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xeadce252)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xb155b2b4)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x11de34270)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xe21a432849) (leaf 0x145683286))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdedb624c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf61cc35863)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x2b7))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x110e1a432)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x87)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12e8ac)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x11e88c)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12ce52278)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(prev h 0 3 (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 27 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 35 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023846f8d9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd85a9248)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15587a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1338b6)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xde1ac3382f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf25dd256)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb956b236)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x125643484)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3d479873)) (.fork (leaf 0xf61bc3584b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe45c1380)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x17a2ec568ab)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1368bc)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x14620c11803)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xffdf83ee)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x120890)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13466127c)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 2 5 (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xea1a432845) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xcf597242)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x7e0dc0f817)) (.fork (leaf 0xea1cc32855) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x103e003fe)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xe21b43584d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1298a2)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6b8d3)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0x108159) (leaf 0x11be3026e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21a433849) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xdcdb2362)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x20238440861)) (.fork (leaf 0xfa1ec3585b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xb215429845) (leaf 0x10fe18268)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021c434831) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf85e925a)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc05792f0)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13c848)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(bitC h 43 0 3 (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 27 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ce1bc33863) (leaf 0x13de74282))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xd65a5348)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1622bc1882f)) (.fork (leaf 0xfe1dc39837) (leaf 0x154878))) (.fork (.fork (leaf 0xe214427811) (leaf 0x10a60d418)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb212422809) (leaf 0xf05d9256)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x11b806)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13a844)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x114a27)) (.fork (leaf 0xda1ac3182b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa611421803) (leaf 0xe35bf37c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x17a2d4568a5)) (leaf 0x20220438841)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114e22442)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e61cc31853) (leaf 0x168eca592))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xfedf63ea)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc758730c)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13365f27c)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 64 [56, 32, 128] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xd2d9e33a)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xea1941a825)) (.fork (leaf 0xfa1d42a835) (leaf 0x152874))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x107607262)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xda1ac2682d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xecdd2254)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb355f2bc)) (leaf 0x15e2444788b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11fe38270)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23a473869)) (.fork (leaf 0xf21a432829) (leaf 0x146685286))) (.fork (.fork (leaf 0x10813f) (leaf 0xe05b924c)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023fc4087f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2bf))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x111e1c436)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x72064)) (.fork (leaf 0x1e61dc39863) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xfbdf025c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xc3d802fe)) (leaf 0x32c2d84f09812e24843016)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13d8ca)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 71 [72, 69, 87] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 27 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 21 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 5 5 (by decide))⟩,(low h 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x12581a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xea1942a845)) (.fork (leaf 0x1021e43a869) (leaf 0x185703604))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x10d613266)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1de1bc3584f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xf45e1258)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0xbc5712e0)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x126e4648a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xca12422843) (leaf 0xe65c5250)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc5a8b3)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x117e2826c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x15222414809)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x101dfc260)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xcb58f240)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13f8ce)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 26 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(prev h 3 4 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 33 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 29 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 23 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc1a2bec8df0832108406584490669158e16385628af723642ce86730cb50b063ea82c10fb515e645986d48aef0d3c35086150c2115d63ac87d48ae71f744c287da8ae320ec41e830a8adf22bc47245658fc615922b6c81f103223c22b5c34706920c1a2b3c5450f8a15963f383368ac70b0c18345618c5220f4308455d8cda25cc333454d8202040c19a45498f121e34185454787ea237a2a2c8dd0f820b5c3e245438a820eec183828105e90cf61a0833d060d15061dd807d01a514fe1a28343060d14f61e683d30f0e204a29dc31b06420cd229ccd511ac10eae1d58bac8a6b0eac5d5453387562ea228dc3ab174d145e1d58ba481d303a4562450981d22b0a270c0e91581137e0748abe89a703a455e438f871e2ada267c38f156913361c78ab289970e3c55844c9871e2aba1cdc39b1531131e1cd8a96898b0e6c54a44c187362a4a25cc39b152112c61ef8a3a89570f7c51c44a787be28da248c3df146911be12a8a1887b30f64504444387b2281a1edc3db13f50f861ed89f8875327ac1f083a913b910c61f089d8885b234c3a7442391ae169214fc8d5053d025646a809485230a4446f4411857a12221f1c4b5097e23841eec6230cd50f5e19d85c10f2a16f21d8cbc10eba2f0a1d5cba100022e8a1d2c07d00e9061e0c3865a873f0bd402e82fc87372a341a78a8e871f2aac556862e84cb2a6c48e8a9c81d32ae41aa8aba81c30384532400b801629d4532826500160eb41ef8a7501d228ac51d8a4d001629dc52a8a5e84cb28fc48a8a4081d3299451089111445002e1f180e907be28f41d68a2f07ba287c1ec8a0f04ca0e6c1cf83a507560e3c0058d5f1aba267a005c00b13590e3e1c789ba87570ec44e243a58756274a1cfc3a513c50e6e1cd89f284cb0f5c50040e987be0eb412a83d907b629445298a3f148228ec5158a2d1442286c50489fb01d20ea41cf89db13ba275c4e58265139103a64f580e913c90f8e52a8a6287c30f844e3833913910f861cf89ca87bf28c41a88a32875b09541ee8a1c84ab0f7c1f083ad07520e7c4f689ef13ce276c4ee89d7139609544e443e187b627f21efc3d914150f761ee83db07ae27fa1eec3d914190f6e4fa800313ed0f66501833b14090f5e1cd83ad13e10e6e1d2839b13c10e961d583a513a10eae1d883ab13850ec61d883d71aba356c4ce43d7801626aa1d8c38f13710eb61cd83a913bd0e6e1d2839b139d0e961d583a513810eae1d583ad1ab635644cd43ad801626a21d5c38f136d0ea61cd839f13990e6e1d2839b137d0e961d283a91ab2355c4cc43a98016269a1d2c38f13690e7e1cd89bd073e0e946aa8d5313290e9600589a2873f0e3c4d8439b87360e7c6ab8d55132d0e7e00589a4873726cc1c7c8d5135d002e46889a0801300244af800a871b00244ae800a86d300244ad800a86c700244ac800a86bf00244a7800a800f002449c800a800b0014480800686ab001447f800686a3001447e80068007001447d80068003000447c8002869f000447b80028677000447a8002867300044798002866f235c46988ec866b235446888ea8617234c46b88e8860f234446a88e68607231c00542f19182002a16bc765000d0b563b1800685831d8400342b78ebe001a15ac74500050ace3a0800285631cfc00142af8e7a000a156c73900150aae39b800a855318e400342a78c6a001a152c5f1000d0a562f78006850f17b4003427d8bd6001a13dc5e9000d09de2f3800684eb16c400342738b5a001a138c5ab000d09be2c9800284db164400142698b1e000a133c58d000509962c5800284ab1624001424d800e161c002422b800e16140024227800e160c0024215800e16040024213800e15fc0024211800615f4000420f800615ec000420d800615e40004203800615dc00041f3800615d400041e1800615cc00041df801215ac00541dd8ace00220edc565001107662b1800883af158400441d58aba00220e3c547001106be2a280088357150c00441a98a7600220d2c5390011067e2678008833313340044195899200220c2c4c70011060e262800883030f8c004417f87c200220bec3df001105ee1ee800882f30f6c004417787ae00220b8c2b70009058e15a800482c30acc002415f856200120aec2af0009056e156800482b30aac0024157855200120aac2a70009054e152800482a309dc000414f84ea00020a0c273000104961388000824309bc000411f84da000208ec2690011043613380088217099400440f182be0012075c15d0009032e0ad80048187056400240c182ae0012055c155000902a60a98004814f054400240a582420002051c11f0001028608e8000813f02ac002409d8152001204dc0a70009026605280048127028c002408d81420012039c09f000901c604e800480df026c002406d81320012035c071000101a6037800080cb01b4000406380d60002030c0690001017e031800480bb0184002405b80be001202cc05d0009015e02d8004808f0164002402f805e0002016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x20de42c88e0906b214c4704769800a1da2418c84f11c1157e42b88e0871b0e342af47c78f8e23723e1c7c311b909e60008278905f1f1446e45b5800616d21afc35f1071106620c88de90530d3c091436f86de23721b9c37311b90dd61ba88dc86f30de446e43e586be0f92412c33b00e9208e19c80308843108446f4417882e237a268c41d11bd106e20d88de883f107c46f443988722382220c44111c110fe21f88e0887b10f4470436386c6134240fc18d11b1019e00180668313062446c4611831e23620c8c19111b1120624088e2890b121447144838906238a135c34f0c21001e003826a8913122447146598cb22362329c65311b1206644888e48ffb002446747fb911623923fcc89311c916f644788e489ef223447244c589ee2392253c33b0b79114e0048568889f113c22988ee87b713141ed8a8314f6042453c43db894e295452c83db147e02d452047f796ee1b4c5ba47f598c6187463247f38dfa25e4380418b831623623f7c2cb05a20c1a3e7c8e511621a9c39840bd817a02ec18347c9901a261c40947c195f619dc57e47bf87e60c1a3dec0b3020e03521eec66f07b91eee3fa87f911e11ede02f8334890f238c243894909091d863b089e88a27144c69247b38a26348a253c4a714dd1d063a08a148e771cec51247af83d6247c0f747a798260c8c60a478d96961b9c5a6478998c61fa463246078c0e03d23c2c2f502b60bda3c1c72b0b4219b23c0c68303760cdc00283348eff2e1c3978b848ee72d645a58b4d126d1dc6069891301a11dbe410881d057a0bd23b3c72b0df51d962fd86fa8ec70bf42e3c90505f1165646f828f0a42106227ac7e50fc223c2255c8df0516112420e446f8b8e10ee06d890501ad0f7e46f828f0a1e10621d6c88f0f1623721cdc4bd02ca122a1c7c4f511c90e163168664866704e43304265870a1fa446e425591be0fbc24a841881d310ec47040e18672165206fc7950f220c2a05fcc1306663052005c2650ec603a41c783d915520e6c255846f001609541d683df151229e45458a3f14aa037c51f8a79017e284206fca19145a038451f8a7901be2882070ca3b145228e45278a5f01c229c2237c46f1492295452e44ab94aa12ac52f8a7300162a2a3b1c16b15a509965738ae50ec62b541328ad68ec70f6455284cf0a12131e0b58ad087b3131c3b184a714e60f642558a608ec72a1c2538a6d14ca2a1453d891714f1129e1ec8a5514b90f6e1d48a4487b30ea42378a4a8753129c3b1876507b20f6c3b083a88ecb1d0450b47638e76289a3b0c9e500aa279a3afcb93000e2e523a7cbcf000a2f423a2cbdd05a62f7a2d8cc93105e324224cc8df19ea126467b451391be16c469085131a3d16c62d888e48e8735041c68d42896335240048d4a895711bc52784b10e760eb4515446f89561d0c3a0846e8e871cec514474194220224509416b958e05ac5638645159105ae46c8ac902d6238a1d8cbc317820ec414e88e08e7f237c1f3857c8e7b18b439286dc84772d2c11d8b4c8e7728842ee8a228b1718b4392858a8e730d4419a46698c4619a239bccd908b6336a39ac8dd0e6a26343e347358f7e2372398c8e511162634448472980da01c40f44723813e02640f4441191c612d420845138a26237a27dc4fb11c91c6629d83350092161a32ac65511b11c5e027830c8e2b07040e183068ddf0bf41cf88df084210640b186ee8de3153401d80d48ddf032c19a46d38e2a090c46c46bf891e126c47746bd91c6127c0b384808d67086c09881ee8d63153419a803b01b91a860e180748d3711242258334880b101c20283068d1f0c4c48483168d1b1e0c3c2833685a70b4c47146898a760bda343c7c111b91a1610e83348cff1c541dd8667810e034a331c2470df919860f4890b03d9126624c88e28cbf04cc2c8465d85a6121232bc8e3090e251c240465191be112c099841e885b23742a287c1052210b231fc441124610ea2a3c547090118ee61d87b3187916263d685888c73190435686fc8c6f1a9435186358ed60c2a319c7ab0ed6203a2d8cd1f1a4216c444e88dc8c631c9c35387008c3b1fcc3f783368c371674445461996022c5a110cb4b04422d3230bc74b0f8d18563ef89670fb1183e31e87048c1b238c1fd84b50bd518163e488dc8bf30fbc2c745f18fbe25a43ee45ef8a3207b22f6c46111dd11fe471847f12a6120a1f1c4bd07c517ae23f88e28bd334241b18d0a8bcf1d6442745e599b2336c4308863066d178e12980fc8bc30cdc3a687c88bbf20b42b945d7921e03da2e7cc371899173664e835f193d16fe69585be8b970fbc27b45c98ae223822e1c4bd06210da61b48d348b7f0da4699437786ee23722bbc63b0c5215da27ac4ff126613d22ddc4bd062516e647285310b1d16a645c85a886ef0dd449f83768b6f19c433a88f08b6733642268cda8b63347c2918d2086d334bc1b48d308b5f12d447045ad8d5e1ab418545ab8ae2222a2d4c62d0da916763d3859c8b4b0a9419b42058c5e08142c1459d8f4a0c2a14fc29f0b2f1d74470459391b2194c4ba86508b23107449f841e8b1f23940e2858e8acf159c46e458f8a2213f22c6c72b0dfd162e35388b10da916263d5830a8b0f0c544a083108b0b1a9c47241398272237a2c1c6a70af1160627c88e4812b177404a457f87ce121215fc2bf0572) (ReplayFast.packedGroup 6 0x184c135427384e619aa08cc6e30c49044e53d8a790226046419a436384d60c2a0d6c1ad06c524ae62d8c6c80ef01dc4124927975e0a445d84923896a122214dc29b04f124860c188ee923b32fc48cccd119c114261328334898f214c3a0836910aa131c2df8508922f1114477491596522cfa473c8e711c524462cc830a8bc3188437186dc8b8b23742b385650b8a1782487c8e3092e195a482c51509890e6e24b839a9203067c47745258a4a237a05cc0b701720c1a47fc49f007e0bd2070c30b0c920382312c6250db91c1e386863d0e0d23ae28788ea91fb192c37d48fb8df625dc38048f991b2127c09b88f902d2062a47cc8d9093e04dc14188f5031519263248647061523de325848091eb059c18348f38c86190418548ed8b3203821f6c3ed07d60c1a17dc2f7127a0bea291c49511cd0686291850f0b7906361f388de807b23640d0803d031923ae29184f691d30b1405c88d091cf120449584888f7f0fc43df46678482199a0e6c1cf039a0c1a201c40308020c1a46dc8d9095204dc0c489270315235e043837091ab0a3c25482f48c7f18fc47045238a46237a469c8d9048204ac0c545478a8e125446f48d1806e05bc41148cf8be6129a466c08711b90ef641083bd11b9232e410881d093e00fc17b48c985660ad441848c791ba207434348c58c7a1c3438148c38c9217fc37d48c18472079245fc49511c60f9c20848bb81b6243406a48b5892a22b615e84849157020c06b48519972333a299ccad191214ca427cc6718ed21366208c58909331046294847983230ba421c3b118051e065f78c028e8b2fbc604449189221d123afc75f0e891dfe5a88b648e872d445b5471d89a62cea378cb25167519f65928b408993132458b416b82d62bca305cadb15e517a60b58aec8a2f2b6c57644cd87621dfc60243b1876212442668517176d0ec61d88bf0892317a4248885116f917a62ad884f16cd156e289884d16a5144e26988491679134e2698847164d134e2648843163113261d284d316050e960b584c915dd0afe19d80130a7e0e920b5c4b902d62b72018c01d003602cc378400f801e003419c804f057e00c2261c67d036a1e02234c6490e5617dc37d42058bba1cbc10243d5918a182a131c8c30e39025e1318096869b0f541a642a187aa0a82218c4c308d105d6261817484bb156c12e43a9875229a42188743150112e61d484b90bd229aa24cc4990a25215e24c885690a7214c42b48a999ae339a453ccd519cd229666b8ce49147335467248a19966331244fccb31985227664085cc91233184639488f98be31ca446cc6118e1222e62f8c70910730dc62748819872313a43ecc0f184921e66088c2490ef304461348758a362fea3a7c74f17f90eae5b883aa90e72dcc1d5487196922d72437cb4716b921b65a48b5e90cf2c7c598400b80162c3a432c00b16190ea643283a9148d21965218a5a896334e425845099a6e12c2267cd391a79131e69b8d3c87b30f6457b444387b22bd2005c3d900162be21edc44315bd0f6643284c70a12133c1ed83d9154d21962218ae290b3110c57044b19a7612c21b4cd2d06d1144e68e851290af346c28947b39a321eca42acd170f651266679849890a733c424c476199de1d823a0cced0ec11cee67587408b9b323c39d4535991a14d22d8cc8b0b9a16c464b45cd8b9a328a3bfc3b117d9146e5de851a8e9f2efc28d44e19776138226fcbb909bd1d165da84cc8763145c3a2874f17660ec45e2474f8e9e2f4a3a2c74517c10eae5c183aa89972e0426544c196fe13023afcb7b0921145e42885170ebe2de43bf8b888ebf1d7c5cb485196c6213e5a7884d967221265918847962a210e57f84d395d613260b58ad8897329fc218416b8e8605ac26984c9153e29f425c416b82d62b2a3a1ca670bd3290c52b43e193ae0f8229cc9d507c112c629c84b10e86351a258c4b11a9d14e629c85e90e8635122f4c4b11a9912662f48d07093233f22f4c5e91a211d863b08d05093233ea3b0c5e91a1d1d063a08d03093233e23a0c5e91a191cee39d85b119351cee2e68ca68a6b14d42d88c988a6b173465245338a6616c464a45338b9a328228dc51b0a660ec45e645338e9e2f6a28dc74517d11386270851b07622f2a28dc74f17b113863a28be689bf137c27083b1179113863a78bd689bf1d145f244cd899a137c1d88bc689bf1d3c5ea44cd8e8a2f8a1d5c3ab099a1dfc5c844cd8ebe2e7a265c53509961dfc5c744cb8ebe2e72260c53309821dfc5c644c18ebe2e6a248c51b09221dfc5c544918ebe2e62221c44309c20f6c55184cc888705ac56744318862137c26584c1154110c60b58acc87c3124439d874108860f84218876087eb0fd446f47c599fe12fc68046a1990e32143508c85077a321a350c82111b90eb628885250a420eb20a3c33b01221a82091c34f02da051c09143c3877623741e187870f8919a6337866880eb0cec03d80748cbf1cac3b24569867602bc04880748ac3237c225865e84b71cbc12d44fd869e15821ebc5fd0d3a0f5a004c4bb00120f2c2a98568883b203c4b68814831f237c0ad81630839063646c818d1232063a27cc8e509fa253427c45d78bae03ea2c8c59111bd15de41e8576815b0d44056483989fa239227fc4ff11c910de21b88e08cb7196c46c437186e223723a3c0010e8d))) (q (ReplayFast.packedGroup 6 0x1bbc14887590e8d27fe470812f084907a650781e89243237c3e38291025e106230bc8dd103a185a212c829084a107a157c003066d03a6470813f1052032c074424b8bba162a0f4c34f0c0223743f481e911be04a4516882883d30cd42a6803b087603640bd81e9077a17fc2fe830b11ba1e4c34f889b0c0a0ac415789e907221c6447041e9847a237c09781e9083e071c490412789ae139c276808713fe285c23c84770496289c2ff834f0bfa0c2c4f5812701421dac20c841f052210944708571145d049e4148a230256236451481270d3e287a514c33502ba05c42104a27877628c2125c9ff09ae139c5158a1708ee27fc043855509ae13b401d83bb049612bc1dd801d003615343cf8017141228745138049097a12d419082f700ce1f2433b83d3037a0c5451481be8497236450e869f0ee2092c3f94a2b94560cd40ae8171084128c646f828f0ddd28be3ac8746945b02ac20f4a2b91be04a41ef4a2985420a7a513c115047a034250bc9ff09ce285a512c70d025e281a511c6010206284a50bc2bd142d28463ac8a1094431c9438186a6943f1c944624127824e20a405481e8943b04ac50dc24103cd28661dd88fe942f121405183de942b04bc20c4a1380760eec06c4a118eb610da507c15d02e21082506c3bb1351282e322848494131a7c38687f2940f091c0f34a0592ea1532501c72f14031a9c47d49ff892a237a4fec8890b12190c37e49fb8c7a16324fcc049062127de3ac875b088127d618585710eb21dac3a349f38626242418b48c38e4a230a4f8c8af112927be39288c493db049c09d882880df03dc03780f293d717fc2c449e9915e167444a453791ca14dc3cf85bc8377034c04680d4836b2bec57e81b503760cd24f3c75f07b22c2c58489a10c1526a6147849505e9207e0c580c1103d25d60f380c303d52576082810711dd22760b883348e0f1cac38345cb91ca143c2e5485991be12542ca47c591be112414584168b57239445885aa8973266425c45e98a2a0dc21c8c3bd07a60e4440a449187b62bc45828b1b16522cfc5aa8b690982137c248884317ea211c6038c1d1866312c623888d18ba1a84636889f18fa228c29a885313ba0da465f89a719a216fc670874110a916362fd858c8a73237c29c897489931f14574895d14aa17a430c89a10991131e29c84c68d431a8444e453393521a84299473b8a721cea2d8c6a10b611d7e3e2885887c3249c3af43b18f8a249c1f083b11811137e49384de8ab71f141f0855b16d5138649384e090eb249c43a44438f8a110a1edc7c507b505ae1f087c502d50f663e283d8899b1f1449383e1099912461f089270f8a1242421c3e10f8a249c421471d8f8a0f8438e45138f8a0f8428949e587c21f142f449e387c21f142ad8b6493c31f141f084c8874b1f141f083a489731f141f084b887531f141f083a889a71f141f084d31681219e005886690a714e442944998a72126242bc53910ad1d8629c87608e8314e43a048a19352228244fc9a9113d14d635085348b9b1a8464185cc93bf26a465749dd935232c24edc8df11de245c246841e8297052c414405b8316016c0c849d991ba0c2c3cc874b0d0d275e4e083e511dd275606c890301ad260e3e18983105d1e663cc879b0615274e05980f891b7236401f824111b5274647184bd02de17aa4e7cb4b04722d324e6c29d0fbd272e46e80870a420dba4e4c5d30fb125de458862d0db918c635386310e4e25dc37d49c787c21f141d287c10c3127164e082f69387090406949c1863a0c7c47749bf8a760a5c18b49bd810e022434349bb8eda207440749b981aa242c06c49b791c6127c0b2848483df020410e81ee936b04dc4da4667807e0eec33349458a4225124dac03f0952064a4d9c7a7184126c64d486a1196e237c5ff8bf5180e308c61a8c4918b631b463e8535196232fc4d68cbb195e16c463c8c6918ae311461989af8f4e30724d6c53919a625bc45488570e8226961b4897b90aa16fc4d348658dae25ec36a400b8f8a21944d68ae91356269400549ad8886002a4d5c1a315a926a64718ca907ea32aa3e2ca9b02722a7229cc7c511c50f861f080410a71269e69f84b0934b0f6c1ec45f58bea175425349a3896a122a4d0c7c115ad267e25a8436933b04dc0c5435b86b60d4c0694045808a00cc411499b97fe301a1dbc3b7077e23ba4ccca7b021229e216ac2d50abd0b5e1d783a6806b013c01a42b785ae0adc3ef4035806a208a4cbc285132b0a6413c499182e20e2c19a42d585aa20c24c6c4970901262e33786210cd9261e075833486530ca419a4985891a23ba4bcc66f066d25d666988a9098e25be6708ce30b66331c66647498e921d1a4a2c087128925b66668cdc92cf2d2c3748b4c92bf1f0458243a994aa0ea24aec53900820f824adcc1d0d172fcc603462395f61a2c57e405981ae016406941a395f6068c57e42a98c46157c154866a928323840748941087d256665d8ccc8ddb1bb419b495581021a6a4a9c5dd00e9253e040822f0f5d09ce1c2862d04e5252e57d868315f925265908b28928b04dc0f342a596961bb45a64287854a0a1c41742cf826e107a153c6db054e1b5214ac605052a1a1a164c2cf05920c1a49fc08f015914de457853711c124e62e987db054a1b6a48bc447122d09f63ef827d0fa924ce2a680d48c4b) (q (ReplayFast.packedGroup 6 0x21dc3d18c2b0b9e136c6938c7509d6345467489f117ea1a8c3ad876b17fe26cc5f587a70f02301c61a8c1f108e3124619888d188a1a8462e884d18da31a463e8c790a6a16c44ee89df114233044bd8533109e314442449f78e5e03f24f8c63d0e4a1c0a4bdccbd19a626b44548cb510a621441b48ce312f527ae3d1880c937722e447049a7810213a426a824103cd25c6471849f12e125ee3a0897a930b1bfc37e89808c6b1db431a49718c961212420ccb71975119e470884108cd1b6e36d89710db1259e470844b028a250249fc9170222045c34d493b82c20cd2490c1e7012607b248ecc6313223192489cb350f1a2cfc5aa44b994aa12e2469c87516da21f426585cf09c2222c5fb86a11816227c61088a3186a214c624836918b6269c63685bf119b31f442a85350e82277448e48898a9a24fa342c21b0d091f764e083e48f4300fc12080d08ee715442a589c08e7f1f7c3ee89688e231e743d0830a8c671e842ec84a68bdb0d0c15cc281057226522e3c49505160b1c2d7c03705e9169618585ad0bfa1bea2cbc8df0a420a3439f444f820a041c227854c884b17ec212458d89262612273cb5b0ee62cd459f445b903a1e4c4dd8633061510963cf882d0f910f7e1e9879f0f910bde4b382a5066d0a9e123858c853b336466d87370bd9071e14e859683730be449d82f6836f0a9c36d85a50fb1049e2b889f0821b125409f40e9836e06e447740a5815e02c418340a191be04bc27584ed09ce135c2a8854b024e03a405281c7014217f42ff86a711be125412a841f07be0a2c226846508b6118446e83350a9a238401d8571084a14ec024813f1136019c1dc810d0cc10abe226846311c20cd443082ae8adb0ee447741c78d4e029446f8495038e04bc46f41c784aa107c1ef828b089a119446e833511c2000c430885d10c6217c19b87f3038e281c044890b029623ec389870b0e5a1eec2b68920814b0d3c44489eb014911f64ee8cbe884b225445941c78e1a1c440a5c8d902ce05ea052c8df069e1e4c46e847d144e27f40438a24814313ac26b8127038e15542fe834f0bfe0c2c3b584eb09ba139c26b81270b8e27ac35380e909da2054052883b11be2384226814b014225020a5c8df084a28aa052c7470b5e1d6431780a1014a1f443e988e102961c9436a41c7903a23340e3448f8c66203c3b685ac87cb123c35f895d07720f241f2488792760dd2442c4bd11691f1647084b7087d1d6e2ff85fd061511f646e828d12191096443888510f6049c2aa84d709ce13b427589ef084a17f43e487f3144a021c04488dd13061f2c2534425884a171c1588a1d0e4910961a787f3144a021c04488dd103a26ec4ec42b1810e090e04488c681eb03cc48980f4838f0ef440e837481d303a409788de81d3071c07488871185071e0748887069e155426b84e709ba13b40e380a502ce11cc23e847911b2192c12185fd11f61c92121c887110a21ec185857105620ad4470843f11be0f7c3e2844b0a9a090c46f869b0e4a18044628703140e02244ff4243901a0f4c38c41c781d2135c27384ed0486221c2fe81c6848715c447088df092a090c23c842484870fd445a88de838f1c940e3870111b2090c0bd40e989ba234c2ff85fd09ce284446985ff069e17f418584eb09ba139c26b81270b8e27ac2768a3301d21d1c169875b09d613b427384d7024e152c2a888b3143e1a2433088df0516125420f80f1035e1a6c222853b0a9a1c64024803b00ce0f24086475b91c222bc41a410d821a23ba074c5af0eb21d4c3ad862f0142029447080e91166052c25a872513ee160c353815f0ba61b7419a8003066e1b8c37486609467137426b88d30bfe17f42738a1104a928b6459889494230d3c18580a3014216bc41b88b511bd20de25f84b511c222bc41b45af94221d642d745c78bfe0d3c2fe830b052224343a588df141e04a446f8495057a14ec2e386ee945723640b3824102f5234e46981c6921b23741bc890d06e528a60ad832b0669289e46f88d902ce125c0968591105202ac19a805b04861fca50fc8dd0776021c1ba4a178e4e1b52500c0530b8527a61de880e906b238441b89731069240602485d6824f234c09386a711f61c920bdc8d9093e05ea469c8d902ce00fc24f88d28ebb23841888315097e1d7441846898d3e226c44a41e98d4e22c444a41c78e4a28020bdc03f031504fe15e8688824f139c0f48127014a22d446f412789ae049c46e85ff0bfa04fc2b884ed09ce18044f4854b0aa2237c0978661105211cc20f817101e20cd42a6804901e205c419a81c7007614ec4dc806702f62402507c29104a92406086890093d30d3c34f889b13d11ffe02480fa827f049c2a5855109ae139c276813f092a237a09fc8e10c02237c3ff8089141e1a7c50f80a1014a04fc392841f02e206ac34d8445118a153446c805b13aa08fc50b4a1f8c02283c46f812f1052059c46c89ee8fff237c470860111ba04bc20f841902e21a6c148844b0a9a1fa43ff8734943b281c50e87030c7a236250bc17b11dd283e46f88e1025e107c0f3817103561a6c2258445047a1534477817b007626e24ffc6870fff0ef430bc03b137111de1de868683d3049c2a5855109ae139c276847908ee11ac0f488df13fe02242ff834f0bfa0c2c46e87930ae2185c3f488dc8c2f185c49083bd0ffe) (ReplayFast.packedGroup 6 0x277a29acc7f0a69061e02081868b0f161c3ae4403802a100a422c02111111fde08180a501b10aa615488e08ee71e4c34444918f1612423a9c88511c51a7646e852111ad14de29885368b3709044da4035816200d22ccc5990b36270c46c43eb87d6265a2f6c69d0b82233a299c8b511c50b1e16388d08a47238c1628522857f003415f42cb859614ca200c4010bd90abe23282ae8e9f260c46e473f917e238a305c75f0c150f9634b83e48e4722bc3fc46d3913616f2347c8b30b7906160c288ee87fb0ff431dc3ff060d18ce47284050989180620282788ab304dc46c455791c6158c2a4c495090114ce1fe899489cb31f429a42b38a920c2c15987de89ab00dc06c440388062652266c78b11661f6a13ac2d5066d09c613a82710cd9124644d869914590fde1fb83f9060d0f962e0863287630f341d3438b81f2241c07d40938d42227a012c093004a236409b88de86af0e944f0861903462ba21a6c49f138206e20ecc1d90f1223721a5c82d10250cc607c890901f901b6036807103d50cb6040843a804b009446f426198d2096e4ef8c790b61026e12e86fa804b009431e8174804b1354274825f09d213544a687a3004a024c09784e511c615442a5808111c6023440983d303d608dc11789c10876096c035880f05a611e4347802d0135096e12d88b484bf026404f81ea84b712bc2b689d681370504183408d811a026c0f540278ce625e2012c8e30c7a02041de84e909aa096c01384e909aa020412d854b0aa2024c097825f02ea07ac0388237045e009212fc175129a1e8c3e4849513d60b4c26a84e90102096c2a58551077a024c09781eb046e08bc21d803700d60c1c14189c105f9009e0688174804b0f4c4168025077a207406b80af014a12542b189c104bd009646e853f004e009407d425f85060bf212ec6a50d460c2a12dc09b03d61b4c4c241db8042007c00c868511110766631838b18c90756010801f0225024e27484d50126269c46c89210c7a05d636981738dfe260437e409389aa13a433084e909aa024c0f381d516222c8443389cf043a2cd4437809b14f208bc11b89a715aa0f6c46c872318c61ca41a8894d0f4630ac26d8d2718ea13ac68a8b610fee17ec30086d30756299452a8a3f075205ac4e389e712be1bc458e8b1b0efe2cb459483e11686139c59f8b6d16aa132c5b484e109821d3c26f8bf917ea303443b89f703b205cc1e980f901f61cbc02a890715d2096c31e87c113e209741d886a30ab2308c3ad8557186a22041308175196e237c0ed86730aba238466485b317fe33a424841db91be262c3d184d5066e1d4c12f81db198e33241c288450e8e0a4412a41db89b6253463a84e9162213ac68a8ce903b509865b08b3509d22c4456a88d9129a1e8c31e8c6309b6349c63a84eb1a2a135427288ef19d2276c1d489e7163a2cb45a183db02d6257c58d8b2909ce2db426584e1167e2d545b484c109be2fe44e386f10efe0f845fa8c0d15d21f041d88c2310ce21bc1d5874f10ee30ac61a888111c2331c2ae8bff0ce6179446f8cb70b1a124420f8199182505ce26a84e90e52026c4a685fb0c022c844e78723134e024c11b822f043a2cd40f381d50fee1b4c4fb8a550bfe17f43d18815077a05cc06c425f8b66179447041db95d21f041d489e7163a2cb45a183db02d6257c58d8b2909ce2db426584e1167e2d545b484c109be2fe44e386f10efe0f845fa8c0d0762308c433886f07561d3c43b87a3185630d44408c631a4e2ffc24841d983b6076407c4175982a0cb46094173929a1e8c61587f716c2087459a8b2109d22c4451f8a650752279c58e8b2d1686269c56a88d9013629e41ed816b12be2c6c59484e716da132c27089cf167e2d545b484c109be2fe44e386f10efe0f845fa8c0d09aa1c8c049881514221d146118c3510ce21bc1d5874f10ee079c36981d5045e08dc631872909b6349c63a84eb1a2a13944718ce90aa227f40b98c5102ea1e8c61e863b0e7e237c11782370eb2238440e835706a6238c15e8495117e1dcc17e41758b9e222c62486a118b631b463e853513ba228419841738f4620545b08b35162228fc5328a791856349c63a88dd187620745f584cd11b21e8c40a80370002238c1de863d057a014c48489c101f2275c1f2825b095e097c130848502ea0d340b980130695133607d84cd01f90cc65ff8781183e30cc6228c5718d231e42d889df198225ec299884f1092211c6098c15065a0cc44774a11877a2fac40e82ef06dd133663183a913ce2c745968b4315aa23641ed816b12be2c6c59484e716da132c2708b3f16aa2da426084df17f2219c43783ab0e9e271c378877f07c22fd460688770b9e1d146118c35189222343508ce911c60af43d389c1079230741f288ef18a230cc2578c5b188a12146368c5718fa31a429a8c7913ba16c445089df198225ec299884f1092211c56a88d90f82066c57484cc93ff213c29949fd91b20c2c35189f093ef17ec30085ff0bfa2364471855113fa30ec61e835706a603644fb82d30ed627041f282fc93ef0c2c479834f0d4614fc381802513ed27f66318b6109d22c444a68601147e17ec53283a913ce2c745968b4315aa236452a8a7907b605ac4af8b1b1652139c5b684cb09c22cfc5aa8b690982137c5fc886710de0eac3a789c70de21dfc1f08bf5181a)))) (q (q (ReplayFast.packedGroup 6 0x12a41da44c79232131a163c46308ca0cd201cc9b9007225544ea404d809a02c41634a1584a203da286c98b0eb5003e01b800e83bb175c07a81dd12b90f0612283c10a19211e46f851114291d9e395876712fa1bfa421c8430f4e211a1daca8911bd0e361da838c953714a4283c5071071177e3c088468ba3084c2b285d10bbd2a661d982f48a8b151446f47fd8a9a175a396c72d0ff920a635389f08eab04bc41447498eaa1d2254bc6ab152b189c13544d189a2237a4e4c7570c290d9e3f389c886a70d4c1b384fe95272ba4549495b97fe2fac3d3895a9527279430c89a106ad26be5ff8bf5180e26ba419c8330ff92a462d1830a95032d2c53e8b4c94ff04ac4144545826e2892143c545050e0cda42ac85d10be23c20c2c8550b7d05f617a82f902fa061253ac4bb1381140e47285030a5220e2512c5250831234e53f8a8111a514e6540853886af29d4512835692f72a044bd49ad950226b24d8ca8114fe26c2264ca2514ea13224e3ca75144a271a263ca81098d211e53f88468ab7289453a855a910729fc44145cf94fe173a0b5ca2502d5210e5128a7510851c765128a750e39144e5128a750a25279651289e493c7289453a89e293c3289453a89e0874b28941d243a9944a0ea230cca750c31134e53a8a2509a5219e53a8866801729d40058b1f16650da654083688b7f2a042df4a8f94fe30ca546ca7516392a2e53a8b1a926b29fc61a44ff91ca13fc49a84c4825b04b44144a89826e144420c413d827a20a24d2ca8110ae2692543c22116692a165ab8b210de108c611888ee8e871d0c2604a2791b200fc46c812d031712a40c5493b825e289a04ec17101e20cd202fc09d00be24ea179c4a905e52a0e47287930da52a0669388bd1a5129fe61487a318550f3e5a284e6878f1a6c03783c7079e245a475c50f11ca149447589930b7929f611c8a77846a0cd253acb110d522c4a48fc8e50a1e0cfc26245cb91ca155419f85ca89a3108448f84d094e71a143d74a4598d22912538c47d19a116be1dd85ae94df0eec5314a6d91be0a3c12a48f582d223d23bfc77f07c129ae19a803b021929a646f828f0a1e1082533c28f05f9298e01d82fe94c3011434241ef826e07ba52fc3ef0a220b3a0f7c24103dd1f5e5128a6513320e923a3c7d9131e1f5a388c30b0e221d1a520c4bd057a0c3251fc12f02451e663cc88dc897312e4512ca3f016a290220ecb2b167e289206fc81d01be107252ec75d1815296e28783ef0b9624d427f4a5992ba175a167c8df092e0b3a52bc137130908be29d822f1381294e46e881d0c09294624f8482949f05b40b7856a949b05a40b3856a8957237c14584ab123e1082525c8df066a0a342be4a3b820628ea524c69f0fe5291e2608b5516d1291612d8cba9487290c3fd48859372036c1de89bc86f304b420c409986e202641bc44c1910a13021f0c88507c1132e44284ca90e7221443943ab910a0eaa421c8851085254646f8521026e105c4a884189267207c4994a4392fe1fe22c8c8df060e04b446f83ed0d36164251ec7bf092a122a29cc5b10a7232dc65d450b8a160e3251dc039117528e6323865e8edb238c1fd84848c6f1db431b48d3910a2cbc4368b43075625244694a3791c60f9c51ac497090907fe0ff81f90f5d28ce60689b2945b23943cf87fa9457237c09a844b083d25265ac84e70f1a25220d2c1a9034a107a513c52103cd0fd61fa88e28d232bec3488afc944b08845aa49db91c618f44ed88f68a1b14341c64a1f8d2627ba213ccc7084e332250ec7e704ee1f6a194ccd919b6218c15740bf9826305405f83289247238c49189290c19258624786ad0eb5196e336866b00aa12fc18646598cb6258432c4a118c5a19aa4fec163121127de385871311e127ae1de881d11fd279e00283368e0f1a7c383499f811a0cb2055c8e1133e12d405584409143159445085d30ae5277646f8255092a05460658420829f238c26c812111be09544ee887f118613ac39f88e102a2053c471849511ee04e427e80010b4a1c924eec4eb0e7e23840a88015002e155c3d1800113ba17fc4efc6a71305076e04081da93bb16b409385fd1305267e4cf88e093b7127c46c40d1810203424ebc53b0b75271610f821911dd270e0478330936b091c3814909862e242418949a798261a3460a499782020cb22b6c3c10ad92656313826a931718ac13549898a4a143c40c488596ee091c5ba43d9910a0f644978af087b30f64584492f95f62bf44978ae8855f33641578cda930b021c12081e7126324c40f2455f897e12d42af49838e4a192c37d4979892a0a0c17a490591ca14fc482492387f6248a4afc169006917e61dd803f0ee10afe05282be8bef17e447245f38be617dc185493780a60f3418649278faa26243eb4907811a097c03680ac91af2b5c30588d9160a2c1c0d18ae90a2d234646e8821105d233e3a580df0e8d1e963d28574917f1e2463448b5810e079a450c565066e1d5c3ef480d8f3e20b4406489f969608d45a6487192ea0cd2436c87110da2d2c5a68b43126e2cd240bc81d0f26205a444c0b50df9220635f89c48d431a8444045cd8b9a220226fc5cd113d130626084de8887110c584488587b22c2a440c9dd114116c64ee8cc08a3716c46338c7a89c31384493851b17f9213e2708bf88ebb13845fb45b18b62) (q (ReplayFast.packedGroup 6 0x1f543ad81c7164624244eb8233045d05de47081430a9a14ec53580f7087621140bb823d0c7e1f523edc703048e10ea31fc91715c1184e11e88df057a041c2a680cf019a04d4440845f083d11c602283068287050c47043338d4e17f42ff84bd0ae222c418681530bfe02d40e3811f10e60c1c3ad816f0c56262c02286dd14ee0cca038cb13103a17f42ff80b509da135c26e854b0aa2051c0298793097a01c430982d308e21a5c07b8b25163a2c9a309cb13028e15442a584dd09ae13b405a85ff0bfa12f40388291163217f446f84bd00a602d427684d709ba152c2a88b1d11c2050c47088b3103a1a9c26e80530f26153419a80f701fa000c1e983c90d2e17743ed86350faa15940e38613121218fc46f899500ba245c43d8884964f153451588e0964b054c0ad830e80e3237c459881d0d4e014c3c98081020201bc07e83d307921a5c2ee80710c6a1f540e38b2311c218fc48b8413047a07c2591c57109220ccc4c541438286112c4a04885847a221258ec8b30d4e17f42ff85710922237c5918b1f103a17f405a87930a9a0cd407b8b1d0bc52c8e591801b026a198453e873c964720742fe80b50f26153419a80f7163a03f258fc21b11d12c7600183d30d2e177431a8b1b903a17f42ff87930ae222bc2ba857312c2159430fc61f0c492c660a9815b12112c5e46f84ed09ae13ac35381750dfa1c34141828b009a0184050812f12410186052830700ea01844ba854d0875274625e89d1162a17aa0a3c5fb0c6102f60b7816d060e02f40a34a3d850628f458ac16d060d2c4e2aa82cd07662c4c27783b096270ecc2aa82cd097a17ac52783b091d304d4330405180a223a2588c3ef09112c3e34f870d12d513de2de899309ed25ae37e896b0e052c365aa84ca883b1bc420e8aa1109e302c6108a8d18b631b4272847d135a334465d88a904b6214c634836918ae061462287411566338460382c717ea273c3bf4b0b807e0ecc06a4b0984be0cd225fc4bf11c51f5e52a87d6960f30844414b0587c21c743c6877e96070fbc4874b0191b209040bd4aff854a273c2614af98e4a091c38149a7817e0d444d34a7b8bb61f6a4cecbff0f4e29ea340c5650d0213d228ec241133912c64ae80d685ef0bdc0018a80871b14741c6436986d212c257bc57103d12bd646c88df07de125c1da45e18e4a1a4c2f049698e861e32371c8f5090118866348534876302cc1d8450b909e302a202c1c5080e10142b58ad8839f073c2b442498492142a2f0c6210dc617821b1c64906c51b7e4b486de94ff059c53f4af38c5a09cc3358679066d2bbe5ff8bf5180e1e9c5594aed816a265a16ac62d05a9244e05a834a8bc31b7c4b485e08cf7244c55046798cf219ec4784aeb85760ec20c0c18111dd2b9e1d485168a4f3084546450798a2212223ac5270a0d11ae46c88e308ea11ac1da4ae58092019a55ecb21165219f455e4ae398ba31b2570c1c70c7d266e4cd8ab294a70d3c3ad43e19642144c3bf8a8707c1256e40e8a53126b25943e3423b811e03d20d8c1b1000d08be117822d138108c65a58b4d047608c2261c4c315f5233e2d888df19a216cc67088a912b521d627a85f0857f004c00a82be90e71dac10888ce89c321cc27043ab87561382267c3ab10e90da61b484ce910724d44414adf926a312a546c9351891110e2218a8c87b30f6454644cb96de132a545cb071515234e00588d28fbb126c3ee4a9b848e035a52fca9b11c9296e52d88e4908b0f4c02983108e0f17ec38344038022100a1efc3cd07bd1e5600f88448b2f008400e859683a31aa40e8471b848e1c6a2e0c7950b81109e2138cc6801f02c4007442394be237a0c3c139030d027e02a8422813b027c04e441d883a2a1256ec45d08be153250ac95d142a23ba4e9c95d13a51a9635285d90b531c942d449018206240256dc1cb00f6079a56cc07b0ad1215642a8cda942f176c50b4ad38a221312568cc6d18a2316a567c29304f1278e2a680f6828f0244079407f80fe051a03cc08b00f10f864f183e0858f0b1c66c490391721c94481472d916e1cb2566c7250d261bea2adcc5118ad13062ad84c0959714441fb84c4898f228c2634ac98c3219f22e8c2270ba11cce45c85db0e66240e31688648c230644481861091af235c5454a8f983e2a3a563c72f0e052b163c68b54923714ec17f45ed91be108448d841a8bab17542f6473999b2336c2f2846508c61ce2561c4e508fa26b23b2c7270ec92b062d88cd08bbf2fac5ff87a70bbd2afe668853508f929ee6038ab2823729ec08d8a78957b2a141108b54957702d437d418b91b200fc0c54115822a24fa55cc1b111dd2ade225844f00712ad64ae89b8885f2db426544279992109c21784d08beb2c1454544c389862bf22e0c5c10be92ace60e8a8e9533020429d49e9953227a417a4ab18a2e1862557c1c903960c1a34bc3d3073220522fac6970be90b1e1638cda955b186459547b38c321bc22dfc7b30b7d2aae5fa8c069553315c553cc1d151e31124d7c9af151d09d61398274919b24d41b48c49099e316c2588c6d119a16fa552ca81000a0bda542cb2b166a244c59f8a849547315c1304aa196d2130254fc61916562cfa03cc07910492a7634281f095133344670895b8e8226924aac95b151d0aa646f8511026e12a41fb841884eb0aa413a491991be) (ReplayFast.packedGroup 6 0x5b40528beb079a31d41e989990f4e239445986a715062c8453283a90ebe0f645968b4310ce21b43c585bd196e237c2928a2d07ea1e246288d1316c2133c19683bd0f622954266816b0bba174c2868b2912922cfc217875d10f20c4c1aa801f113e28ac1578b55198e2a845f98ce9181a0b72189c54d14d60cc41898996865b2d841e68c7513321e9c53283a90ebe0f6447286a70f1632dc46f878918a2344c29e85ff0bfa29542d58ce902d62384664850d0b662ffc469406580c2239445986a70f1616f41518525150628b41fa832d11be0a0c49e805307ea12f441d883d0ea61d6c0358a0300e203d40328176865b238446f893d0516014c25e872514561c0c2a682470d2e0cb418c81c701c50e3e397833086271cbc4da42dd8b9e222c04988a310a626cc46642a391ca1a9c3b24223823e0c320e5c223138106962fe83e4832f059451a4147905a17ec3e4413b91c233242d9896c812f128424440958b8a159449a406b82de2c52030c2bd11be0fbc1418061014a05b43a9406180d618940cb88df0506013455784bd07de24f4505828b0a961544288805300c204ec0cb88df050601ac0268aaf097a0fbc49e86250a96154402984db117a02540098079028e14ec04b81350349051e18c8845039504ee2c0813b00f601a407980fb0e5e040c2a6813514020b6416e8097078218ac38186930cc104ee141804d07de0c1c04a81471375025e16c838e812b0a0c0268aaf05160fbc02984bd060e05b451f8755025e0c4c08f851107de014c25e81470eaa0a7c317813b054601c42a680970e5e0e2c2ee809510ca1ca2189c13b0632153434b419791be0a0c1f78197014a05b43a9419791be0fbc0cb875285cf09ac09c841e842f11142238582832f189403588df07de14442a8854b0506013455784bd127a282c24d86cf00c216041478c3b051634540b6830700f601a4309805319d2059456a83d30aaa31d428884bd0626071c366805319d2059456a83c90aaa31d42a5855107de065c21a82e704a6085a0cbc1430a9a10ec198823d032e1b62366c8e111720b9c49385e30d9a1b442a68703026a1c3450342e78f1231443d38beb16c229941d4875f07b229544cc816b0a1a2cbc4e38b2b168a139c217875d17fe302c6108a8d18b631b4005886d099e21e42e7888b09ca173459a8a8515422fcc1738c4518ae31a412d85b112f627fc42485df0e3e040c540877f0de2287c590471f83360cc236cc9170f89184e145893d0a96154428883ef05b20b7434b86130ee1118666c8cdb0e6e11842c146d78b6226b465b8cba8d9f0f24145893d0c7e03942a68135083e116422f858289370a0c1f784db117a126c052816d0ea5126e1f7849b02da1d4a24dc3ef05060a2c026849b0d2e0f4c02981cb0b751a5e16c82dd137118fe17482ef137118ae11b82330669189646f83ef097a24f424445c385be28022c1c95d11de094419842178bc6085c08186848a1b08e44d585f484770c0411d853a893703942a68075060e05b40e489ec89231c7c381447599d21d02238c6d70db226020e5c1c7023e249c18385dd00eb072c03a438f85ba0c7c55a42e78602304c4cd42db8102241a035c2db080e01ac09280b90aaa0ecc028856b15d50b6e25e806b059a15541d985eb149e0ec2076c8e9066901ae3c3806b07de237a073c16514a101ae15e863d00a620b407684bd09120bac16d82e70bb601842e185bb038e047c3ea89d1117222f40e5807b11c20e3c23a806b01ce0f241e880dd047a1afa1e0c24701a503b63938c750bf6018425e86ff10261f240ba83c10e1a0ef425c875f136e0f6456a823908e21d9425e86cf0d9a1f540e38a4106260b740764471966a31443c488df19d22ffc3d38beb16c2152c2a88d150a220a0c147828b0ea630ec0b7816d060e01ec56d87af12ea104c5358cb719b200944a7823711a616044e08cc7199210cc2dd40ed81ce03b44dc4415838e0c4a1e0c6a90e4e23ea199c49b078108e630587c10be9018603083ef11bd08162b88a2e836f207431a869680e301c44f140618c7a12f403082bd11be24f4244417791be04d433080f1083d052603887fc828f05b40e481490ea9038e2a683350716000c2ee81b70fc61d1a038c15302b60c62036c101138501860a384eb09da2c5c05a8061162e1a9c2fe80b509da135c26e84eb028e1e4c40e80710e5e094c38182470e1a22cc46f80e304a61cbc25e8081020201b449087af0716105420982390d2e197436e8635032e18ac4a040e38142038c3f7807515b6177410284130b0618b44a040e3897a051c58c88df00e2094c128872f016a13b426e84eb0a96154402980a101c602843c988b3103a1a9c2fe85ff09da135c2b8817707a61a5c31a8b230c561b743128a7d000622820bbc5ff0bfa15c435384bd061a0ccc0e38adb10e604e428640e391c2050c19a80e3079203bc48b80750882250408f819708e1038e0a184bd163209440298a0111c2153451480fb122e08144a04061809a018414188de80c3237c49e828b00c201e4183816d0ea5018605a804d0d4e13b426b84dd09d6152c2a880a1060e01ec03a80610e5e038c3ed4061816a013418380750bba01ec46f88b3057a014c3c984bd02ee02d4026830700ea17742ff85fd11660af435380530f2612f42b8849100c2184c07b83d30f4a))) (q (ReplayFast.packedGroup 6 0x132c5b08aa1109e002c43684e1008a237c1f787870f12314428882ed18ea32dc25e87c917fe33a405a8c0b10ee26cc4418a8d1116316c0498c6d09ca11f4072854b08e613ac27484d11a2a05dc4d880d101de01a4035814112120664118877f0de22cd4036853a81a30f441e48461042e229406840e591be0fbc25e84950911038e5f587a717e621e45198883151a222c4ce8c5b012631146368c5709ca31a423e825b1976038c2758ce91a2a26b2071c8df07de125425e848881a3331c544406f8ae2262a02ec45314ca0ea43af83d916422cb40b28ad504722ca45a284e7133229544e38abd09962d84550884f001621b4270804511be0fbc0b7816d0f123144322851105da31d40298cb709b615442a5847319d2134420c80cb00ba039402e88df07de011428884db08e6106426880cb08a6191450081630a9a01bc05a866305ca14ec17180d080df28040b1854d00a612f418681c707de05bc3c3851100de175c39785370872038a072cbeb0ec61e9c29d832117e621e408084cd087228cc441840304f202d455d888b198e198c397809317fe102c07a823b09da01cc59a8d1505be30ec20e405d91be0fbc022851109b611cc20c84d101960c0422983c907a6237c1f780450a22136c239841909a2032c2a585510f0e0bb440e87c9102a02d42fe863509360f4c02288df07de05bc28885dd0a5603942ee80b507920f4c02288df07de05bc3228511097a071c14d890900ba2abc2668163033208f419a891711de000c47081a91636160202ec90904f2058c03584cd00f60cd402e80da8a57249c29b449b83360cc4295849a86031d8c29d830104f2133229bc8bd116622e42c088e108062aba295c4570a99136e46f83ef097a12542444439932e091c21c44cd82da05bc0358079955e029403c406f8a220fbc07a80f700de1774081854d026a106c34d80f111c219840e285a8893714441f780750662160c03582790526153409a845f08350bb646f8555097a11fc2aa82ec88a717ec47d87268873014c56380f6886b0c44209c1550619103e0e3830c881b14ec10e88e888171d8c10e86610f5e04d454c440982da014c25e88fb0a7a1cbc18683ff028202921ffc0f3061a01a40a0806a816302c441143cb810223021e2cb1f092a1d8c190831b022d0d2e47287f911650cce2e7888a865b331c2198cc886570c7c3b143198a960cca189c3b30ad60ec2176c3b3149e0ec210ec31b0642087216fc515010e0eec29f837a85b71a1419589c4855f257c183422f8f0e051a10ec62b045d0806540877e835b14bc1e88452833b091c21a4153838e1da20a6c8b906cd05262b289c9066d050e12e8a16824b270435f82fc808b0af4022412391ca1a7c08fc89b09ed045e34282db06690306457873080e3070451f4065810202b2022c63d0089018647286a70d1d01460af8152808b019403088e50f1612f403888af017a237c145893d050603041fa83f30816102420687f90e621aa458f8661043a1a1429d804b035a011402680a50a9a014418340c180c201c403288df050624f414588e50f1622bc05e84bd018228fc08b806111ca17ec318411780a6013405283070122178c2a68b1f0d4e0eb2028c0910bc5011625e86a90cc21a140258b1f043a14ec20a88af0f1618543d8804500f6079c12280eb0d522c7c10e853b043e0c441e283cb06250116035830700a2244c02240eb8bf60d2a060c1c3093502e610d80ea80e3238403883e711bd01c603088e50f1601c405e88b280e312f4032832d00e20134029806111ca1e2c46f82830e2a28fc05283070122178c2a68b1f1166149435385bc80e3018408b88df127a0a2c47083e700e20184472878b0bf620b440983bd018201940a6811f11c20f9c0a684bd0a4a1ec45158a6b0102087405c82af0f8a22f44e6411f823e238447285370d4d047e0a1894114d6103c040821d0171045e58788e48173104c08b81e50d52198a038c06500e2238405c83e711bd01c646f88e100a2094c02983cd01ea024408f84bd00e228f208fc1250c7502e603088e5161e237c141893d097a0194196805107660304470814d0e2a28fc18380b9022e0abc3e281c7117a122441683a112a6249a08bc4130896103c33080eb843a29aa060c8e100ca0184472878b097a0bb416f80c111c203ac1f388de81d70184472842500a20bbc174806511be0a0c38a8a3f060e02e419d807b078225ac35682228183014c02680c10b86207442283df163216ec40a80b50bfa047c31a834f0d5a0c1c04885e30a9a03ac1f388de81d7238446f81430a6e149451540c184a6014c470814d097a02cc1e680f502920c64048811f00d60c1c0ce83ff01d603043e282010245044608881170669088e2fd882d0445054e0a98438844718d440b40bd91ca1a7c369407191c205341298053097a153c2a980b3079a175c0388223020e02f40a1449b80d61212222c25b155231a221ac931140d0f96048806a834f059451b40bd8a5602f450a81a703390cb60af8153055d0c4e47789c5047a07aa16ec0cb03c90abe470814d0879019603088e511661a9c46f8283145a0fd425e8065015e01ac299406580ca018447288b30d4e1e2c2de88df051e30ec141893d05160a8c2928a2d07ea2cd415788df127a0a2c47286a707be02d42ff85fd0c7e16ac59342af8ea6) (q (ReplayFast.packedGroup 6 0x237c43284970bba194415f882501121a1c46383bd007e0432033c8f50a66237a028c051087e02d43cf84b508a601dc009889b007e019c46f82e905221a6c14782430fed019e01f849f00ee237c328869b14d6111c2a6853b00920ee4074806688a723d424f88ac887314ec465443788120de44ab840d11c212d415e8971159910363cf88af0ee6237c41e883b0eb6125c148869f007e0a3c14589830d3e1fcc1238a091136289c20680a50a9a11bc23b8932855f1fbc157441d897a0af44db408b8c96121203bc08b00ed08a646f849704510de64ab88df092e0ed2114c37911bd026604c86ee832f12f40cb42258f2a089411488ee8827192432f440988120a0c46f440d8d3e1fcc5048247103d0f1e25e83c6881712fc25a8629106110264ab8918880712dc4db43ff8c520d8a068c0d111c90f96123870d0bf223621f0c69515290dce46e888706e50f265948b4512910f1e012819711b10dee147837a878b12e43af8af10bea2cac2698ac501ed0e46670838d8e8226921c5c3af07610d2e32585ea861f144c4b4430190aa3362176c61111b10b9603d80ee85c729944cc89e485bf237c1f3869b059d0a8e6348abe85330c3c4a3831484b320b453d41b5836a1f0446c42518bba180c079423b8d4e1fea11cc8e5115e28b2118c51d11b1087604382410bf1085e52a8a6513320f82100ccc9119e23820a8c6a913e103de25c875f15e217d428b8619157a2c8428984c1150e1d0a055c6a911f5015e47084b50156110418b830d00ae058c08b40ed916615e43ec862f038e10da012c2bd0049039615e802481a314c42c040458d360a5c2204025804a2394022889b01da0182022c02511ca1a9c022872511f5017609a844b0835011601288df008a0fd41f388e10f9d01162ff85fd016a03dc01288e50f26237c022849500ba094c03681510bfe17f44728217016a094c0368053092a23943c984bd11c21344224844b01ca153406889d70722178c14c83e50cb905463b183210a7604d4512834b0ae20544470405d91be009402e85ff11ca1e4c2fe86a70b5623842d98495008a13442248b350f4e03dc53283a90ebe266452a816b0a1a31d45ff85ff11ca1e4c2fe86a70b56332465b8b2107521d7c1ec8b2d16522d142738a5510ce21b46898c510f1201842a28ad519d2271c5b08abd0de210bc55084e1109e21f46058c211106222c04988a310a60da40c2874119c2334423e84e518da316c5468adf18762bbc0438a230401085e2b880c10b5a1d6443941518d36134207bc05d0bf60094472879311be011425e880d105a204c24a876f006e03dc321864114160fd41f387bf11c20cec45787f90f620aca07bc025054501760a8802511ca017450183cd00a603dc25e80b311be01140688217092a237a10bc13511ca1e2c3e7806107ea289207bc8df00a600944728a03079a02cc07b8103020a055402284bd11c20f9c1e386a711660eb420d813501a106be58f811682ab124c2a782450719054602e802511ca18c202ec02511be01741fa83e711c21f3a077c1371435017601288e500ba1f3c41e883b0eb501762fd88df004a239405a80ed00c2149445984bd11c20f340298045126e071c14b88070faa177407a825900b903b6012878b11c90396225853b14c61a6a060c8e50ae20302012c8df07de12f4012853281a303dc068854c80d304bc3304025804a1a4c076804500d2237c24a8763004a1aa428880e504a60f1458f853b00da031c06482f481cb05b40b780e50f12314429f8c3b00d22fac5b0816515aa0f6c1ec800b01da29941d48239165e21b426787a716422ca45a284e7085e1d7443c85cf1116011446f84950ec60c6c1908a811332293c63a8025166a1a9c59f8d1516aa2a845f98a33151a316c63684e50b9a29544e386f10efe1d145598c4518ae31a412d8ce90dad03b6034804511be191401284bd0d260c6428885fb092a1aa41f781750816154424440e580d2011446f8645004a1a4c24a876301ca091c18c851106360c8435483ef0d4e1a8c0b984c50eb61544000821d099a03b2072c3190a22125435483ef0816154435384c480d30394527816d045e014c3cb802511be0fbc02284bd0a2203bc068830d0282029403583ff00d2096402e40ef903a0f4c40a863681cb009434988df004a03bc0a883ef0a2203943c3881d07a6205431b415194020fbc0b6816f0c8a144435486a70d4605cc262875b0aa2152c0008079081903be46f8511004a1bd440e83ef0f0e0394407863681cb1aa42aa84c50d4d00960128a1e81c7054420c4025804a237c1f784bd0a6501e603c830680bb03d41c58251020e040c2a681350832106c02e858c81a3104c500406587060dea02ec45f035e06ac22e854d00ca0cd2012c8df0a22114c1f78045097a191402e80d1004a034402e88df08a605bc322851100a612f440e840914020c3405a814102aa0ffc0358aaf0e5e01ec03487030716091c5024025892a2774268876302c614ec2a68439016a009424440d182da05bc02e853f1876114c53283a90ebe0f645908b2d02ca2b5411c8b29168a139c4cc8a55138e2af42658b611542213c005886d09c2237c3c48c5105da31d465b80e308a60f441e483d302da05bc02e853f187629941d4875f07b22c84596816515aa08e45948b4509ce266452a89c7157a) (ReplayFast.packedGroup 6 0x15e6470853107d2259a29bc9bf066914ae05989b88a3b1efc518450d8d521432289c8af08de25fc3fd45078a0e31aa286c4f10ff514262aa84fd859a0e2a26dc6a90d3e136a27bc64311d90fae46f83350d360faa276c7250c1d139e14883b489bb009446c438b867e0e2a03bc54d00ee0cd226dc2411289028625c80a086af271c1ab88d880bb237c515893d00b9135e56988e485eb234414882f4875b14441d688e489a70c2c2d180e08887110c57d83d907b62b5c56a892d15f904260848608837b236433b81bc824b0af409242e78c820b9a187c30f01ed0ffe0f983fe86270aec1894095812a23721e2c9e1078901be0f9806e81cb278407243c7878e238a266cacb11c9100e4e888e2840b083c10243bf8806238a0cbc19711c5030e38680c2834f12dc0d3405d80ba237a073c0e711c509261df8248898321ac39644b39126239203ec34500f90a263238288883b107447144ad8dbe1b72128c72f04a101c61f98070881f0f4c207449b83862b62168c2d112bd11de101887286f30de4631446f8e462392230c20304222394457861a88bf007400c81b486bf206c1af419192b6237202dc41f00b60642229c8df026e12a42ca444191c617ac4948488887b12541cf443b804e157208ac11511b910e643484f4847708ec47240a19526028221bc28b0ddd108627b88e4881b22bc3ef440991c21104492843c87d70a342f6437998ca0764284437382ca236202dc05b130d0c9646e828f0d3904561408370821f24fc08a810f0d350bae08088aa8373127c0dc41ed838a27140f642e98dfe25f437d41cf8c020c1a03ec07d039d0a4e24a8a668277149428a881881b717d43e088d681432ba446c8ad50f822ac2028c4ad09662572023c7ed0fe223c2019c6a7008e236431e88c30066083410785a50e4900ce02388d90c7a00cc080808110521c941238abb087500ce3cf80330ae2049c0288c5116c2011c56a80db15d223643e0863d0aaa295432f8a651332271c0728bff07b60f6457885f5165e2cac5a284e7085e213c60589b3001621b4270887711061e7c26b84ed18ea255c46e8c3b0f12226c546888d11be32dc10b8c5b012626bc6368c4509ca315c23e8c6904b632ec669896f115204ec4578cd919b60ca4163886308ca084c024862d11420af429d80a0827704ec6638ce90e8212641b485bf0e76337442889ff10920ba458f872505250ba62ef84b511be1c9415e84950a7609ac55d8909020618fc174413b999a33743b0849906d216fc674873a806731445b0804715aa036c57488d90f8218f42aa8a550cbe29944cc89c701ca2ffc1ed83d915e217d45978b2b168a139c217884f181626cc005886d09c221dc4418c7511c233240198b35160a26bc56f8c5b112204ec02388d9143e1c9447d8829048e238425a84d709ba13b44ab808712ea237c51180448277237461d8789188a31b446f8cb718ae139426f85b318d211f4451825b19a232ec670813b0ec212641b485bf19d21cea174c42b084102861e985868067237c4ab84dd11c212d44b38045003a028427684eb15b21fbc174808707d6029401942e991c216cc6648c5116c2011c56a80db15d223643e0863d0aaa295432f8a651332271c0728bff07b60f6457885f5165e2cac5a284e7085e213c60589b3001621b42708877110631d446e8c3b0f122a344468c5b18da13942e688a305d21c3410b89af188a315c634825b0b62334467488e10b6633843a0849906d216fc39d884102750ba646c8828808b23840228334852725dc11a88e911bd0a2635684fc84d7237c19a828b0af9079e34f88c4836f00ec08180d481cb0f1455040db808e236406d80e511b9064e4e781b481db237c141825481b7011c46c84eb09ae0eec04388df051e03941b8405180a2135c09c8a6c8187091c04381e680a3014426b8a6c816324241888049009e0cd4149830680cf094c036405791be0a3c4ee4051808e236426b84ed00a2021c03340518162021c02b804711b213ac26b89570d4e014415e83bb06e205742a6872511f602d406c8a9b05d6282c381405191661a9c25f84b511c218f431685e700a102c6043805709d6135c1b940338a9a011c46c80a1066a0c1c01980db048e20a2033c63d01862884123870d03d50196416857480af1a9c058804711b213ac26b84ed0a96154431e8193048e1c34043897500ca091c276804711b21c3426b808712ae1554101820f04221e7c27584dd103a116c31a81b70e9621cc379881504d6071c40e8635102a1ee446f812f00ae019c3e988e1096a03b2135c7d1112901960328abb0e49019615e83bb132e10ec3588107020a0a2403281248327011c46c88288163011c46c80b111f61c9202bc1cf0fde019c02b40b1808e23642fe875b11e609ac3134051952a230c39285a4808f014446f84d709da03bc028842312ae237c24b83b502be102426b84ed02ee020419a807b11ea102400c80a105d2237c1688033026e125c1208193008e02c2174c07b060d0afe045865e84870c944e240e9848222d203bc08313a901461bc805111ba0a3c46f40678f3e27d2028c95706f2102427584d709ba13b42a58551081a238425a843700a210dc276840906f2255c20688e1096a0a4427584d700ce18bc05a889b0f3e01dc0748145039e022403e8687057a10e2074c8b30e4a))))) (q (q (q (ReplayFast.packedGroup 6 0x17f42ff857111c622bc04b82110d5a0ffc0f48139141d025e47183ef0066003406187ef069622bc3cf82b70bfa17fc2b880b50eb618d4000875908ee0abc13e88dd11b2009c164809704ca20520bcc40d0ae6071c3ac85dd0eb616b432483ff0c52049c0f48139083610640ca8493092e236430f857706ee24240e785c302f20f442d483310e5e066c38182470c9a07b433589390e7a21a419b868d05e227dc138835e86ef125c46c8493032a12fc25e84bb0b520cc4397866b0c9a1c0a132c8d905220ef43bc82650ca9030e457879f056e17f42ff85710522238c1f78033001a0d3c00b875b0c6a1d6423b827d11ba143c11488d90c7a009c0e48847025e128406186550ef213f440a430d838a2c7a0e7c30d009e073a114c229055d0c26413882b00de17f42ff857111c60fbc019800d092a1df415e877b061200043ac847711ba143c5348a6d027217b409e883711ea217c42e88d913ee164a184c8e30bfa17fc2b88291115e1d6c2d681e904aa04e4144406f8bfa17fc2b8879f0522238c1f78033001a22bc05a8495057a1d8c190831b00de0f4c35381e906ee09544ee81390a9a0f1c00087590fb2177407d804f06120c1c051848a878f0a243ad406f8522238c15e84950ec60c841f7803308a21e7c2ff85fd001a22bc03783770d4d01be457879f0bfa17fc2b88291081a1d643ad85ad03d2095409c806e86ef12542b8829107de049c0f487b511ba0eec1bb41cf860e053c0e7437791ba2774534851d13220dba132c8dd0a1e091c386808705d609941b8805909e621c2023c7130e1613d402388dd075e0cfc0438376844f0e6c26e421387f2211a0f4c525131218ac46e414d851e16ba03ac2d30eb6232400ac4bf0bd9003600a800d00ea23743c588af0bfe2abc03d81e90ad213bc37988df029a0b4c4018213078e1c8a0a6c07511ba1e2c457833b0bfe15c43448015001a2abc03d81e90ad2136446f86f511b21bcc39488df0dea2364353833b0ae21e2c392862d0e3e089c09c814d0eb20d8a113c8df0dea2364353833b0ae21e2c471863d0e3e04e41b18749004e0af433584bf0bd9084e113821311411ca601288e283d301d446e878b115e0cec2ff85710d121bcc35381e90a4a237c37a88d90e521cb419d85ff0ae201d446e878b03d21494457868911be1bd446c802511c51cb639288e30b1618f4316871f0ba604e41b18749004e19ac25f82bd0bd91ca6401807511ba1e2c457833b0bfe15c434481e90a4a237c37a88d90de6162c2e98723004a238a391c2d3067615c43c581e90a4a1a2446f86f511b2226444b87250c7a130438f813905120acc3f087e30bda12fc579471f802a0034557807b140e20a203ac07d001a004c29f80b500ea17742c546f5802a003455782e48de700cc47146ef81e2198236ec2350db91b7e36b805a8db3213445f412d91ea04b2173c2e70daf057c20c4043866a153402185d68ca7009446e459d91ce122447b84bf04e50816108859d04091916020803f0ca5141e61e884d0a0d120e322848287d31ea447240d191ca14441f481c501a1140628a841d00660fec28046d5951e2ffc3c046d387660ec2201c0010805045608a88dc8c3b117c3488aa4864b23741dd83248553237c00a82830551000e30e800313211ace12086b28afb237c147849507ce038c2be853b14dd09be05a86fa84db09bc136855c817b23943c580bc8d9f238c15e89228cbb125c32e46cd97fe1e9c43e439188fa0e4235fc72b116e21ac419411587760452358c103009203fa34bc4bf0cd50c9e19382428d2b16242d545458e6a20bc14885448d1f00fc24f83b3058a1e12343c5ad0825198e57487c10c6116061e4842e89f71554409441d89f6255c2c040e791c6039c4ab841c8cbb0fbc27340a181421bc2264c055062111263ac8710881329944cc84c8852f238414b84490811190e28883e91071190643b8bff18150b26164838a8c77189c0a1463791c612f42e145178972145a242c8e3093e121207ec07301f918c657885f484f30b0c13c46058a422c7a2c1c8dd0c0a20842c141bb80be15340ad836e81ab03543c281ba8c5722bc3c588948c4b18f43258a3711b1186e46e87870c0918665a18b588c2b0eec46e83bd0f26204a073c8e3097a0af407345138a262392306c8e3059a1832160c5db105a0b021c0cc630702319208ac8dd010e145408a423991ca1ab411c46139022263c407418b91b204dc0c546118a4a1444210460f877600fc46a424d84fe2b3a115c22b042a093445c81488a931e2c3c784d6827b15244714129825204f222ac4bf0881114615e89da840331443c48c5718da31a4272825b0b9a0802227c44f08a211544ae42d585aa2382304c23911c1147646f89a9092a00dc041851c8723334445283908aff12542bf46038bf623ea03bc02100ed026e392809a8c03008401182bd0a760a5c25a890884f71b7413d86d48bdb238c24a8b108bcf1494290851111ba1e4c21045c58eae1fac3ef45a18b4219cc2ae45c391c61fbc2f544c5898a1e8c03245bf838a1982032c5db117201922ddc089010e1e6425341bb83761edc17d45a995ba25720c0c199030116963fa800306f115862b8823887d715841f541a1917a06822d1c4070ad504b618387bf02590996146826506dd163647182cd1245160e3e1808901a5) (q (ReplayFast.packedGroup 6 0x198c56b42fb87660bea228c8df060e0fb409785948893027c172433795d20cda221c30f086f2ffc603442b879a240220ec09100a6153405785e2882f17ec406440d892a10320cac31b0329103618d828b05f1102e66384c688130a440c8440391be0f9c26843ff91be125c09b84d1082e0fd41f3852508de2382146c28d0bea2a2c4978516840330ec46e8c4518ba224410043f98d2627ba1ecc00314910bee01d82fa878f2b2452382cb078b08841b943ab8bea26ac13e42a98f6626ac15443a98a422612197c7e50cf21a0216dc5250c35090e121832f0d09090e12182da87371eec01343858fde1c5c18343778a6207142804373966a1eca1b1c8e3093e1b8a1afc8ef138a17ba1abc41f127a106a1a7c0030d4e1bea1a0ca6901c6227213ec27d0bea2a2c4978ae6866f08a45788a8b0cc62b5c5734331852e2ab43e08ad684c7219c1314265855a0abc436819b04c905ae114816a861f308c546430998462b7a181cc2311050bc6427864085cf213c60642e18eba190216cc75d18190b565ab84ca85972d5c55042c988862cb215bc443165d002e221800a85670f6459642af87b22cba156c3d900150aae1ab867c85530d5c378429786ae2caa146c4b90c150a1625c875e84fb0ea43054277857a15f213ac1e10b7501ae16c806a84e3158447242698be6134a102c3c5061d080e15d86d283d32c0c47141e38c86239205dc3b30c2901d605d8074834f080c102418b948623920bdc41d11c905e600882a8829f0fd428640df834e238a06dca5501b6053c06f818b01ce23920a7c8d90d261c9c2fd88fa81b72d8425c875f07b229940a7899901b605e41d58693085e07a41ab89ef15ad037e25c875f07b2073c5f58ae915e2036c0bc8b6107561a4c21789ef03d22364204803f048211a410e88dd11c609c4325864702f6078c3b883b304d2037a138c6930ec909a62e0863483171a7c4f7818b0972235a0c5cad707b60f645b081cf17d605e41d5842f03d209a405a872511b2090434f88fd0316237a134c2690e4a236433388dd0f16175434f846911ba226c2fd8a39103a1c0436189d884d32b5c532899914aa0d5a131c86d04c5099621783aa84c716041d5422987521d7a0f6c8dd067a0c920f4cb2f16560f3a0e7cb61099e073c005817910da2cb459081e903da1c9c349860283db12e446b41e994ca0ea450f88d6839f0f6425c875e83372cd43c6861881bb040404180dc832b0a2c3b1417980162cbc436414f94ca26640b541278a9a0372061c8e107ce0a5a04fc5250a2212ca04bc5d1029101fe012837280eb0d0403f406f8cb22362035c53b05c2038a001c8df0bf6000a006c63d0c96243c46c4003801a238c0018097115e01ac2fe85ff0f3e15c403788dd0a1e01d418585ad07fe04e453640758eb228bc401827c80df22bc4718003001a025c03580b500ea17f42ff857106a20fbc3b98511038a2c7c061809f029e02d4457800d11c6000c04b807500d617f42ff85710ee614441f78351038a2c7c061809f14ae236431e87e700661e7c037828d024e200c13e82b30ae6071c3ac86ad07fe18a42ee813905ce106c1bb89fc829f021c2a68a130669049e2b883ef145e205418585ad07a60d3c1ff86290272106c23181590abe073a061c3bd103a29ac24a8436813f02d4457800d11c6000c04b807500d617f42ff85710ee614440e28b1f0fce0fbc3cf8351052a1f1c43f808904ee287407787d907a623643ac890106160cd41ff862902721254173406f900e20041c588dd0fce28743e3406b91c60fbc019800d115e1a9c316872500de01ac47180330e7d01ae471803300d612fc2f6406f91b2125c1cd845511ee0e14139866b04d2027c2d382630bfa1e7c09387030ae20aac18182750e36268c36088f500020d8a035c63d0e4a18b400188af029e238c1f78033001a22bc2fe85ff0ae20b54061806f069e01ac31b414f84ea20ec41e875a80eb000c47183ef0066003445786a50b161a9c31687250ba61cf42ff879f15ee15c404b8075029e18f40bc88e300661cfa0bcc17904ea12f403585ea82f30034471809707de00cc25f8495091101ae113806b050a23720a7c7250c5a236424b839b08aa23dc1c282730cd6027c15685a70e06098c35c83030e3501d600688e30006025c3cf85ff0d4a2bdc29285710b16174c392862d07de00cc457814f001a238c0018097115e1a9c39e879f0bfe1a9457b82f10a4a15c42c585d30c5a0fbc019806f0eae01d43ab862d0d4e0fbc108834f08160ffc09c841b10c2216c41a886910d610ac0e783d30b8a27dc41440758e2201d424a8410829f236424b839b08aa23dc13a8229029e0b2a037c00d11c6025c3cf85ff15ee14942b886a707de00cc03780c304220ffc09c8254818717fc3ad844905a6100c3ad40978bfe0b4c3f7820514a501be316863d004e1c9433584bf11c600cc2f64003915e1e7c18482b700de17f42ff85710522238c1f78033001a02d426080c30fde05e406188af0f3e0adc2fe85ff0ae2238c019800d016a025c00180010eb21dac23b82af04fa237446c8027059218f440a877704c9000e471800d0fde17f42ff85710f3e0a441f788af016a1d6c2d6840b07fe18a409381e90f9a04e42af87b50b16106c20c846310c6119446e849708da000c46c890d0aee14fc53085be812f) (ReplayFast.packedGroup 6 0x21b427082f1196e237c3e08029005e2954234899917ea26bc21b8c0711160c240498c5b18da139423e89ad1976096c6348c57188e03ec1258043005a00a4017808701e6076c080835d01b103ee59a8a1f1642210c4e780f391be0eec14784ca80070804125800313bd011e125804318a22d840b488d902de2b541ed8663055e12e42178ae9001621b4270864b0a2e0f041788201005a00a401788df07de2b5446c80f3008e11a2079cbf511be0fbc023899914ca295468a8789196e1f045b08bff0a160e2c4d78c75086e301c44583090126316c63684e508fa33a44d68cbb04b631a462b8c47143e2c840798d1507de296c1a985b90b1e0d6c4dc8cc70a5e042c1228107053a131a079cb3510860a944e783290815011e2fd82a3045d010e628816911b205bc56a83db0cc6192c57485170782080465b82af0972002c4368b61085e1384125833911ba30ec3c3878917fe1b342e7888b0a16103462d8c6d09be03cc65b88dd0f12314461d8b6102d223640b78ad507b6198c15784b9085e2ba4005886d09c2092c36685cf11162ffc28b83c10a16103462d8c6d09be011c46e816911b2192c19c824b11be08041f7802d005600bc00188af141214440e28b1f098a091c16c81a70b5a23ec0ad865f041a0f7c07d8251008609d421a87af095e12ec10f831912b9056e19c85710d0e0c2c144862907be04e42c3804302c6056a023cd15008e155463a822f19d211a44d8404782de011c3958cb711ba1e246288c3b16c205a446c8ad507b6198c15784b9085e2ba4005886d09c2092c46f86cd0b9e222c5ff85170782142c2068c5b18da137c1f7802d005611a4674825881e72cd4392862d11720d3c6748d15083615540798065028503ce6748a5511b2287c5908bff196e237c3e08b6115aa29942348999135e311462b8c690a6a11f44d68cbb0a36212442182a5139e0ca4079441b8f12314463a822f08d226c20adc15b0835069e3b581a6898b1bf431c85ad0d5e18d40d3c74b034d011e325833902d205bc12588df040223743c38c3b196e00b40158029098a17ec35f85d119d2011a262c16911b232dc46e878918a230ec5b0816f15aa0f6c33182af097210bc574800b10da138412588df0d9a173c4458bff0a2e0f04285840d18b631b426f83ef005a00ac2348ce904b1128628881ae84b332dc2068c5b18da26bc6228c5718d214d423e8d1511be26c463a83cd0856175c08082c7098e16e466340f3935e311426240478f122d8446c8ad507b6198c15784b9085e2ba4005886d09c21b342e78c5111160fbc2c788bd0b72331c29781c50a2213fc3c38bff1a2a145c1e0850b081a316c63684df09a631a462b8c45135e11a42d084a10bca21a4263847d01e613943828c75008e0962269ccc70a6a11f429c84c704b6336439b832918ea02040aa83930b520362262ccb711be315c634853508fa102a079c83909ae34542dc8cc7098e11f42728c75072e097426280f28997237c28783ef092a015c48d44b98792287c590440d8f4e149a1e0c7c1155a10321c6c8690cd50a8e48f83af0d521c9438280870781080612588df07de05a446c802d00520a8c10088dd071a155448f83af010e0f040a8438d98ea33a41008c3d16c205a456a83db11b205bc33182af0f822ba428b8aad079e10bc005886d09c2103417885cf11be2374125850f0546345466488e117fe142c62887a711be16cc65b852718b6224404988a3071a3384668847d09ca31b40ec8276881b1f045b0847b143d0e461108a46840305a456a83db11b205bc33182af0f822ba452a8517155a0f3c005886d16c210bc27082a31a2a237c47085b31992092c65b8029005e192c265855518ea33a4100822f14ca11a44cc80e505e22fd4173843717ea2ffc4d78c0718a20c243c483908403155463a8a5511be23643e08ad517d628341708c3b0b9e237c5068c3b17d6145c5b08bff081a1e9c52e85270402255423d867b090615e453284b88997237c39f88e08723316c4468c6d012613941c844b98226039223dcb21078d0a8e12582a311bd11ce4dc85c70a990a8e019873f11c1092e0b488d911ca092c41440c391c212d4061424b84962394353424b805200b40b488d90cfe092a138ccb711be0b74426825b18de32ec561424b91be132c017824b04e212542444271899e237a125cb6102d223643868b2102de2b541ed866316521f045748517078e192c32f821717ea2ffc60382af079210bc17389af061230ec6228c5d04c60bc421b88dd196e12e446f84cb1a2600b4015802f067211cc23d8ce90546344c46e8c3b196e12e413888e511ba1e4c46f86110cbe10d407d854d1456092a151c8e1199216cc4518c51071a1e2462b8ce118da0a8a138cc3b11ba0e64138440b99d21cfc20544cf87ea0f9c30444cb8c960ce425a824a89732fd45ff89af180e31141848c5d1122137c3c48c6c84e3314463a87891361092e4708271041e17f404d40fb8bae092c07d44b39456292a250c3dd091716840a444838bf61d9a23bc0870bd10b66010801f0032091c38681168417066c59083c884132fcc16c40f38412082c079446996c223643e08ad5042e287a232cbf50e890ed624b83b485bb1b6428340f191c6282c4ab8482819f03c416e40cd819e033417f403d91b2059424f803c886f10dc1814463851a))) (q (ReplayFast.packedGroup 6 0x238c162813c812f1cac2d0851b012d0fae31e872b09150f1e1e388e486b3143447142b98f4e0e1a0d0c03705fd03761dd803f01ba12a42a088bb0bf228ec1f6859107d60d6415c4045834201122bbc6b905e90fde3c385d0829b237c2878a31029a0fda2b4c10300760c84572409595d21c744a5865d0129158646f8497026e1b7c167404592ce01121f5c10302020faa267c46315d22794267455f94ca0cdc57482e3099f133c4d08a9e8ab7110c1ab454b83fa1ac229cc78915c514d62bf88e2823f23943c9811e84a309442d4450d87de04f2260c7bf11ea04a2221c475196e25621dfcc57077e13942e6826108162b0422142cb948e1874165439194e213f2005c2c900150ade15b800a87070e0c15b437382c60ada165c0d507220dcc165438792560e1c3c4850c88cb20ac26042af850a05ac15784ef13560a5a0b7c46502dd14a65ff8aaa86071e24181451d8b66331c4ac451b8cd2258c1ee4485857a1212221c4fd06b6110a286cc3d154d132e32584ca8a0f256423a450199ba1402282c0d5078905de59081770749083647281f304190e0e142838308c5058e19b822902c511d667184748a03338c3b0438999c20e221adcce106b513f6670847485cf2fd4173437199d20dc21c5cce907150ed658383b489e7173c1da43cf960e222a181c30311190a5e14b83ce89df2ab41e7433187ea120217ec2470df905de198817681730bf405c41a38662068a17ac74f05e9110617e8a6a8557110447142a98556239203bc01900ed028615480a0866305ac19844dd91ea121226cc8e511361a6424842f585ea1f0a025c04b13ad0e6e3388675073505ae0b5846288f706cc55c41a388f6068c1d24441896a0f9c22044d38d2a2392267c297167d131e2e986e50db503e639780f8894b15542c643c78a0a14a40bd43878ab60efa185c6e90dd90a964e782a4855715541f784fe84a3237c2528419083e057c22c833483ab0a1459082b315aa0a341e48b2911b2131c586825103aa0aaa11bc30b04ba189c2564085810a08dc1c380ac874b2c8456a828d1652236415583a5148e273c59083c7148e0a96152825089971a9c3b244c796422b241e24415882a1f52262c8e3006607a21fec8e5196e238c674855507fa31d452244a7894e238a17ec495057a0a2c18d82fc811b023419a44a7896a28da106c20d0d5616aa24ec6eb0b6d126635481c5142d0f1658683c505a90d961b2895082ef126424e817713420aaa24ec39109332cd459f8a4715fe0f1a231c28508c5124647288b309210d3601f834c89231e2c2de447d864229ba239ca6513320aaa1c1c473051901963ce806486fb0df41c188ee8837212420d43fd996e0ff446f44778a1e0dea21fc72f0e0510ae059842a82cb237c0b288e305f60fbc0ad4165943e236446f88e302ca12f42994077803e01da1fec3fd12de1d041ab843f06d111ce4d5863088870d5c1b4416b84fa26ac0b5443f89320ffe45383ff0b66331a21bccbb07f9106e634851a881716c445243ff88fa22921fec47d19a50efe62e8c6e876b316c44742ad855a21ba1d5c2ad10d9002e005886c8717344c42943899a26215a0c2cd1303090dc668a885286b7345442b43579a2a06121a9c3d30e5e181a197c089094d0c9e21183fe808f011c472430f8fc20cba12dc69304b5069e0d388dc86130ed446f42fb87de133a179c47711b9090e19382428493152c12442138426237a16ec35711bd0aae1558297851a0a5a15dc241026e02040e28511153905ae0b585f4856b173c44640bd91ca22cc05e42a38bf602d4036428980ce0cd213aca5505c5092624e82488397072c29d42518c461a44128427191be144413588df0a2228aa12dc709092109665a686e9169502fe0118021017d09464f381b4843f22f421f4201942630ea0ddc03f07760a3c307894305e5069e40e861a82ef2b241c8416f8daa31120b1caf10755046645c811882b71a7c472410b85760c8417d4107987a149a07dcab3061103ce285840c81b3318c1c48c6481572fcc05540d5955a2b22055c2e7088501ae47183fd077d011e2b887ce8087238c1f7898c805f2374147850f06e100b646f869b080500ae3398782800705a446c816f15aa0f6c33182af09722ba4005886d16c210bc270800317d60b8446f84950402092c1f78cb7005200bc32587250a2e0d3c1e08d1517e628341738437187600ac2fd84690e8a0c3c4ce8c4518ba22440168151048e177c42682dd18de14d426f847d19d209c463a8555076600c4205859d0e7100b60b488d902de2b541ed86630c962ba40178029005a092c10080030a2e0f045b082af097210bc5f58bf305ce237c3928a0d187600ac2fd84690e8a0c3c005886d09c20b8421b899d188a3174448834f1a2a287c288849507de32dc0bb8473076631d40498ce90bbe09c2015c16911b2192c392802f005200b412582010006010c1a7862d143e237c288849507de00ac19c8175013602ac4cf879102ee03541de83b31026203c1e982b500d60c442c38479117a20e2021c8df000600a40178a0d11b9000e001824b008600b4014802f010e0eec4dc877111be143c1f7849500ae0a3c0dd80cc80072d840b488d902de2b541ed8663055e12e42178ae90a2e0f041258003008e15545ff850b045e29946748c751a2a1e240218c510016) (q (ReplayFast.packedGroup 6 0x31d42f0878d166a037432586470c92003426286350002154406c8a550abe291c1788133198e06941738099187a20743098bff016a048462880db19b21cdc19485a9010602b403b409982ca022c04a8733143e236416886a501ba192400088df07de003452a81a50266331c56b83db16c2299419b826515d20dcc0cd842f0f1a266459a855f148e0bc42f0864b0492125c2a880d9098a053463a8c510131064646e881d0f0e06b432386490c6a1d2c40a87cb032106b646e8787103a1b8423287250d261c0c38786b70d720a1c3a7843904e506960b2808b012a237c287873313321c94349862d095a1b9c53288b9098e287c56b88d9166a2ba45b08b050986020c1208137155e07c2099ca1f11be0fbc06e864b11b212d424240dd8116025439286930c5a12b435d8702815b0d74056409591c6238450f88d9096a0fec04a864b0909036646c838101b21694099847b05d9025604586930e4a1c0c46182e90bfa02543ce86bb046d025647088df011605942f0802f143e2b5c1ed8b6114aa118c1328ae90706066c217878d0906266459a8a65099e291c178814d18ea236465b809511c2237c3498725143e2364168826f15f2037204ac8dd187620743c4809517fe1dfc07983ed056a14e404984e502d200cc367414d91c60594045814d0e4a1a4c31684ad143e236401782cd0aaa14240d2864b03d2237a0d2c6e10c5a119450f88d90e4a1a4c381870f11be0fbc0d8414d91c6238450f84a511b1022e471802f029a069446e881d0f0e237c1f78497035a191c31e81b505a61dac31a88f701161d6c1eb846b09f61f2c20441b5835a18f4323864b11be0fbc0d288dd0f0e00bc40e814d001a1554407875b0e9606443f482410a22076c2b041b191ba1e1c22a866b03622bd20d6c1a5005e1c9446f83ef029a125c34988dd0f0e1c0c27381ad0d8a231a0d8c291061e06420d6c6b50d861c0a021c39d0085069610e814d91b2287a090caab01c904665ff80f281f7137c08c40e58f4e03ea04cc2e706662ffc04c40db9256139453884fd06ae0da41ad88a301261e9c1da40d18aa212ec0d64099955610341f682b918ae1394130814c808b0d6c4ac8044808715545268042808b1404022402f813200bc26c409991ba237c0dd88d907f100be0d8869311be06ec46e81a501a200bc0328412805f00bc0d8899902ca2ba4471812114aa0e0c4a68c7509d6237c0dd88dd0f1230ec24f82bd032a314450f8ad70f1a1e9c06d8beb16c2299414b842f05c20ccc65b809317fe2974293892b09ca026455380e50d1503460b28ae911c6048452a8383005e253463a84eb0362237c0dd88dd0f1230ec24f82bd032a0fbc6288a1f15ae1a4c3c687a701b62fac5b088e1199212d42d982bf14ca266414b8bff085e21f419980d101cb03945238b350abd04860d888df0376237447183ef02ca00bc50f87a3007e1c9434982bd0d9e02f400685ed11c21c0c57c84bf15ea18b423287090e1e19ac1488121014a0c3c1b1858300c625943b883bd0f8d06c650f88d881a302ac345892b154e139462b80d082d3238466485b30369059e3108c5118ad034613080d08233228c31081b0817b238c20386bc805f287c46c88e3093e00fc46f802f0c9608c2017c8e302ca00bc50f88d9007e127c15e81690e4a02f40b386930e06096c387862d0e4a1a4c3c38465095a046435c86b704e610e417a4169943e087446c416791ba287c10e88d8817b059c05e8a1f11b206ec46f40bd817a23720b3c8e311c212d466482bd02ca00bc50f88d9093e00fc39286930f1a2cd406d8beb15d22d8436783fb0eda1554019897102d2059c15f8c7514aa09bc57c854314ca0e0c46e8c3b1332066c267842f148e0b8405588df196e16cc3c482b50126228c1b8836906ae13f453884e518a224aa08cc1190f0e12b42b286b70aed03462e68ac1081603420dac8a3036329c4068c37101a105362e68ac1114e0dc42ad8368805f00bc471411f8006003a068c4fd008b0d5c1b4402f81a200bc3c3812311be01140a681b4808b18f438680450e5617ec37f404598a2059401780d10e1a047c472818d18ea011461d8beb01b62d845748a6506e60cdc25c842f05c21e243d38999037206c415a8cb7012624ac27283fd18ae2a9c5ff868b078229544f241b9805e0344386811f11ca237c1f7851109fd06d646c8a1e829b00fc1f782411232126c47c40d181a2238a072c16515d226645328b6101ca117c15d81b481a323840a680d111bd06c65b08373097210bc2938bff14b906362aa8202829b00bc470869f1136237c39f8033092101f602a81dc808b238c15e814d007e06e418f831d005e28641b6836106d60a0402283bb05a20f9408f88e500fa09240e68633078e15441a6895d044a093c11f81b0829b1a4c46c802f008a1c3408f88e500fa0af446287f30e5e0a8c1dd88df092a0532022c04511ca0ddc4704045808a06ec46f4045808a236208fc69f07b2047a017c02f11c5026662b83fc805f23741dd82bd031a026447288df010e00ba0d8c49f027e072c0d8409991ba1a7c3cf88df051e125417d88eb0131063646e818d11ca0ddc470418d91ba011446c81bb11bd011634f88e10f3e063425a82bd077618f438681e70e0e2224397806d11be09dc147843d00890fb655587a7154d0cae251832a827b) (ReplayFast.packedGroup 6 0x172c2ff825d11ca15541f784d711ba0e5c28884f915d21bdc6288c3b08d229544cc83a517fe0fb462b878916422b5423983db056609f410587d701420b5408c892b02ce098c17883330b9a01141ce880b01a6173446e8789117a239428888d9025e283c06c88d911ba039c45e843300ba196a073ccb702d103664708cc700ba28bc65b866b01f620fc66d40d3800615aa022cbff11b21f0462889991642295456a862d0d9223846648b4d0b66228c4218043196e0112061c5fb11be10ac16680b5006202dc061855507661254069828b06360bfc01b82130625034e1d98511061a1a142a68069137200dc18940c38062239435340bd91ca15c423740b78002056a034c1c100d100c605b803111ca22ca018c03107de237a018c0b711be144445c88e1006204c205bc0b711ba142405b88dd101216f43fd852507ea237c24a828f083202f41d08324817b04f412580a303d902de05b88e5101216f429287fb026202f2060c1030c2d02f61fa85fd0bfe00c42e440b791be125405b82c51012201c00488d90aaa17b41f788f7097e02f446f85550e7d02f6470872500ba284205bc009004a236204fc8d90f822ba456a85fb14ca29544cc820481231f8c1cd838d09e901d6316805d0cd6196c434818a80bb19cc33788a080a3040c3ff404391ba30ec3c4841a806b1554284813311b900c605a83b315da237c0db805d03690026166800911ca155405e855505a20c4a004c8df00ea010c02887250d4e22cc11d88c30b7a0fd4292800911fa00d42fe85c88013010c35388c30062002416685d90182129c4704075892e010c02882cd0e4a01d4459823b0d4e02da03ac8e1059a0aaa021c0750086237a03ac555059a0ecc1d8403191ba00fc05983af010e00c2028c79f01661e8c16688e50aaa1e1c46e83cd05ad002604888e50f3e027c004858b0152018447083f50a4a00d646f854f0aa60e540598050806309040694009813e0e5400480b3007e04044dc4009807e027c2a783a10aa60e5404888e50f3e02cc120849b11be002401886a90d3e2c2c3de81050a9a06ec0d984590b3623d414183268063237c00488e50f3e0bec46f8137048202cc58580310a9a00d43088251059d00d6470844f006a01d40a2821e813f0244472879f059a1c9435380a911be125c04f88e1016f0cc4106883b0eb623f204fc8df059a0aaa048c555059a02cc1d983cd074e0b441a383490b460d8a03ac8df075a0b7a028cab7059d010602080e711c9010635388df05f60b340cb401f8032007c0108116806b237c081810100a2146416f400991be030c00480350399002634788df092e04dc0aa80d9031e01f447285250a42146446e85e70f0e1ab43578635059a01d401a800909a2115c0ac846f0ae220ec1e689090bfe0c5425d805512ba13dc0708041029a14ac47a83930499002612080d911ca237c03e852111ba1e1c09185e70d521a3c40e8525052226f43d7827f0d5e1ab428c849700ea23d409681ff03ea07ec004846f059a18d446f815510760cc42438135073212bc4e9407d91be125c09b86d7059d01d646f80c3006a073406c88e50f3e01f4091807511b901f646f80c3006a073406c88e50f3e22bc05b807b03860cec24b82cd032a04dc0aa83a905ca23743088519013e20743568571107618d411185ff0a7a024424d83930742166424480e1095e01f20e6c8df07ea0fbc3df88e5038622bc3cf8513089100d61668003006905ae532899902d504d609a82690082053208ac8dd0a7e04520e5c7af03ca149435485bc837704dc0aa835e82bb057417941b98f3e23920dac49504d506b621a854c833b1aa4276418b838e21d209dc2110c7504d6488826882670fbc16682268097012c19a40e981aa0692067c8bd117222cc0f188e08197237c065813505b902a647288b30475029e05487250d4e033c32586fb118617f42b888e1014e1cfc46f40cf81520fd447187250d4e007c06780e9014e20ec41e81310eb623ec2b088d8819f02a406788e2814f1a9c05488e311be04d407483f50e4a007c00d88e1010e04c409984b3091a124c22588d9143e23ec05381e5016a2504116823303ae0edc2584131848e09040d640e98a42237a067c2bd0a8d02a60c5808711661a9c09d88c3015218f432388d9048204c40748985019e029c0f282350e7a16240da87fa81531a9c461818b010e22cc09d87250e06091c4ba80cf014e02a411d85890c4e2a5c09c81e5033a1b720c5c6a7116600040c588c310321eac3d685890d8e19241f040a9869e06d2053c0a9014e07920dac4f109c625020d8cbeb0f4e073c43e41ad93e223620c9c2b3079218640c98630834b2c8458682a50789066e590822905660cdc1e48ae911b22b543e08ae70a09064615683ab0f1a2c8415941898c7a192c580415f91b2127c01f8188829b236424b82308267237c29082de81bb144437a40cb81961bba06cc42302be0c22056c087048a147c0f5409987de135a04ac51105510116538804481172364120803f11f1020e27e851d08e901de1f78725006600341a7400182ca022c3928693005e17840a680950c5a240c35284ad0322238c0b2808b143e2364124802f012a237c24b83ef0e660b4465b8b6115d229941b9819b085e2b5c1ed833704ca266439286930c5a12b437389030bba22e426386a5029a)))) (q (q (ReplayFast.packedGroup 6 0x125420183ef095629a446e8c3b005f000446f88e307de1444065800d0a9a044c015cb61000a0004590824115aa0f6c1598a6504fa0f24217826311c6236465b8c7514aa18fc1d28beb05e202ac11b8093004a08c40b78117005308ec2728082801b090446c824713f500164718555005600144708531032e237a002c509005214940158001038a003400280b301860f340178003001900be202802f029a028c2df868503ee152a017c5550ad6062a014c03511be000418c83b300560714166800d000a15541f78511032e02540da80b9021612542978069029612242b5823d005e00a40be4035801a237403f802b0002071400488d9059a00142aa88df0a22065c0aa80950a5e0d241d18397006a0a443a68003036e01a4109824303fa1a1423680510992096a01ac00100560034325800911ba01fc46f8095072e0e8c1a48555032e14bc0aa8511117220743c381c511b20b3400281a7052a1f8c0138003036e01a412181fd0d0a0144395825b07d60f8c264400d801a23842aa860c801b0034015800f0809003602082cd0aaa17ac00683cd016600ac21584bb095e120400288df092602540cb8035009e15ac0948755066a081c0364041838a00aa006c2cd0aaa17ac24085090082237425f84bd11be1cac2aa800d092e22e42a488d90b420f742e8814880830714015c02b0082155435480cf11bd010601588b9059a23841fd8555096a0d2c39280310df500ae015800911b100ae02e88e10c5a015402085550c7a010c2ed87330056126423888df07de14442a4809904560c2c330812f0ad60ce40a1882d0ae9010e004803115aa017431e87250dfe01543c48509187631445b0804115d229941b98337041610bc59a82290322138457383c105e20ccc0008b2111c2119416683cd0f0e266431e87c10c5a331c39287130e16295410b8075012223ec413811917fe0c0449583ed02ce315c2e688a300ca1b2c5a6884300862b0427e818480cb18f4316872508e21f640e387570cb61274013405d8aaa1cfc46f40558a122372020c055004a010446c40558a122372003cb21166a2d840ee40058012236406c8025000a180447040058012236431e825701b21e1c0188005000e1a9445c862d0e4a0b341e6843500aa1574013805d06ce09ec40287590d4603843278172806722e4352813b04b601945484007831a0e5c1a3834900460084004801d0a760b1446c863d04ae036400285550a6e0c4418b805502ae096c05880d1080e00cc24487dd047a0864082824f04a2001c4b986770e4a19b212dc63d0e560fdc21d4257897e12d4128c00911b2036401288e1059a18f43c38005117218b439286650cd60154013805d06ce0f4c0e3831b062903ee62b80fa849b12540ca4249817201a20c4c1890c7a1562041ccb711be10dc1ff808303c908fe2b9840f0e8d007e0e2801e84771e24568410798a2041a077c137048224c407741b78ad606da11cc087051e11f453942378f120ad203cc8df051e0eec0438515042614fc03c834108ed08d605a89b88467236c46f423195d211a2116c68b154e315c13086a11582229c65b850703c9089e27286a103e5041e1e783b50f12041a112c00918e907ce65b88df11c233242d981f2844730f462884f283bb2b5446c828d0a2e077210fc9a70b4a111210ec3d3105a240206cc8dd010e145419f83af01b108465b08a468297071425040f794ca266407b412b91b20904095814a84072364045830883e7228c1c881e483bb2454165404b857a012a08ac011002e04520adc00102b62a0a0c2c18503ba0e220f2c18503ca0e2a00dc4dd11c5006600d8018827707cc09d41a3834605da0ffc5110bce2392068c25701a107ee098823883eb04d42304033838a00cc52f41f194122392074cb2101d107b613186cc82ef2ba44f28176830b0da40c2803306ad02660198098814f029c4724035806600d2069c0d311c907a645988e4812b00cc04a40fb806603ea06dc03301b5079e01983be83cb00cc1b841e3899623920eec03306b5075e01983fc839b105c47241c389b623920bdc03302f507062a288e4837700cc0f140bb817623920a7c14f11c906de01984cc836b00cc28141b3905223920d7c96111c906b621288e4832f00cc2fb418f806624120c5c0330c6505a61ef88e482bb116c472414d806613e20a2c033107104f64c988e4826b20ec47241338f262392098c83d11c9026604c88e4816f2394357879b084100be01788e302620a0c32580b711c607141258714816f2c7c05b413182160b1424a8195076600bc46c824111fe022c03d81c314e5049e47a859a816f125401880b3058a065408580b70a9a06bc16c808f054e0e3c37f40338066238a08bcc510f122a8a081c97516110406052812681f30f4c1e688128033006400e871881cf0404081826a81b305741ba405f908a017c1a9407780a61774047853b108a1052019c8df0066238403b40c9811e076c12f8247019203e437f40c38692126a058c0a501620e1418280c2806700cc39f88de81a71a9c39286fa818706b42eb40b787661102050c3fb11be1254138404591ba0eec15e88df07de12541478a6908fa02741b7403594be2962018c03111be1a9c47280350062237c35388e50aaa0fbc09e8009100e202401880c3166a237c37c80b70d4e17ec5328b610d52) (q (ReplayFast.packedGroup 6 0x12541f7800d000214440ca8011061a007c0a58441077a001c5328569066e19dc015866a8023007445c800311ba00943c38b3500220b04019401191be125415e8195000623740128725003a18b445c863d0f0e005c12c89cf113e0bdc540853b042a15a445086770d2e0042015c4bf0a66005624480290055001e3c385fb105a001c27d8014802f00140008b21000623740128a65066e245457488df092a0af40ca8229032626643c48c5118762ffc0d8833317d600bc66387a718ea2c3452e85270476139400b822c805f12d400188dd004a237c1f7873f0a66118c014802b95aa32dc0028c75000623743c48c5118762d840008b2115d20b240f6833301260f2421787a717fe145c1e080f3047613940eb8c57154e0fb43458469045e2faa014c8df000205e406e88f4803b000c46e88e3004a314400188dd0f12001463a8cb7187600045908ae905920a143318b6104c60f2421786cd0666024c0f984e5125629543d3852700522d840008b2105920f242178003187600745ff83c101e500a65f58bff14b900761718005000608bc46e401780062374012800116c229540bb40078f0e18f404b400396c2237c00288e307de000c0008087001a144465b8b2118ea125442c83bb00ae0a3c22984d1025e2b541ed82b3004a0af4574866308fa0f24131891d085e31443c38007023e238a003c53f08ee05c41a089910206052c5768aaf033a001c200829b0e161c4c2f882f111c2331c5ff8827105620b4285830108d2048406d400391be0c9400184e9002d000e1a2834311be238c1f7801703922abc0018556802f237c0008087001a1ebc47185110089003612088d9001a091c0a8401187a627e2006c241001a02d446c863d02e900360028001001a045446f88e307de00743c480170022063c61d8c51092a090446c82c311ee1444076813901962c8456a83db05662d841238cb718ea009457486630f820f24131842f0052237c471849507de00742084029805627ec52a8469049a03dc03782f117fe19bc19981191556087c04980288057001400088df11c60fbc28880cb16c22c841208ad507b60acc46c800d022a009433183c9085e1f0457487a7003a005c008818f1876125414184d1028a06a4161823d048a091c65b8c7511c2331c4fd8a5508d203dc2a6811904761394538802b0ec629d42f6401d91be0014471849507de0004006828309a214440768139022a0b0c0658b2104822b541ed82b311b22d8411e8245048e32dc63a8551003a05ec13c832d035210a40ac88e10226295414683c9085e31443c48025138227ec118876314ca18f42bd8035074a2ffc0f687390a16048406d401d800a000400681150f120d0c61d8c5111c6154446f8511092a0fbc14184d101962c841208ad507b60acc46c8b61047a09141238cb718ea00740ef844708ba0a74663811314aa0a341e48263085e009c5f582e10666024c45181e509fa29c4272823b01560e944fd8a64803b237c4718495001a0b0c14183ef09a2050400e8183033227ca00ec551047a09142b6801d0302033200ec00d0282238c2a882c3047a091401b8a79000a000411e824511c6003408a8789068630ec62888df0a2203b409c828305861254590824115aa0f6c15988d916c2091c63a802f084e238452a89b9051a00ec1e4842f003a1d8c1178bff03da29940128333074a08c4285840d0c7a15ec1f6873903cd00de4e089f2804f2d84002800116422b541ed82b314aa0a341e4842f0f12238c46c8c75045e2ffc0f68a65004a0ccc1d2823101e60fb40f3401d91c615444e0400d91be238c1f78511092a242c11e8245006e090446c824713f600040068cc711be238c1f78511019600742a68026806f237419283bb10b20a3c5348345025e0dbc18385630356000c01b82ff02fe0664477855106b100d60608569033e15b2013ccc711c22d8400280011642090456a83db0566295414683c9085e098c4cc8a65074a0bc446f88e3092a0fbc46c8cb718ea009415e87a7023e08c417381070126009c61d811904761394538802b17d605bc08b8082805732dc0028c7516c20004590824115aa0f6c159828d079210bc13182f105ce041c049852911be32dc1ff80050482236431e88e31216091c2888c750c7e095404181e50272045c27e857b154e080439c402791be0a3c23e8078803b2d840008b2104822b541ed82b314aa0a341e4842f04c6266453283a505e2237c471849507de236465b801d004202fc3c482c718a2009408f823100f20b9c61d810717fe03cc1f6823b01f50036006800111be238c1f785110196125401a8027088e12ac0898a6918762374201854d005500d62a8852d0375009e01a80270772237c471849507de242c28888dd064a21641478345025e0dbc228856302fe0682013c8e3096a00d41dc800111be238c1f785110196125448580271876165c42c8111025e1354509853f01420dfc1bd402f896a238a013c8df048a00d4017810f11c6125412088d9004e237c08d804111c60fbc3258532808305d42fd802a804f009c15e80f0804f238c46f851104aa04e424a823d048a00d4017844d021e0ee412088d9048e26e401d81870c8a02841a882bd13821d8c3378673004e27cc3ba877b0aca054a017c8df11c60fbc24a8403095600ba01ac23d048a237c48b88df11c6) (ReplayFast.packedGroup 6 0x2c8410282f118a218f42908c3d11c62ffc0798223015200c40168024805300a431e8002805b237449581d904ed009663a82268033237412080870bf1005e46e88d90482021c2fc400791ba238c2fd872b000e236409b809111fa2c02003c63d054e17ec01a80070e562374290808711c60114049882d05a601e424a828f073e0a4c4e5816102061aa447d40078bf623744718009075e2364003828f11b9001e4e5869d000e0e741d083a311c6002446c863d054e17ec01a83af02aa148404381eb12760cf404a847f097612bc00b80d7023a0df200bc8e3001223642fd803500b2035c00389750119001e39586a911f5000646f88e30002238c01382fb11b6125414584d1004a00640244001857a028401383ad11c60bec46d8495004a2374000828f01c50006016807f000e0284013805100561d6c01988e305f600a40b288db092a237404383bb051e216426889cb025e06ac25e8053002e282c19a809d13220bf437d807305d61ebc02f80af00021f242f881d30656212c2188466800300040e8402d808200cc63a80a1004e05941d688e305f6236c24a8b2111c212dc06f85351456282c56a816d0136044c5b083db14aa29943eb816b08e60e9415980e7055e098c0d282f1005a02940a0803d18a200ec0ec804a805b238446d8025092a237404383bb051e284c54d89cb005a014c21f80fc8083238c46d8025064900f608c8025187900ee4958227004a088a019c02711c60bec46d8523074200941924017892a00f40128321018629bc46e4007804e08cc4718007004a2374053400791c6009446e80870066001c05a85fb14460a22003c0330226238c01288dd077630f415e87a7008e12dc0b2822118a200a45ff800711c6009446e83bb010e00ec31e82fd0ee1001e19a837906a22d8447d805d14ca1074033804d0082014c04781db016601ac664805f18ea1f2456a8a550fae2fac1d281d5039e005c34580ab070e2a9c003405d8c7a197a023c04711c1015646f80e301960a0c38a404791be236c471802511be07fc471849511ba0a3c17d80e307760102019c8e30032237c24a828b0066237c46d802511c500ce4e582fb02e2134200cc8e30776237446f802511b5003e00c882111c60624141800f0e2a007c02e828f05160a44019854d00aa01842ff85fd008d018603c80f9043a20b419a81db01921fa416d405591c6062405a80a88083006402088d9005218f4001404982e2272a001c027012e000c46180988083238c15e849f007e0bfc18d853b0a9a02043d04021810207bc07786a903fd0066471800f11be0a3c14582830066008446f828b11c6003c148828f05060624019854d11ba007c02e8715003200fc00481ef021a08d43e48335001a1e8431f8049137a010c03d80a504de0d4c292812d03f201a200cc8e311be0a3c145800f050600cc2a680190082237c14788e303120a2c00782830066153402a82ef046a02a202ac8e311ba007c02e82490a4a0182020c0a515360152010c8d90256022c01f82410202018c24d401991be0a2c01088e3001e0a4414782830066153446e801f00ba1c5449e82bd010201ec22083350a760c1c3df82b105de15a4024812f0a4a08d4330841f008208640cf8019053206f40df82a1053d00ce46e801f00ba237c38a8b1f0c22009a011c7150d6601ec2608306801f025400740218042238c06188de8043238c05e803300a6013415e84bd017e009446e88df139612540388521017601fc010847d067a008c354807500da282c26880e30eb61bec4c8823f0da1008e15e849508fa1a1425e825300a6059411c8605015a08f4011854d066a0214151837f00ee051c0604077941a0494063807681870a3c32988da8183010407a407787a203fa011c0bb00ed008615e80230042055c4eb40bf91b6237a05ec8e3017a009446d88de817b1a7446f40b7800202da05dc0010add02e60008130814f000405340b1800202f2054c00101a5028e00081ca814300040f4409b8002078a04cc00109a5025e000820c812b000412540478002011a049c0010399024600081c2810700040e0407f800207ea03cc001017501d6000814e80df0004054406d800207d2032c00108dd0186000806080bb000409140578002108202ac001036501460008a2c809f00040d74045800206b2021c001091e2392020c00102d100de000815c806b00040f8403380020fa2017c001027900ae0008134805300040dc40278002161200fc0010265007600085bc802f0b841048106800f315c27285cd04c2001a00ac30304450046341867311b209040af400d9042207422040079582229c22181e4800b2ffc555400383c2083c2fe809a8003000446f800311b2037447183ef0405000e471802f198e00140008b21000623740128ae90592002c31e87c1057a237c24a83ef17fe00743c48c51187632dc63a88b90c5a1c94006881d000e29944cc83370792004400188dd004a237c00e82bd1172003440e800714ca0cdc24a83ef00550046139866b0cee15a455287390022005462880031876237446f84790b36009a00ac65700522b540cd8ae709c21b3406a83330126228c0f284fd14e21394495821101e5004600188dd004a237c00e82bd1172003440e800714ca0cdc24a83ef002a14ca006c00311ba0094392801d0c5a22e431e82bd11be))) (q (ReplayFast.packedGroup 4 0x5c09b83a907ea002c47080b90056001400e803f0112238c003801f0eb60af424b800106aa008c02a828312f214944f589e90ec60f0c05b8567016210b400a83230fce1f84008859f04ce1d4413685b507aa1c840844019827e0064062821d00f10076044875b11c6000c24b8009000e007c40e87c9006e020c02787cb065d00664718007003e002c47080b900561d6c15e83f5000600240068335049a01f402181fe800b238c003801f0016238405c802b0eb60af401780170006008409b8241001203bc0518525043602dc01b853b0009005647180030012001c00f80ea8017238c25a8003000e007c013872500de002c04b802b0eb60af447e8a368017238c15e88e307ce000c24b8007003e009c050801d0a4a194400b807d02260b3c0008725096a2ffc1128ae916420b24312846304de2d8432f83c914aa09d421781ed14ca15340d1803906ca30ec07982370476089a001c8d90c7a000c0544005800e238c24a800f0ec5000e46c863d000e007c0018b6100022ba400b8b2100160b2456a83db11b21f0431883c90a2e03a4270809f05e217ec10b82e7000a039400a80190476001a00cc8e3006231d41134017800e056c050400791ba001c00b802911c200045748a6502c60adc1b987c100322b5457384ef07f2066c270899914aa) (q (ReplayFast.packedGroup 3 0x1c00f800b11c20024471800107e20014001800b11c204dc24b8007003e0a0c512806480130284013872500de025c39e81ff07ea00ac3ad83cb00fa23f447d805a8003005c001800b11c20084471800705a2125c0118015000e000400b801f000604dc00588e1003218f401088e305a2008c0068715092e0024008801307e629fc31782bd024e003c00d8677144a12fc02b866b0dee010a00cc8e30256004200ac03f057a14ec00782f88023001c00b801f000a000c00588e111c60b4438a830705ca149403240058006238c16880050016238405c802b0eb60fd400b8003004204dc1d488e3092e007401f80190006) (ReplayFast.packedGroup 0 0x46f8017000604dc12088e3092e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000410088040000880800010000000000000000040a00004200000a0000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000410088040000880800010000000000000000040a00004200000a0000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000410088040000880800010000000000000000040a00004200000a0000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 31, 53, 58, 77, 79, 86, 156, 175, 183, 187, 206, 215, 219, 228, 234, 250] 0x4000410088040000880800010000000000000000040a00004200000a0000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
