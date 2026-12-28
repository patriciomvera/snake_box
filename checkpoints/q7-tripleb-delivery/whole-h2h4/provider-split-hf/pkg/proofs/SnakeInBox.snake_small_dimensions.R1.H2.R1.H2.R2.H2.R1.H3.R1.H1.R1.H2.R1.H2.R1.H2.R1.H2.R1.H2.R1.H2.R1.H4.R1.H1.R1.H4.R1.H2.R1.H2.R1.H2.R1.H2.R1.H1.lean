import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61d439853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7)) (.fork (leaf 0x1762bc5588b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ae27c4b817) (leaf 0x128649276))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xbfd782ee)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19623445883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d459833) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e638c59873)) (.fork (leaf 0x17e27c4781f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b875) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ba2844e88d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xced96242)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d239c718a7)) (.fork (leaf 0x12223c46889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x112a23)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe7dc8250)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13e2744d81b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc758723e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15a2744680d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1171b3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422744c821) (leaf 0x144858))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe2dbe24e)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be36c6589b)) (.fork (leaf 0x2022043c841) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c4568a9) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1be2844f88f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xd5da4346)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a893) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xb6d66234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x1722c454889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(bitC h 24 1 5 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x72064)) (.fork (leaf 0x1622b45288d) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1722844c889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xc357f2fc)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x110619430))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762dc59893) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14227c4e899) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdfdb824c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f42e83d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1161ed)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xd259d338)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c638a7)) (.fork (leaf 0x1a22c448889) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb2d5e2ba)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xeb5cf252)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 9 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xcad8e240)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x115623444))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1722d452895) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x128820)) (leaf 0x1181cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1f636c4d85b)) (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xa213c2684b)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63d479873)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd9dac248)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2644b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xbbd702de)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023f4768dd)) (.fork (leaf 0x15e2b45582b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x12c828)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 11 7 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1e61cc31853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x5a034)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1b22644b889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11e80c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459833) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12681c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e43a839) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee39c71867)) (.fork (leaf 0x16224446889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb0d5a2b2)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xe95cb252)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21d432855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12222408809)) (.fork (leaf 0x17e2c45788f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1b62744d88b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x120810)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023846e8d9)) (.fork (leaf 0x10f18d) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe3dc024e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f636c6989b)) (.fork (leaf 0x18622c41803) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1822c456831) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2844f81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd7da8248)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xb8d6a236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023f47d8f5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148860))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xf0dda256)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x13e2744d893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11f80e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec598a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe0dba24c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c457831) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd45a1246)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1d22a453889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xed5d3254)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10c15f) (leaf 0x121892)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15e27c4780f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe65c5388)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19226444809) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdbdb024a)) (leaf 0x1131c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1101e9)) (.fork (leaf 0x16e27c4b893) (leaf 0x126645274))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xbdd742e6)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf4de2258)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 12 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 3 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61dc39863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x5602c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1422644b889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746a89d)) (.fork (leaf 0x15623c45883) (leaf 0x10e615266))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023e440879)) (.fork (leaf 0x1762d459893) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdd5b324a)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b859) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x122814)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee3cc738e3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023e4748d9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x129822)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae34c63897)) (.fork (leaf 0xea1cc32855) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62744d893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xc7d8830e)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227448821) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe35bf24e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f637c6d85b)) (.fork (leaf 0x12622c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1622b454831) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x141852))) (.fork (.fork (leaf 0xd219431845) (leaf 0x124818)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44a893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb7d68236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1161fb)) (.fork (leaf 0x1d22e454889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x12b8a6)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2102202402803004)) (.fork (leaf 0x1622b44682d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x1b22e44c889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc4581300)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x13a2344580d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x1e62dc598a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1822844f89d) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe05b924c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3b86f) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc54831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x123816)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x12e25449883) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11a804)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12a8a4)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc39837) (leaf 0x130830))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xda1341680d)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x10915f) (leaf 0xcbd9031e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbe16c2784b)) (.fork (leaf 0x10e1b1) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x12589a)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x125643484))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xbcd722e2)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xf3de0258)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x6704e)) (.fork (leaf 0x1622b4558a5) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1722644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xc2d7e23c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x143856))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xdf5b724c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f23646b859)) (.fork (leaf 0x102a03) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd1d9c244)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ce38c63867)) (.fork (leaf 0x16228448889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb1d5c2b6)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0xea5cd252)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ea1d432855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xca12422843) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11518d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17a2e45a895) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xe45c124e)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f636c6585b)) (.fork (leaf 0x18624c41803) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023c4748b1)) (.fork (leaf 0x17e27c4d897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd8daa248)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb9d6c236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x10a16f) (leaf 0xf1ddc256)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 7 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d439865) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63ac718cb)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xc658523e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44888d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12781e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043e841) (leaf 0x132834))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622bc48831) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4b81f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd55a3246)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb5d64234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xee5d5254)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 10 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1b235c6a899)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xcdd94242)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x10d18f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1b235c6a8d3)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xe75c7250)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11e23445883) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd219c32863)) (.fork (leaf 0x16e2d459893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdc5b124a)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b846))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11d88a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xf5de4258)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1e61d439833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x87)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13225c4a889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc05792f0)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x10de14426))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023c440871)) (.fork (leaf 0x1762d4598a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e634c59873)) (.fork (leaf 0x1be27c4781f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xdcdb2362)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43b869) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1422744681d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c638a7)) (.fork (leaf 0x14224447889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac738e3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc838e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be35c698c7)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12620c09803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1762744d893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xc758730c)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19a2744680d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d4598a5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3545a875)) (.fork (leaf 0x1822844e891) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe2dbe37a)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be36c6585b)) (.fork (leaf 0x20220430841) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4568a9) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x114a27)) (.fork (leaf 0x14227c4781f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xd65a5348)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2744a893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11b806)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x1d22c454889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12b826)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x79072)) (.fork (leaf 0x1da2c45688d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b22844c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xc3d802fe)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2744688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xdfdb836e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235464859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd2d9e33a)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c53867)) (.fork (leaf 0x340580a012223846010) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x15229c52889) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12a824)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21dc33837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d639c71863)) (.fork (leaf 0x15e2444788b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0x133836))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xba16c2684b)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12581a)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4c897) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbc5712e0)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x12c8a8)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1422644a889) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e88c)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x13a2444688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xdedb624c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x131832))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc56891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd159b244)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xe9dcc252)) (leaf 0x1da3746688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d432855) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc4782f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x120890)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11218d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c62cc51883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe3dc037e)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f636c6985b)) (.fork (leaf 0x14624c41803) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xda19426845)) (.fork (leaf 0x1e22c456891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023c4768b1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea19431845) (leaf 0xd85a9248)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb956b236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762bc568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x108a0f) (leaf 0xf15db256)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c69897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x11f88e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19a2744888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62ec59893) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe0dba372)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457891) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd4da2246)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1622a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xeddd4254)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422744d895) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xcd593242)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1111a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc6250)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1922a444809) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20238440861)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e25c4781f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdbdb035e)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1111e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11d80a)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023e478881)) (.fork (leaf 0x1d62b45588b) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xf55e3258)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e61dc39853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x5702e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23746689d)) (.fork (leaf 0x19623c45883) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xdd5b3364)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e43a869) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce19431843) (leaf 0x122894)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee39c718a7)) (.fork (leaf 0x14224446889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f63cc758e3)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1298a2)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be35c63897)) (.fork (leaf 0x1ea1d439865) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc8589310)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x116a2b)) (.fork (leaf 0x10e18d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2cc52895) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14e29451883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe35bf37c)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b634c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f81f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x124898)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x12263d272))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xb8569236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1181fb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xf05d9256)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b44682d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1141dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62dc59893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683504))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe05b9370)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3785f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c457891) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4d897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x123896)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce31c53867)) (.fork (leaf 0x16625449883) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb4561234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f63cc758db)) (.fork (leaf 0x1722a453889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xecdd2254)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d81b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x121812)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2b452825) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15226444809) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba16c2a853)) (.fork (leaf 0x1121b1) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1be27c4d81f) (leaf 0x142854))) (.fork (.fork (leaf 0xea19422825) (leaf 0xdb5af24a)) (leaf 0x1111c5)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbd5732e4)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x149862))) (.fork (.fork (leaf 0x1021c428831) (leaf 0xf45e1258)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x6a054)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b22644a889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xc357f23c)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19a2444688b) (leaf 0x110619268))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xdf5b736c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a83d) (leaf 0x105603262))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda19416825)) (.fork (leaf 0x1622bc56831) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1131ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x140850))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd1d9c336)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1a228448889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb255d2b8)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xeadce252)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b627c4d893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xca58d240)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x11718d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xe45c1380)) (leaf 0x10d1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18628c41803) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xba14426845) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456831) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xd95ab248)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16a2744a815) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xba56d236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x10c16f) (leaf 0xf25dd256)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235c63897)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x14227c4e89b)) (.fork (leaf 0x1141b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e899) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe25bd24e)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f63746d85b)) (.fork (leaf 0x2022043c861) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e22c457831) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17e2844f88f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd5da4246)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x139842))) (.fork (.fork (leaf 0x102159) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f43f87e0fb1e43685d07a)) (.fork (leaf 0x1d22a452889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xee5d53a8)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b235c6a859)) (.fork (leaf 0x101177) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ba2744d81d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xce595242)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1d239c718c7)) (.fork (leaf 0x11018f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1be36c6b8d3)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe75c738c)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623445883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e638c69873)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdc5b1360)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x85)) (.fork (leaf 0x1d62bc558a3) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12d82a)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2832220ca05093e251c30d443f84ae094411c443d905208344174439941603940d944338cc2199c200442f8b9218e2215c24f0b6617d42d644298f0620a220fc831156e20ba209c437081d103644c889d143d102e21c89bf1415100641c8400881321e443a8a1e880f0c5417d8405856a0adc11c440387e6204c200c83d04910ffe3218aa50c790fde4d1841687eb1f643ee823e87e7283c407821310250aa615682a904710ac615982b104710fc614f82a5048d0fbe7558eba860f0c1c67543ed860e33a21f5c30719cd0fa61838ce487cf0c1c67142bd857a2ff21f2c2bd17f50f8e15e8bf887b30af45fb43c1857a2fd2163c2c717dd0ede1638bec87570b1c5f54395858e2fa21c7c2c717cd0b2e1658bd0871b0b2c5e7438b85962f321bec2cb17950dae1658bc886d3002c5e0436785ba2dba1b2c2dd16d90d8e16e8b6a86bb0b745b4435785922d32168c2d116790d0e1688b3a85a70b4c59742df85a62cb2161cb1f05be0b0c588433f85be2c3219ec9ff0ee50cee4ff84a480f3280403c403b93fa00ea11ec23d14210cd618682fa8663170c32043298c8e16d4310431d8b36167450f4049809201142c28744861f33f43c28cfe860f337c0008ce085ef2f4c2db8bd485db173436a42e980d60192011c277004609fa173ca050c422a2c30f42d7968a2d1c167c4ef14110b2e5e2824f178d0b1e5f18be50b9d0b065e98a5117a904665ff8c01023228142f842bd97e209ac5f9429197662ec45258b88817b02f45ce400b80162eb45ce829300160b6416e8bad05222d7c5b78b8100160b741648bad05222ebc5ca8b9717122df45b682e716b90a4e5b98a4916e90a465ce8b55147a2d5a005c2e9057a0b745b882d916c60b5c5a982d116860b3c14982c1058e0b2c148800b1d723adc569400b80162b82148c29115dd0b2e1658af8858f0b1c58342c185822c5a149c293164d0b3e1678b34857b0b7416c82c905a20b4c5c28b8716ea2dbc5af8b6116ae2d3c59e8b2f05da0b0c15e8b0f16222c2c57f80f715f90bb658f856b16350ba616e82d905922e645cd8b8905c22e045b78b6105cf2d345a28a3b168d0b865c48b7314862dd216fc2df15f6092c57e42df857a2bfa16ecb6504c62d9a16cc2c905ae2d42164c2d905ba0b2416182bd16422c8c58d8b0f16222c2c57f80f515f90b761698b3085b30b4459f42d785ae0b4c1678b3285af0b445a042d39652000c59542d1966e093459c42cf85260b24592429385820a4c58a42c1858e0b0458242c785960b1c57b42cb85960b3c75b8eb515a10b3e0058ade85970a4457642c985260b0c589429385820a4c58142c1858e0b0457a42c7858e0b2475a8eb3159d0b260058adc858f0a4457542c385260af4580429385820a4c57942c185820b0c7598eb115990b0e0058ada85830a4457442bd85262bc415e82c11d5e3ab456442c180162b5a15ec29115c90a4e14982bd1d623abc56542bd80162b62149cae705232804571400b93fa2b52004c0091512002a146c009150e002a144c009150a002a141c0091506002a136c00914f6002a003c00914ce002a002c005145e001a135c005145a001a131c0051456001a001c0051452001a000c001144e000a127c001144a000a126c0011446000a125c0011442000a124ca0313fe286a123ca0113fa286211fc9ff1406285a11cc9fd1402285211ac00b13f60022116c9f7001508ae4fa800a844f27c4005422593de002a111c96d001508864b5800a843f25a4005421d92ce002a10dc799000d08663cb8006842f1e4c00342138f22001a108c78f000d083e3c68006841b1e2c003420b8f12001a0ffc787000d07be3b0800283c31d7c00141cf8eb6002a0e6c7590015072e3a9800a838f179400341c58bc6001a0e1c5e1000d06de2ef8006834f1774003419f8bb6001a0c1c5d9000d06062eb800682ff175400341738ba6001a0b7c5a9000505b62d3800282d7144c00341698a22001a0b3c50d000d0596285800682bb1424003415b8a0e001a0abc505000d054e28180068287136c001413f89b2000a09cc4d7000504de26a8002826b13440034131899e001a097c4cd000d04b62658006824f1324003410f898e001a082c4c5000d040e26180068203130400340ff890e000a07ec485000503ee241800281f3120400140f788fe000a07ac47d000503ce003847b000903c600384790009039e00384770009038e00384750009034600384730009033e003847100090336001846f0001032e001846d00010326001846b0001031e0018469000102fe0018467000102ee0018465000102d60048463001502c60048461001502be004845d001502ae22c8008813b115c004408988aa0022043c451001102162278008810711240044081888e002203fc443001101f6220800880ef0fdc004407187ea0022037c3f3001101b61f8800880c70cfc0044061867a002202fc33b00110176126800480b7092c00240598442000202bc21d0011015610d800880a708640044051842e0022027c1010009013607f8004807b0214002402f80fe0012012c0610001008e02a80048043014c002401f809e001200ec0230001006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd2406b80d28b030c54266455f940a192c2c043478496157a114c00104620d1c11440eb849e047407580d288cb093423246b99282254c49b43298652281235bc54d152a154a229c1d914b207721dfca090d822a5c35f407986260a341df8452804b009428080788a2f13ac13186f310aa145a20bc4171425106620c8a128d6b105c509440f881e284a356c41914251a9e36d8a0a8d371af450446998db2282a34bc6d514151a56003875c8c47188c50242c5858a283a349c0010ecd1a3e141896e85130a244e4468d800a1e6a345c28d08a51a1e13185168cff205450746759022283a339c001045119be4098a0e8cd309b4455437b86f62842310c24f01a50b361668a0e868309b41a045e784d6179a032c24d00c9187e125802687070e0c508437986f228421bfc37f14210e061c08a1087f30a0c1fc414f829e28120a4c149140905160a28a048297052c502414d829a28122d6c24f0b5906b60d68a0a835f06bc50541b18362282a30dc61f140918663108a0489bb186c502445b851a27ca14ec29d14190a5614a8a0c801300244fc44118d7228221c5c41114250d8e12684dc85a7002422d4293940a17bc4a3861e81230e2c0488bbb176216645d940918c320d8c5ce829306c62e7430c809105a62e3c5bb835d0b4a0b5c1a182df0ba60cfc5848a3316150a4e5c48b8d05260b4a048cb7301222dd2332c20303c5051e0a38a04813f028c04f82388c871c7c276854e86370c6c43b82fc8c6b30d43278c36869f0d3c11c46338012116a198c647066118be1ff817f0c960922316c85110aa287a313c95b12722ae449845d38ba62c721b1c3631749109e2138e7e8c3b109c73e461986c62e9a16bc2d7169116962d28b588c23254c49c460f9cb2257472d460d9a9e0a9c6a8460b99121ba464541739412282c37186c102e61b6a2fdcda1107e368a2fac65d031609242f8c005048d179666282071985178e64b8c991912322c63e8a6318e917863698a0a8bbf0be4520830287bb0f7450645dd84fe176e518827a8bb308ec16245d7814a078a2eac2ff14e60be22abc83b106e287a29dc7df0827104c50944a7942208ec212837a821b0f6c08683b2891317d42fd823e86d327842534207840e1d2c505436583d207621abc19d033608e2197c32d065e0b8627f858485bb173431c42d992b610ba14cc29914190b2e304860b047d0b26508834b07760dea163c24b09110b0630285ff047d0af650585c50dc61b5a05ec7e50fc208fa005c2c10baa0af416382d117c20b2c1b2835700160b2416c82dd17822ec45e18b7305c202f45ba8bb30a762d1a05ecb4d16c202f45ba8bb30aae2d5a05ecb6f16ba2db45c18b95017a2ea21abc35716fa0da41488b9086cb0da41488365172a2eac0058bc28bab046460542c1983e30742ea8c0d0582303a2eac2d117ba0edc1f2838d82323022168c38d0baa0d8c5d582d106ca2e5a2eacbbf06c62e945ce8bbd176629345d8436385a22e4c5c882e105a70b0c5bc42d185860d5c5bf42c386c617542eb82d105a6174c16145d785ae2d2a2eac5a516b5174e58d84b916311746668800719a5171e68580051a1916ee5068d1904d2346a2dccddb114a37722d5ca111c9e0f347284427942639ec2138e788b533a6c1468e9c86cf3a8c0048ea486cb0d5c5c183670b4a0b645af435786ca16a416b83568b5316945ae41ab8356282a2d2cb550a022d5a2d0cbb1176616942d082488b4f12442a5459d84c6091a2c0c4990c4515fe2e1863e8af322244418a1e8aeb000412c82310451159e35f8a08899b0c5c18684cd0a9d1596717839f1c61157e28d84910911156e2e785010da206aa2a3c5190a3608fa2a2c42f047d150e4068a0e8a7f1adc5044515831a28720bfc63902fe18f2113c72d044e112a0d9c1b31415109e2138a10882b105450945138e7e1612288ca05022e0f0c0a4450f8c3a2812286c173033e18ea285c5890a0a14262c982488a0f029419682fc80bb09fc0118a1107060dec02e804d048d0e660c781290406075a1cbc3970732091a049c093012e08e2282c58902ae1612281c80f141d13be104810903b5070664481c11915136e3358667143d13663ce823e89af172411f44d58c822a4431f44d3909e212412444d191ce23b450f44cf916222bc11f44cd89d2283a14bc2971419132e61d8c50899317a421744c78f0613164198a9b1059130e40b8a0e88db0d1423644c190662a7441844bf8742287225ec5c911b112ee2ac856b0aa512ce73182831cc912ae52f81d88953080422b44a58f062362243ce2f1c6223cc47a8248890b09243b788168907227c20f4481868a284223fc2fd14ee0be223ec5ef126d11ee6b98d8888f337a41368dea88e33a14238447794f2105a23ac6dd141511ce1a5841088bb1174747447188ba3a32237c7450e7e1d3c22b8a0a88db109420c446b8b162a442c64469940a1c842fc8467940a18740cf861a88cb146426e44638c921902230c6490c9a287a22fce2f073638c222ece8905123a2a22cc73f0a3a161222bc19303ad111643f844488ab17bc49e44518e522822227c169034e0922226c639155218ea225c54b153e1522224c729141105ae0b58248888f281430d8aa90c3111164458893141e0aac17d41b9991206e464544038806283a221ca0d053629bc14b429b8536) (ReplayFast.packedGroup 6 0x22466cc8dae80cf019c03248878246075a440c0470f310916122867290fb043c080858690d3026c18a82fb04ba09641ab44578406115a036c06d1439218626e81270c3121664a08945143d0a4e14988559546143a429c95b05b921467138e38909f1e2c36e845d0dee0e3423883e49097257c00444ef83d213ba423c6e50491210e133826106ad21064a385ef12b624d217fc2ff14ea0bea413c5e90bda08fa40dcc6718f92066272836282d713fc417843d02d6162a40bc6e509ee1a6240ac4e106c5204e0eb8a5703b9204624782c6901f282c2e086e30d4d060e0e381830d4d20362c78a9b0b1112165078403080213ac242480b8936164c2a84805880209243b7867e8fff164427a858a8ffb13ec1b147fb87a20eca3fcc88b093e1fde27687290a951fd62f7860706ca28123f9c4b50c7a04bc2c447ed83ce07e40ee47e9941e092420084eb0cfd1f4e50585cd09fe26ec2f045678e421f4a216c9a3085a283a0b3c41102ce159a279c59109ce153a266c4f31415026618a85910999025604a809904711f9e1e1803504ed1f8e0d68a53035d1f8611f87c7058d1f6e2e286a68f37064c3cd47d58e3a1f4e2f587168f97124c16347c78c0217f411f4113822608e22fbc5f70be608fa3e2c497058d1f0e13c8a6b04f905a60ad81690b151ef627485910a9d1ed629a887b09d21644390854e8f631c742fc871689e713cc3728475154e1a623cdc09b0ef5034e0c780d2869f0d341a7479980520264085861e88db11b450947978e2e064c39e8a0a8f2b06640cb82388f2703a4310479186b60d6411c478f84760f2c13b478d884a106a3bdc20103d204240f1442d885a28420bbca05006605dc0a547518a5a0d8a381c87d0646283a37cce0b1c3d0f8e6fe8dd107c51bbe6d38dba8db735f46cb46d99afa364236bcd551ad51b561878d3e8da734ac69f45bb9a56351219fc33f0b7517462e885ba8da3323c65146c9991e32a2363cc6318f11b166318c7e87830f046284119823230b22f2cc131859171e08c8c268b73304c61343e78b720f9c36d8dfe8b7316e470643e787ce0f8c36c8dd287cf0f9c36b8dbc87cf0f9c36a8da887cf0f9c3698d9287cf0f9c3688d7e87cf0df43648d6c86fb0df42f28d5686fb0c3c2e38d40861f0c3c19f837d07ce33d2187c30f1a590cfe360833f0d8e32ea360c6bf0d8a329235fc6bd0d82324235ec5d30d7e31ea2e9c5d30d7a31922e9c3c10ba6314a1e0c38f078230f21c7c119071e30a2174c24d00260ac4174411986d6046460a4027801e00341258045087e009a199c8a5066517d632a81870be90a36395828d1112252c4d089f28d431d4435044af8ea212ba256c8a7095916ae453877a8b53258c4a74337938223ea10ac9e311f100fe10a803e80f70cdc03d42c385861c0a16bc2c317420b5c2d58bb886d70b0c1b585a91745109e3778426896712cc37c478b8dde1be23c4ce2d1c7d1e1e7158e3e8ef338b471e47779c5638f23b9ce051c311dc67028e168ed3371c1f547679b3a36d23b2cd9d1b651d8e6b98d8a8ec335d46c4475f9a9635823aecd4d1ac11d6e6a68d628eb30f6469b4307995e0c1a3abccb1060d1d566438c9a8ea7321464d474f990e32723a5cc5918dd1c6662d8c708017002c62447058016311a381cba106d50b0e38182c316f51c0e5bb8b8e86cf3a4c1b343e59d220d9a1dbce931d2d0e367488e968123024461842df812230ba005c091001630ca168c2df182d0246381838d07ca0edc04882d117bd1c0e16f8c1a8df70b7c60c43679d2a0d9a22ece8708b9109e73b84268df339d4213461d9ce6187237bce710c3912ce72684b28ddf392c25945a59c92169236ece470b490fb672183ec8b731b6c6fd43eb9bb20faa1f4cdd707d111e66ea84790b72378a23cc4791be11b6e36c86db1b9e16e46ef46db88f237b236ccdb90daf369436acd8f0da735ec368cd690d93354c2f2cd3d0b8f0c3c69443d999f60f621d5ccf907550e5667b83948b7733cc1be430f87ce16ec2e38cf1061e34022e3c5c71a1d16ee2dd8d1c860f3304183435d997e0d721a1ccbd0685174665c833e87cf1b1c1f385d1196e179466345d18ba23352363cca10d8b3234360cc770d7f318435ecc4f0ba730e41e0cc25071f0464608436b976e0b5a08cc5ab02320f041c78bd7176a0daa08cc119180516ae5cf85a996ee2e2a08fcb0b023d0fbe584811e86cf0fbc1b385a91d410d9e1b38ea887df0fbc2d585a91d3d16ae1b38ea6896712cc73085ab1cad12ce2598e6a8b4b169472f85ab1ca916962598e6887db0fb472e85ab1ca50fb62598e6687d70fac2dc8de687d711e46fa43e987d216e46f243e988f237ca1f1c3e30b7237821f1c4791bdd0f661ec83e3061e34221f1c5c71a2d0f662dd8d2487570eac1ec830f1a0d0f662e38d14875716ec6914395872a0eac1878d048757171c68943958b7634821bec37d072a0c3c68143958b8e34421bec5bb1a3d0c1e183837d0bca333a1bec5d119b90d761f6835d0bca33321aec5d119b50d0e1f583430bca332a1a1c5d119b10cfe1f4833f0bca332219fc5d119ad0b7e16f83e301222f6c1d542df8232301a16bc2d707b20e541be8bd885af0464602411f86ba169416b834305be0cfc2e940d3849e047c07480d28aff191c2bf46bb914a216417f4349849e))) (q (ReplayFast.packedGroup 6 0x81c39e81da8d2f1a5c5054a578f521e9c11f4a55878e0f1450e4a5380de2872528c5b30821293e6e183e8949b22cc1c54a4b92b605fa524c7dd09f6107a522c1211487011c30f4a41815208e251eca1305fe0e2c0548a309477127c2508276938f12dc4e34495896e27243e5849504ed272625b89c89473083c124446589c6119251bc9a108b516f63c088a7049116be2de85ae927f064c49f4a3392ee08fa518c35106a608e2503ca09140e1042517c32d060928b6053806492ef032405f867b12ed1da63b4877094570e3c1e084cb1202308216dc2db0bf6283a514cdab144f278c6df84788fc71f8c5054a258a9e2a2c2a8493d8c9624f23d5c7ab04fe264450642db9b420b6c6d146ef8b861912176c9bb05d90f8e37783e294471efc69344d98f461362510c609116224c250dc87b10e5053e502814f146a0532216c42d1411286633e84fd102927f629284e10cfa27f250bc111022a08e250ac95b058224c240cc3f51031281e557853e84d309a4506405b80b6091a501ca0b18e6182c500cc7d19252656502849f132925964b28a0e838307040dc8a1c92ab25544af85568d33282c4b7869902d527fe3f587ef047d27f63f784fd06c5097e095800d04be00ac04949fb805609da2f1cc990bc631cc63e49f983be28fc0eb40938472024c30f45ed8bda124416347038bda0d1a25fce2f1c62159425f45d9991226cc64545b78e0621ec2ec8a0e81bb03742db8a0492530e8c12388f3125127de6d78e3913eb370c71383e913e7278470949f189d2092206cca0901ae0364502871d082127be32783fe8bb728441dd825507e2176c02e49ed81d206aa4f5c73d0bc126364718aa511b9258e38f84ed0a9524a6001824892371e0c349479d8f3a1a4a340c7811059037606e8a10832b1a040ca8a0a876b1ce4494418b876a1fea0c3cc35186e061c0c582468a13164428447d58e7e1f52239ca13084a11ca427c5210a9d183e0168115028d109e50789630ce90fbe508860f12350f9e307884e85ef183c213411f931a0fbc17b811f11560f9c70f4769931a1da21f1c3ef131a0f8a1f6c60f07d911e64c684788df70bdc37d45d191561742187c2f71156047c1878d44872b22ac1ca46bf85ee047c35f8ca8875722ac1d5475991561d6216fc2f705bd0b4617b82d08233047c17b811881230bdc048433f823e22ac17b833e8dab047c17b88ab0da91af617b811f0d790df608f82f711560df46b545c7823e0bdc2e346c185ee047c36049e9823e0bdc35f8ca287830bdc08f83c0871f0bdc08f838e86d70bdc08f836a85230bdc08f82908ba70bdc08f85d318fd1d2e005874a8e33002c38c478b8c1e1e2a259c60f0965169630785a48dbb183c36e477387de1dca3b8c3ef0ee10fa64c683e887d726346e483ea93c70fbc70049e187de380a4edc5230a4e08fa4ecc0ed0c41275e38f89ae93a304740908238939703bc0d849c98a36181416349c78a3618143e549c5825204ac11c49c38bc6270662e8c66937f038c25a850a93671bd43788248936326441a08a1c935f1cfc3018716935b19d455a866e92cb21ec4b249ab80561f0a4d3c25904ba08e2379ca0909d61bcc29f49a582220d924d1cbb30b322ec24cecb730a422dd24cdc123133308040ef4157907a055c4174997940a12444cac72909b9264e08f82f7071e132c31a499185420a8c50e429d87e2090414e448d896212341634805806a0f2c0a84705941a18346ae46978d2e2abc2f046818d02282210ec21d04462382024c0490c3d002e17b8705132230844c788050015264616f800a931f240460643ef9bee22cc6fc42f794222f4c5ea83ef05ee28221f7c0dd1409047e4c7811f09420fba4c7ca0507de00e408f498d9b9a0c8c6e5498b9d320d9a402c2d1012114be4028a0e89f314bc27c83629313023408a8974930f045c4c2c3d50765260e31a8c0e93030454014497f8246049449944ef811a13ba4bec23f058214ce29984b7058d083e10788e092f70c4418249798a5e14cc11f484b93a6212a149ca050c9617bc1494977847e133c2e5842a902f205c5054975808a00a24b9ca05047e12242d98860805300a430f4587820a04bc2c349718b66137207bc0f701ea16124b7c58b020616124b6c5930936202c4b5ca930a9925a62ca8597143d259e507823d12cb13b42814963952a130a4aec4f908c9254e394849f0895253e1e68a10929716543928552834f10440d3869a911f090c33943238646223c5074131805a187a096c131025a15224a4c1810c75083e10788d88837107420d494389fe1b7a49fc4370835019e0398066910f0804443493d8c8e0922494c6490c79249e27f8828923738a43c4884f122b38e471d845f1c36388a16bc76b0d250b0e7118e3485230b0c14882d692233564485cd2f1a85240661a817b186d23f642c850e91f71004262841f0f0213d412448f98b8623840e2864091a320f427a882e90ab383c711461b90aa186a466c38d07c9225e16e85cd112d230e61a865d186d057662f8c6682a705740a9866e8d331a640c085e09183091441448bb84ce098411c48b9831e064411c48b78b6608fa45ac1e90212076a456cc350caa30da455cced047a33ba454c1ed03ce28722d7c5af0b59229e2e6895b05ba225e08286408fb7282c37187da912b16b411f48939b0a) (q (ReplayFast.packedGroup 6 0x315c38c836b086210d46b280c7058239bc5078db71aa200140dc86ff0e1627544e7816f0f02263447388ed15a22bbc09f820d14121054452832d096e25a42c441b98d3a1a844f38ac91712268c2768acb0232150c6938a6b0646223462a8ae713be31b40538a3d08423174633822b0a420b1c484892b1c820c1c6448c8b037206fc0de86a3132229541238af1132d050e5648b89134613b456581190a86349c535832318aa2b9c63680a70e9e32045188a3d154e270c2108759195631743af8aa918ce11ec4f18c7d0eca351c3b48d5d0eee35c46c28d991b5e293c4f98e271c7212cc1f3845d1c82262c1dd84710dee169471a8e231c1e289c6d58d951b0235bc6ac8d431a5e0d0c6538c930286070441381170ff52bc60198278858f16242a082c695930c5404d8ae6882b283c1818317159105be5688aef1402083420a823f02de256c1074415941e1f64213436b942610542074301933a1eac1808b8906d50c0618a830095df284409f819514260aac212830d07162b9c576c35306a21e5a573c2ff14192b3e145827e904f12dc5028827068e243c4cb4a01841a2bb210cc9f31c4d04fe09f8a1314220eec1a58a01041a0862500ca0f0f0226344798ae68813102426142198f021f5c262413f841a04fc57682188b530c844fd414394121a8c500413f92b6083c0b78ad1041a050c381813e82872b44106895b041e05bc5778acf028617340ca85a915a208344ad820f02de181409f45a9926227744e6813f0f0202ec4c6869d11ce16a2577c95b126e181409fc781027e1a4a567c95b14f224dc2f78a05079628420a1c7a112b6083c0b78ad1041a1e04567813f126e050c3e8897c8c4f251c23e411b93ba180c31341138236044a576c781027d2bae36885d095cf284411d8ae695d3128401c8a0495cf10941c142c38b4a289c1614ae58072152a571c23b04fd08664ad8a5702de083a105c20b04322632570cc89037a322a56fc1bf140331746458c671401086e10180a510250836106821b13192b763c0898d0436131256dcac1126d2afe196808f05f920b6450884a86030cb404783008d3f20b455f882a8d2708fc4ff86928b5325342d4869e95b30ae417c4ad7933a2e744d1838e95ab26741b54ad398d231f45454ad183fe085c4c64acf827e050c1604acd93c6351a565ca0f11162b262768542958f1d0450f479d884a0d2c2398a610d59050e3f5879c827f050c09f882c958b1c3c64f4ac18f3e1e9411f441594fe105255cc6830d0a08fa1b5c9a306d5208650585cd12b6083a40ec401103a20844b7479192722aec49b40eb8f2203aa55ac6090b592ace46f8ab711c12ac625a82d907fe08fc27d858686170c9c18582fc8043282c3a287d2803f008400f827a955715442a78a2500721cbc0a34971861225c2534c0dd140d23961a18c93194d0d762e688e48693035c1bd403d858a00f416640ed81da0d221a1c8ab06850c1e455874f19060c1c64b875919561d7c1ae847b13c61d946a387691aba1ddc6b88a6907cd174645585d0955322ac1ae475791561d5a553c8ab060d1b5645586d486fb22ac1be4aa5942210941a283829547180c39f863c95430c845074a99869e0eec1d9461f8402075a021c0a30086187a211c4230d152a5607783909527222c24f854a8e0b35243824a8f8a3a1c7c38b415d992e178c305815c870301fc03e8380947f0f34459837a936726cc504499b8b8619443204887933628fc443466d986a19b461b4a8b992a31743634a898e8a173436f4a87881a29ea542ce371c0e1be2494ce2f1c6223d44944a838c462a3c30c4a8186f6037606e8a0894fb038c078852e93e327c4507440d8c9219342064a7b880220cc27b841e8593284416483bb009a0e0a4f8c9f108050b7625b82dc8587383c1614a79879a28423aac75515161ef22cfc59f0b46121a455ccb50e5e32ca048c8ab0122297461540918122310a52ecc35186e297461049299c5e24a471847cb8a4e1f2a1eec3dd07aa2382296c23104ed0a562968531047d05e6506804b065a0a520bac17902ea2872271c4e306c529de50f86e7133e1a6a53ac829157a20aa539c93b155624c2537c30d0476008a536c35714621882535cc3f0c6a299a534cd851c7236647138daf149e27ca533cc0f0bca281461f8c41120230842dc44ab813607a40edc4ab03b5299618b866e936f26dc00443b987721fea531c2c10c7111364ad844c94bf17344ad88d8948300e41634833880209243c0883293c308f413f49718626287216ec74505b91d5627485910aa11d3e3aa874f1912322c6408c7514c631ca0b2c54d02ca152a3d5cb9d133a0a423b9c029140a092c30f823f006e25c23b8c7a10f550fae1f58772872b0fac3b8434386860e5216fc2df188522ae0488c448ee727843b9447993c238521ecc4791b4e37021d5c3ab11560f6469c4a15875634d24f1c3ab1a6511e623c89e287d337141f44797814e2902397c72f14111a2634485f90e3a1e5a4ebc0c701761ea450a4819819220624dfc51d13ad25d606889be8117022c4ba47f58c061fd24e3c51d0e6616542c447518d0a13943a842e9801a0ba24d6c7a5138d25de06689768e0712dc3814929874a24a24c0c9ad141d13c604b898089bf19f426f84f106c517ce34185b30be616b219ec23d0679179637d85e494b3) (ReplayFast.packedGroup 6 0xebc3f38527075a0e9c08683d7076226144ad873f096e2b2431e813f124a12541a38a4112e207940c4851081972a040d384110196222c16381730a3a113a0b9c5df064e28740f881f90326026c0f140cb81ba0ebc1d683a7076226143f38a13075a0e9c1d7895b137e2bcc49081930f02103c20588e311e60dfa040c0cb02e6283404080cb14260eb41d383af021a282427681cb0d5a298438f8603075e0ec428e89ad137e1ff439f809b121a08fc16c824f09721dcc2024a61874e0eb450484ed0e3e0aac54083af076226144ad84ed0e3e222c28e89bf0f7a202c4908b030a5d1ab606580811412072c356819314251ab6509879d141213b438f83ad11160e2c21681a707e62be424d81ee82e7282427681731419084650484ed02e504b609684010492084433f41739416282433c871f075a0e9c1d783b1021a2614301873b137605cc40b85bd14be248445889db0e2d0a3e50986ad14c20e2a0f7c51d0a1215520e5c9ad157102061d787e7075a0e9c1d88a0d021a26145048081156e1e040e580cb141a28241d783ad074e043430187e712b62b2455c41cb8c060e9c1d7895b0e7e26fc579892111f10206065828f0396284c04080cb141a28241d783ad074e043450983b112b606543428ab90496101406b86210b9e298a040c193141a2824276871f14260aac1d787e7075a0e9c54081ef141213b438f83af075a0e9c086860307622614509895b0a3a26fc3fe892101022bcc56e883908160fdc5628a65042e125457a4af9834e100a57bc2e304ed10561f9841495eb135c5594a638e7e291e25b8a6293930bec523830290070c8c572428f94121c7c509828f0f02200c0658a0d14120ebc1d683a7021a180c3f3895b15922ae2401c193141213b41d783ad074e1f9c1c5842d034e2bca147c1cb051e284c40180cb0396283450483af075a0e9c086895b032a2ae41b589bd0c061cfc25b89c9098a05fc24584009007064c5048803124226fa401c3ad071610b41b589bd075e0e9c506810d0c061f9c1d8895b03de2b1456e880295931cfc25b817f15e52b1e1f9844e90130cb405282f8851f284c1d681930825072e57b892b01962834504828f1012072c3d28ab9137d072e509892514120ebc1d683a7021a24ac49783b112b61f9c56489bf09da1c7c34286831572276c12580ff01f210142a580d70c422214446837f0b9e2acc31f8a6311e223ac0e58ac690132adc504892b15f6249450483af075a0e9c086892b125e256c3f38ac9071610b44df8ab915f203fc580428f81962824495828f0f4a2ae44df428f8a3a282449589bf12b60ec41d783a7075a032c4928af7141a2bf45098a0912562b243f384ed0e3e1a143418ab914ae092c07c828f080a152c06b88090c422bd42e7821711bd2c0e2e181c715652c062e1863f15ff07145594afd81962bdc504892b15f60ebc1d683a712562494509895b0fce064c50484ed0e3e0dac1c589bd085a279c57c89be95f71e9455c89be95f304fc5794af787aa2832403c02d04ed032e1d383ad07620ebc506898501962824276871f115e246c3b6876b0f06256c3f388071502020457948478dc6211a013c02d004d201e3f38a13141228344c2819515ea201c1fb89bd09892bd650484ed0e3e279c579c4ed0e3e147428485530c862bc65748aef864609da401ca0909da1c7c1c5836b085a26f44f3880295cf035c31048038a3a142426288030c8507be43d89dd0a56227c43940cb915e032c0668a57158224ac0f781e1051f0ebc3f383ad074e043430183b1130a284c4ad8a090e3e2b24562842d06f60e2c06b8405005a09dc13d82e3051e04c2562ca0909da279c5624ac9832a26fa051c02d0146009a562ca130372140c2138323080209fc13b828b007200b418182fd080a148406b86210d6e173c081812f0c7d2a0634d83bf085a2a02546c0dd08212806070862093cf170c04088df036e14fa4e1c09f05f1265e4ee852b0e2d02060c081c711bd01b61bf806d06f602041bf47e7862a1f9a4c6ca1114261074356807f07050df611582af133a34ec1be4811896220424c5c6c9068524262e7863891db281401a88b691cf29e449948b7940a035c413c3cb028d208639e86790f611c661f887c284eb0f2c13a470d9d0226f474142af9aca0abc6b287df1acd0abe50782af1acd1c2e1158c570e31178e64185e28dff1f1c39f87168dd3109450946a18a9e2a342a9469d8dd206fc505444f8d62190c2a5810f089d11ce24888b6882b1044227869a860f035c3c94301941e1f5c43d866e858f283c3b78aca8457312c0ca8c4c8383282c63a8c81138506e6509842505560e2a0b7c09b062a0bea0a1ca13055611ca09fc78114be1e044c688e711da05bc5688a1315de04fc106895b141a094c56e82b90286327c562870d0e02282420a832d096e283c20a84ed114a150c0048589111a25a20a1c99d027e284c5778ad1041628040b78a0d04a62b7415c83010df6024441081951896315c38c80f101c628441b584351aca31d47038d8d0496031c7378d77141e36dc6a8820d1b463a0c2438e1b14121054193832d173a34ec0a1899d041628040b780bf141a04fc568820d15de284c1298add0572386c07880e3090e3a0c41081951b4635dc6c68a111c0e0c045048415065a34ec25b8b9d064e229437d80911896)))) (q (q (ReplayFast.packedGroup 6 0xeb40dc8039111639bc0408c9f074e0ec44ad85210136029417a879717122e746db80d70c42268c2e78a0909da1fe44b6813f181e100c1bf86c111ea317455980d31432133c4d640d389da222c70383f312da176420187f9181e1eac37d809105b21c2c5c48b9d134604642fd8e1b1aee282c63a80d3184229ac1088c6d0e9e07045538cab15520eac4568ad3067e329c1a18a151a623524382875b03961d846c287651b321da46d78a4f1a76053203fc06d007202040b98a0d07620764409805106ca284c1d6838b1412103c0448421083a10b40dc83a7075e04341dc8a1d064e0be44de84ed1116147c4b6807e83f719f44ae41738102327c05287ab00720eb41c58a09013614843fc8a6704222e745c489a3181e1b046348c5d0df6024416c8c6b0bc632ac55486c50152029c216840f00da06e473783a7075e283469d810d135a308423887ab0df6024416c8c6b0e9e2a9c1d58521111625b44d187f9181e2e745c484ed1c3635dc1d683af12b636342fd89bd00fe36dc0b9850307e6100c3b685d91c0e22b464985d3194e1b441a185d1142a34c46a387050eb6072c3b08d850eca36643b48daf149e053463a87451432133c16088f882e71f741fa84cf049e172446c8245047105362fd8b9d171235dc33783f3080620f42ec8e07115a121c4f9822b067e1ddc7138d311c72350c2598d5b08ba0d1c4668d81089e365437b8dab058501fe445895b0f421f5c180889f11f620ec41b88730b8624b44e689d312420f7447c88e90e72287a036c3d51419014e47982488073014c01c8a13032601b2037ce1100de24542d284b30dee117422788cc80e313fc4dd8a7480db282c3a287d280a70eb40408053076207641d383af00fe0e140f5881300a202ac036830904fe1b54506406f9c36388c5424053807202041d8805303ca077c10381f90fa5014e2908039074e0ebc029872f03d6282427681730dae0082029c08100a602a450983ad074e0ebc1d881df015601c406b840507160a8420e842100dd01c604083b103be02ac1d683af0a42284c1d38385141201c44b8827f029a108436a8a0c829b0e9c1d6838500f21b54506405381020ec41d383ad0a4221ec0fd81e503be014c1d782f505d609fc504814d01ae1e5c339828714190bb637b844e83f7284c1d683a7075e0bd4175838b04fe107421086d5141900e65098081075a0e9c1d783b112b6065401c80d7141201fc0fd803901ae0eb41d383af05ea1e5c175867304fe0a1c50641fb8f2e000415a838b081e10742108089054201bc0fd81e503bd07ee10381fb03f2282c33d867d0b9a291c11f406f80de25c413f42a1875a0ebc1d883b9141901be03787e680ff204c0ec80ab00a204ec0f5807f04ee09ec0318a5280ff284c20e86b500fe0e0a038c4ed00e201bc13f817306461cbc0a6c805029a054425087f680730e9c1d68195070a020409f83af076200e440183a7141213b40ca83af0a420a8439781eb03ca05cc36b8a0b155e0bb2401c81303b202ac02881eb0ec609fc4b883b914191d8e03787628fcf25c450e806106050e16509841d070a01fc35a476392e2287403082fc85db282c27f874505d91b5e1d682f1141a1b561eb899085e3284c20e84310d690a861d383ad0102282409f8039032a284c1d881df01561b540fc82f10e52053403886d703f202a40ca83ad074e0ebc1d8827f141a02ac509828b05420c0c202862103421d8a178c3af074e0eb450486d503f202ac29084ed032a284c0b9806f0dae0ebc1d38521075a282409f803909da05cc17886d48ec7105c386c41d0842287236bc2e30dad1b561038a0b155e13fc176ca0b05d90bc6054819503f228341d683a7075e0ec40558a1305160a8418184050c42068420b842100d904fe216837a80730e9c1d68081141206541d783b10daa21ec2768a130fce06e44388301107e04fc43d84ed1556284c17582f105ea09fc13b838b081e16640378039083a108404487f70a961cbc0ef814d00a626c4506413f9026076405580510e5e04fc386854a8e971e0c52f46d590f60e9c1d68081141213b40ca83af07621f9c3a587d710f613b4509852105d60bd413b838b081e227c01c841d0842022443987f70a961dc439786d503bd1d2e40981d90156014439787e71426147c225813f0e1b2ba4037827705ca1b5e4b8841d07151b56029814c845708ac4ce8b89173a268c36a46c18456267451543ef8e1a0fba1f3c22b133a264a157c70d07cd047e157899d045622ac08f46bf855e1b5a187c22b133a22ac18746bd933a08ac35f46ad855e1d8a23dc2af08f504664ce8118867f08ac4ce833e8ba7267411586bc8b8f26742e34511933a08ac36044cb933a08ac4f443c1933a08ac1e0438f933a0e3a148c99d0521128e11584ca892b08ac4ce85d288e308ac3a5400b8456002c62c8c7088bb1c3422e444f8e1a11c21a3c2af1add0b661158c56842308ac62a41cb855e35c2040c1cb010107c60f8880304fd07c644584a30a95072e1d683af07620ee4506417384fe0c8c09fc7e715ca09ea065c71f0c862bc435b408181021f6406582111419032e5068a13075a020415c828f141213b438f841d084210b43ce87d7157a0e9c1d783b107ae032c0408a090fb2072c509808105720eb40ca840f08160a3c50487d91572107421687dd0596) (q (ReplayFast.packedGroup 6 0xeb40308a110bde02ac1fb840b029902ae00e85210762075c0ec8051075a06e40558207141213b4509801d0a4200e450283a7075e256c0a689bd0d6a107421081650646222c3b1827e82cb100c1f980cf007d057e3a08008829b146c28c820712b6133c0a685ef15ba00fc41e88d1098a15c43c184c90a8d05361ed8a0c827f04bc2a440ad940a118447e4089952215fa036c4990b261ada026c77f05ad00fe1988249096a18ba00ec039140a00743948a0880770e0c1bf842d1519007601d801d032a008201dc01d0326284a00ec039140a17bc22a8a0909da01b450983ad074e0ebc01d89bb00c200fc191888b003a09dc13f82b9141a0f6c14586f70e8a02b445388530456158453d403f807228145048455007625dc026849104960eb403684ed142206e403089bb0bde284c1d383af0762152c01f82b9080a022409f80dd0abe1104223862314f6243c48388a5062a17b452f82fd02ca18ac31485bc81132824276895b140e0b0c06e815f0c4100fe1d6806d00722824276803b142206e422a80611376284c1d383af071610b401f8a0c809b26ec1fa8a19047e133c3a5403b8072281431a845500da39bc60683ad074e0ebc01d8323111609dc13f8a111c0e06e46bb804c80df100420f404d9116349c1918c75141617ec6c68e1b05a2024438582d918ba31ac3a78a091b6e283469d83db0c1a0a2c61086f7185602b461f8b8904222b540e085b90eae128c3ac8ad30ebe32b423d8aa90eca278c3b48d471aba072c6c28d991b5e293c4f98e270f1201346448c8b037a0222026cad50b72128c3638a0d0c1a34ec6938db70d920d0c3e983471b0236546d58a2700de0f8c36c86bf0da61744283804c81131a741f8404d973a268c288401d91160c8c011827f04ee281451d840f029a022400e403b807228142f78455141213b450983ad074e0ec44ad803b07b6283201dc03b05720aac03082c3085a0fdc09f838308160374026855f080219fc5068a050bde11042af83ad074e0ebc19c84470a96241c2ed8ad1054100ee01c8455141213b40368a13075a0e9c1d7895b081e0e2c205842d142206e401d803f14190ce6250827b07e2098c12483338f021312161ca050bde19bc20188371076126415f854b0aaa25044a285a30586287c103874113f1018650285ef14120eb41d3895b065200ec483842d054e0e0a01fca050bde13b401f8499057e152c4a385df0516177201fca050bde13b420084030a861f7401f8441081a0534124831515a21fdc24884ce807f1f743ec84ed0b6611cc1fa854b0bbe0a2c4d685dc807728142f78a09065216d44838b030a7d0076191876113920c0c056801d00c20ccc01d803f067111561ea8a0c88931a4427e440d857202640a6437b9352287a153c5c311ea2aca05ec31513f501b601c8a0500da1ca4504406d8fae00e415380bd032a282427683a7075a2a0437386e1140a0eb41d383af0762256c50c85ef141a26144bb85cd1376295c1bd890d12420afc036437b940a17bc43d8873113a226442c8a3708aa103426784910a1d02f601c8a05017a1ca450440bd8fae02f215dc20713f102f601c8a05054e28242768a11057617bc43d8a13017a10b42128a0707e619bc2da89f1106e20ec4538457057d02f615389bb0072281450484ed0bde02f443d83ad074e0ebc1c5837b01ba281c2af89a1133e112448682e706522a1a22bc7350e8e2162224ca0510e60b942068a3b0c450aee1ed8a0c817b0a9c01c8a05075a0e9c1d783b112b62494497890f0f5228344c282bf0b9a282427689770652295c05e867d09be2a0427182490d96083a153c039140a112450983ad1416064c3eb8a11054e282401c8a050bde21ec1d383af03720aec486889f10e50b260528456857713b443d8a05057e0ca4201842d027e0e2c06e82e50c8d0a9e1d68a0b1426064c3eb887b007228141d383af125e243c3d08a0d141213b439482bf0576243c497832908060ec41d683af074e2614497842d07ee04fc1c182c908160a9a15dca13140a129c15d80dd0c8f28ec22342a781ba0a9a15fca050c96126428742bb85760afc14742a7940a0e9c1d78925121e137430c84a10c8e09ec20082a707e2098c1248ad10f02200e479868c82cb09dc51d80ad02c91976610865c8fcf043c2a74039807228423e9cd3b141a349c30689108ec30c8c43d82fa8e0b21ec2a544fd89fa138a32ec5c70cb91bde191887b05f91b5e0fc81e28dab1a74123465d8946260c360465591460022286c6550cba0922238c50912ea12d420dca9b0b1d0f7652b83b9913e21ca1c2c50103650cfe6448c928587040c097863c8543098c12442878a1a14fc0e1894884571adc57481738d422bbc2a7414d959e0c0a086c4310835034e0f281f903bd0206081854880ff23ac4788a1e80db083c4234039942600e40c98195004100e601c8a1301020eb41d881b900da01fc15c80d306ca204c0ec872f021a26ec50484ed040e222c1d6844b09fe07ec24d8493099e173452f86970f06069411f83f70cf62be2086c0811426034c1d88365141213b40ec81eb0e5e204c103807f057201b41d681b90072222c1d7895b141612a4178810d0896126c3d0851f113e13cc439852f125a24842e18aff0c8104360558051141a0ee450e832712e20bf2069ca1300fe363415a82b900da) (ReplayFast.packedGroup 6 0x1752554c25302dd27c66338a02905f13fc41743b7876e27c234eca0d1a76183434e4a638802196c2ab4807900e10123a3c73b0c06265a004c89d13721d1c004426184c2298a1dbc76f084d060e470820f030609221b3c3b706cd265e38f8996954f277429a840c953b0d5c04641a7834e282254dc19701d92a36216828e88eb282c39d867908e916761ab86be89d7262c2ce834288e328ac1d5409d89d602721f4c0d108e107ce6d583e8811b02340f94a2f8f2e12a238dc71b0a9d023e0478a2e91fb1cfc47e4a8b942a351a449cd5d112522566d683e8834f13b438f81a688eb282c2e086e308e91f1e3e38894925f13a44974a878b9a225c32086510491299e33c8847077d203e276871f140d0f963628826871b173410740a3871a0f9204fc09f0146299a19fc5c311b50286050833e88eb11d454e880e8ca319443298a1e8927222c24989628d0f13ac27b8686950b094c51747998f32101a0f9c1e9021207ca540c2910b7129fe6ae82de8f570ad415b87970f5529f62028412933304244cc4a778cf22a3a536cd9b1b5d19a62bc866894d730d40c48c3694d32a5c33f46e7907a20c2050cc7514161b9c0508a8a819f039c06789f08893148c224450d986a143461b4a67865a10142ea4a63856a223a355ca0f0d562b1a00bc017002629b2075c19b002603aa3abc0c70176298a223c8b10d06111a12fc011001e097a1d5c75707551d6655383aa8d5b1d5c3ac445d954e1d621dbc45d076d0e3622e838c8397072c3564a618396361a16fc1cb1b090b6616f82d88123024416c4a2b995a2aa2108cc41042104b60968a0e8da31b4450949939326284a4beca5712f91e763ce8a12905b03cc53e4819817620623d6c2690f5907d639781f48fcb1cb451546298fca18a2183c353060d07ee27081fa8bd31d3441645af8bd216ba529c0c9017e133a484ca6906f1009e08a80268ba324242e8496d899e25b2523ca3113250de61bc8a10868320fc1a04a418b96272251fc2ab06220bfa03fc07f1c6127ae445896309262ae24e4ca0b09fe27aa2dfc5bf156606dc55a410b9392289a083c10b020e08e2265c4cb0ba128e61298315157d177e2ef8e2e91d723ac7184a358aae107a515c88d146d27ee15b89fa94331cec33c8716805f06ac01781b082bf26d40af49fb880a28c418341f183e209ea4fbcc931315209e4138ad293d3289c4e4cdab137f36346ca447181c611c235ec2ab06690d0e35e8342933b064c10185d693271094158828e931b1344471498394620e2a294cd8d1b3114962928529047d103644f840c8a1713d4343441b8a12106c28546819376211c200868088ab1ddc22a496d95820b0c11f495d8e9a19524a4ca31051d24be41e867e925b128c362491584a6141a0a6c0e70299244610181931025242662e84ca91fb12dc31c43dd90f6147c1ee427d87e209f210dc193043523b64dd8783115e297a466c4fb08d522ae2e48546914f282c4dd84ff0e8a173434b48938396224c527489994ce08421a3cd5b068d214606b814a909728140f4811111d9209e2ce8c92900b269c09847e78a12151c2a840a18946001456f8186804f028401343c9885a109428140c58792108406241f38412078a062c31903e61a2a061c0c30189105621684250829138e271823e899b13343ed82488fa729dc504459d8c1631d21bfc37f0ba10e8e7178e31090e0e941d1859c8f57285c0ec46d59912322c0de86d4860f041c183477f9426064c1b546e798ea324c54586e70bb106fe6448c8b0bb206fc0de85f08ec7322464581bf037a0fc23a8c4791c4d1d2e574854a8e8307940f146d1946206e21bfc44f0da10de61bf8a7f06f11cd651885748e17349c5068d3b0c1a0b5a373c8c309451b8647489688d971f9c2a5422b89da1654392822a8d931eac56a84ef17111afe04d83648d3b350c3104691940a00d4413408b8f562b540458b888cfb32ac554467b806a021a323cc3f042118be08880ec8c571e5c0ec462989ca13e2310cd59068d183e649860e8c3b16e425144f98cfa13e2307cd43194e0d0c69745ed926e2ab449d45df88a238c22edc6e30bcd0abe6ae876503961da46c287771b320aba2d8c4a318d1168e51f8934889f128c36343ed87da18742274545858215120d6c9090359163e6ac83471b01054e2c881530b1d144661a8c37030e098c28642af93ee0aba27ec60f1409137e65383428993128c6348c7c894f00cc152827a818b031450e429b8f0a0a6a250c27f146a09f223fc8f91471115642882ae88a30e8c1d28246888f16c42df8ab4860f065c18344418b6a1c742338619092e070c55c83be885716d41df441d8b9217ca206c8770f4221ca1eac9a1133e287a1d8c695143d0ebe11f83ad89f61d421d3c56b0ae201ba19cc561083d0b5e36986be85871db448d42a1936a212a145c2f11421059610b81ff11bd058e33d867d047d0536067840109ea120a055c8a50635027641e8980810f0c5413b406185fa11fc532405f94260aac3ce405199121a7464540398b9210aa00ec01d0a3a00e41ea8a0c8073284c01c81950326008201cc3a7075a284c01c82b907620ebc00e85210fae0bec56c809d131a017c0eb81d900a2021c50e87fb141900e65098039032a064c0104039803a147c00e85210762075c0b18039140a284c2288a0909da))) (q (ReplayFast.packedGroup 6 0x11f61e58a7908fa28124b0c195082512ae08a84aa810b28142f7893d0c35020e02a8083010a28724a6c19b15cd24be1e182551309178650589bb0bc10d7e1af8404869f08e41a78ae6924f0aac507429d853a091a1b2ca1706c9248e4e884a8923329e449983bb1421119e39781e908cd03de27f80f68b3f167c03f45f7940a17dc26e408f8556023a360cae90aa504e656a813887cf0f9c3608a0491ff2994413c23d04ed127e28e84e91116164424f87210aa91f8611f84b70fc1199e397871f03b10b6616c8c3501220b446078c0d14b630da1e6ca11079a253219dcae9067510262048a0e89b7136c50241358cce04d2355c6b30d55136626c882689d713ac50447c7817e1f1a475c25312dd11062208a04876f283c44583b6892b29a4507434387820d0a1eec7d707b90f061e0849491830044521488187822c920f7c0d103dd21b65338a04881b1f5c20647cb819a26523a3c0bb0f951c6e1a588b312b6189a374c51d0acd037e00780de8d7724bc507409d813a283a32ec6790e8d057e4b0815e89c31cf453b40cf81e2033a161c7d90585005e007801686b70d6c0cb89d888ef284c23b840e84530944114435984ce2202130c35904c111263ee8448875b1f741d640eb801e03aa24dc3230d75034e47588988037064c0694019803600640c3440b8b2a1c6a1b1ca791265060601986e8826f284c43182f510ce283409b849b14160d8c52b824f0f2e0604134822f048a20520c0ca0f09da282209bc86710c604dc52b824f0f2e283417a818104d2091444788151416064c207840b0979126e270849b049e1e5c1178a0f09da2822270ca5709c2282224dca0d05ea09a41b18a57049e1e5c44782450936102c25e449b83260bd4207436389c228220c0c231142104de27d8a0d026e281443182f510ce0bac134853906c60604508886d0796219c1b1865d032a2174088849b03f6282224dca0b021a282424d836b03720e2c069843512ce10843b8486d8f2e08c4460465d832a10b41c543c988c21a3a144cb2b141d06060ca840b081d04de0c08867026e282427c897714ad0606433885d026e197414482f505d609a429c8a0b1422284c147842d084a0f245048a0f07e608f404d877f144a1fdc20584370e52142451d85b514f20f2c29f81c70302070c470892305cd0226044803e88b7118426a4289942223fc48c865d026e21b443182f510ba219c17582690a720a2432e813710c60bd443389270f2e093c50484f914ad0a265058a13051e0f2411e8425141e282421683f301361dfc51287f70eaa102c22d87290b2e16542848a3b0b6a0f2c4ac8288924f15d43c288159376249a374c2a50f85197650980a9014e28c450841398cba187209bc6e90f2e093c433853914ae04dc09c881514111cc6505820113d91ba617a82eb0dd213b450446e9941e0b3c11782c50dd2284222dc73108b52cbe5028947093e11a24caca050912251c4ca458d904620942c64513896e14c42894b2d940a1c8451d84dc965708bc1624b29940a26562d98994954f09944044311941e0c4403582c48f971e9416587ca926b1f5c5534933926624d2571c3bb15c508a612182288a9b1adc2a9854d059e0c8c162484d8c8e18d444c461d9842281460686350c3912f6458895b09792116422884d143d2c9e04d8a3e964b125426f4b23859e0b12590c89f085107c62ee81f086930d24508474b858a09dc167874a80bb00f402e4b1f94161cf434b44098aae10223e3c5c90f8d24ce5618932963b08e421f8a4294e722cc4ad8a7294872744521415d98ce0704641815c963713b443d854e904f08fc4bc87c4892b2b5437d8c2b0c8e31a424a88271411023e188808e89371a141b141ef81c6126c0f744eb8ba613aa265cc75099501fe03f8e2e88a3114447b4b1989660bb4051482f913e20ba0c3c187140a18d258bc7971172187a4c3c3c3130d2c562058437141613fc0b54b13914a0cb43ff4b1182260f0c1d94b0b84ca2c2c50945499116127c2a445678e7e159a587c49f0a1d25b61fa896c87731f5c1dc4b0d850a1772585ca1106960f6c09183bb076518ce19584350c650e4612083908cd310143344b098a6a2082583c47b0ec92c1615185dc92df0c54202808e82d725bc0b54b01812a0bea26dc83b09b52bfe2d983ae88831104504433388020ccc1244afd914a0c0a454c8a903c5299e50485b50c32070c1df42978b6a299a020c041052d136e41b8401093a136a34cc8a5065a1a6206fc0d501be005a0dac1b513210a264308619106607140e186630aae0a2450f4a518d062942534c485080229a21d7c3f5075d2bee3318556873b0e741fc44db89b6143a41ac4ff08021e044dd883495eb0cac17e4af1891a08fa577c4fb10512b9625c804b0b09224e4f1889285331e1414c4acf941610dc07781aa939710dc54a49c3941610dc4e548eb8bca191c31a466b91d638ba334c32d138504d633584db025e04d42ab866887cb317463383e51411203e4078a089597324c5154ac987962842520ca0b13762902563c9e313e6224e6a388928e231c4438a89308927149c24946a795aa1a9a562cabd1595072e6ae81ca955f07ac34548b595d6182c5044897813622d2353c5e50c8d168e2d189308bc3282c2e6889702b717840ad86a6830721a435f415b82b6060a556c32d014a) (q (ReplayFast.packedGroup 6 0xaba0bdc17b0c89028605084de8e031f5c50d46a19856191a34ec96f145519a655382b50cd1118e39c8462835b1f8c0d6464f83f2081450e418d831a193c50242f985f2229403844c3941e1f5c261465f91ba2b0c46d40f7818e1d144be889f01ed19666408c968cab251c58745f18e721d3450f42e18e8a0b822c5cc35186e196432f8a1e8acf170c4ab86530c891556276855482e714240b9435d92b60d7229bc7a30a6514a6167810a80ef01dc50841738e3e05ca21ec4ff113e10f2285c89f1029139e124884709ee1b7a252c9fd0596265a207c5c311f90fbe3f78aee87b71cf44a143a9942610dc23b436394fa284a14ec8b30752239a020ca0d07e20f84020829c80fb13a403e427d84d609f21adcc5d09d508ae41288230b1507c64da874312b2195203bc07714260d441a9879683ab2b842f885d88393180c4ad893080ef01dc1298a0c82e7139c350416d928e296a0b4c23b04fe2b8c1b1414f94f20eec49c407780ee283c0e981b8828f0c8401a878e826f0eec1ed83b282171b040b940d5877600741d9407d8b2220f428540779412026c06a810b03a604dc1788a13101e08ac05280a903aa14dc0e4871f075a0d6c3cb840500022a341b5841307160b2c21a842103e21a0c4978a5308221a6c0a78a131422074c1c58425141e0c5c50481d50a6e07244b1807d00ee0ddc5748146829f03740b68303114a2834193814f02ea1cfc4ad83e902d211fa0f8c10b03a602a450981d501aa08ac1ad84050f2e00041d6809b0e3e04dc4078537047e124c50683cb0aea08c40f8828506060c5c03b849108950d6e1d6824f15360c1c57385cf12b61d5c1d784cf094908ae08580a501520354509809b03aa074c29b89bd0f1a203c20786b514120ae420289fb085a0eb438f8a9b15ce173c39f860312b60fa455b89b513521d5c32084cf11be279c1e58223103a100c33a8885111a08f41158a1e8217282c4dd809b14121c7c2768a1301aa282c085842d140e037427f83ad026e19e405481d503a614dc0e489c90b9e05b45738797080a000411f83cb0aea1c043c2896314ea0c8c57e410b83a6042c5058679015207540e989c90b9e2b9c202838a821726f435a40d981e2038c07989bb066503560ea81d3142602a450484ed0216035406c88a681ab14dc0e9809b07de281439f85f90216159c4868e411412265c6db81b91aee251c6938b8915aa1bec0488c0d01a631b44d180a5173a0f9c63485e307ca28ac4f18e6f09da002c3a786ad1c0e1c840368e1b1b1a17ec4538a0d0c1a03543ae848708f61d943b4845513e6293c6d78d9905be357469d8d4681b310dc20983f7080a03641ad410b813628242768a050e7e0fbc4a385f90e1e19e4341868514161e2404d81d50a6e074c5098a05141219e450581371b6e17ec6c68b89181a268c0528b9d07ce317463a86c7037235dc1f789471a4e2b5437d809101a631b463485e307ca28ac4f18e6f09da002c3a786ad0152381c53c872100da243c5068d3b1c82183406a8d470ebe121c6ae847b0a520b7c3b28e1b0ed210dc4b0810b0d6a0b8c202869d06b634bc1bb898b0ec609fa3c4c703047e0fd44ad8a0d099e24c406a804d161600fa1f7c3ef141607540e98a130152180c3c48413086e0b8c20286b506b603741bb837516591e26506853703a6026c50287211c36203c5498d2707de282c6c681b91aee39bc63a81371b6e02942fd806d181a268c06a84871c0e14a22c0c683116200e2294cb8915aa1bec04880d318da2e741f38c690bc62b4c51589e300161d3c1d5860d0eba11ec3b28d3b1a8e357416f8d991b5e293c1f589f31c4e1e2422a8e391c822c6458585a5184238d47118e0f144e36ac6ca8d810d3a0d0c69740d58e4214dc2c880990b02029c05481d30da2283c5098a3104a6075404d82630f6a0fc406a8797080a15d4142830287df026c29b81d30c062814390806d09fe282450c86790652229c4dd89771512211c340878107ea14ec52f891d0e0504de29b89dd0fae04da085ce6f1b6e36042948daf149e27cc1f7810b1c1d0d0e1f38c5d0d8e2b5406983e51412262c1a180510bb200140c3492f94a2282245bc43315f5203e2768a088e0312445748146826f21ec44f813710e5062639f84610c8105262e2816a80fb28441e58a0480ef284c0e9838b084a283c50484ed0e3e0c5c29b8963084210b41b5807d140a07540e48ae9116e051c0a480dd101e104450587010e1210d43cb800113d62ae457a80f500c601dc50e817503120ffa06ac0d5140116062c086f58d821f0a361c355125d067e0cf81c30d8517d661b8c351912322c02886f50be92c7e0f681e294d30144534469181ba16cc3484af589da07c253bc9bd06d51e36155878c837b06f41df45498ff21ca42768a9f0a9129a630585d91416000c570824694cf12d432583fe8c6708141eb8632867f23d419f42bb963e0aec34b4021832a064c01045db8b6a176a343c84708021a1c12442c3915e0b0a52dc7a11485230650989bd13761ad40c98a0a8d93024416c82d10df630843648c0c812f025c01588c0948717e44ee893293e313fc4dd8b20927724ec24489f10f5224ca49dc8af0f4e24ea4f8c489099e1e424f6c3bb12b611f24ecc193032a00824cac25315e9261617e88a500e125be0c98a0918ba27c2345c1ed0d15) (ReplayFast.packedGroup 6 0x22c43681148117137450880dd14621e4c50589bb128501265068005181a0b440488a050d4210ec51c8b9d0522187404583e508e1001632c870f0e261c1c38a8a1300a2349c024808d062a06b40288d271426196404687070e261c3c024813302aa00144a38315141e13b44e78c2105b21bf438a815905720ad415b8a0d1472094c5ce82fd05221bec350843b18da023c48980ed01ce03cc23a82e1086e1f3c3e481610a0503b64528a0f162a05844c089550802166c0bf408f914a283c1d6825300a2349c4a3865913aa273c38786fd0e261c1c38a8a13026a308416c8b9d05221bec3508c6d0876285c50788b3011e064c21b83f71302027441c893d0c7a12e427880ed142104d631387bf0f721eec560882d0a0616cc2d787e9133e04d20d6c95b035a0aac15c82b5056e283c50b84ed141a28e412982fd075a2294197879f0f721eec3d2891d158220b455885bf0fd10cbe1d681e905862844197824b096e1f144258406865f133c1d786910b922ad20d6c31505fe28320bfc4b5101905865078a110e36023c0c983f6826b04d4312408f941e250c23a808f137a20741d589810d3a0fda0acc31505fe28320aaca13164e2832002c95b000904be222882c800b023418a8c0f0cb201245098c210e261c1c38a8a0d1472094c17f8b9d052222642dc8005097213c40aa400598420b64636843b05fa229417f82b9065e18f40bf85850b1214145058c75038204bc58a85010492064c23881ad000a2b4c56f84a282ab10144258a108267284c38787130e0e045c48b892102661b0c506413383d2284c12d81170bc2064c0f18a0d06162844062834b05e2062c327408d93ba1962024c659011a284450986c90f36282c08481e9006a0f2c0b0879b141604240f4813302b2055400b804903c505860a880d70092078c0b0879904a62832046c9dd181e0b440488a13011a1e6c5ce84cb052222646368c5d0d291b264ee86588d2b057463383ab08e21a743bd8a028cdb227c4ff8872822b12743e787c90929023608a808d153a0ad4434465980a2147438f8a131a4e26bc4d686850d062ae45608659141a2c9c1618a0e8cb321fc44f87eb10e5175e1fb848485c324f42da862483ab19f43ac411580560484021c25d0085034e14886fa811731b463485e280a3283408a805105a2024451c8b9d0522034c21d8c6d0d5a31740ae4051822a0b4404881d505c204541688091001628340458a0918ba31ac3a786ad02ba014450941d5973a0a44069843b18da1ab462e815c811f282c639860b0cb1014602889dd0dd21a14341825307ba023c5074051940a07a432e8a0b0406064c2eb401980a2006433681d48baf175c4758111023a1e32311c9bd07ed18464ee8b088ba71b9403e44e1846e1772170c11505a2024464f84e108b9045660781150df6024400582e10d4231b43a786ad18ba0572270c00b0e9e3174635443b801631b43a742e1822a1bec0488a1305c2282c63984cb0d5a31746358c81192e182c50442e18f36303208ac2e10522284c21d89dd181e17e45068115173a30340f48a0909c2267450542e18d92327c170845c8877283414887a317390b8600586110e9d04560458c0d02220a445ce88eb1425022e12b82e105a21bec606811501150b8600682570c46025c61086ad0ba630ac1708115011621346368c5d02b90b8612b82e1062a10ec148891517390cbe19782fc8c47174c0058257001a1d3c63686230d2a095c31185d300161d3c6368011001a0d643508a1711cd1a5650280970d41188e008800d05a21bec6068a170115174e04882d905a2255c61042e184ae174c31185d30df6024400582570876003464f809709e2009c61084b9185614d44268c6d0e9e1ab417081c08c47117437d8091001600343a78c6d1132025c350461198ba31aa2e9c2570ba60a444c48b9c8ba7147c12b800d140a303416880910ba602440058257001a1d3c63680970d41174e22e86ad193e277404b86a118da05740e0882118bd132e6398a0b00161d4c3a7860b18be31aa21dc6fb0122002c0068c0d01a631b43a786ad0bc6025c30e8c68877f174c1df442f95062812040c1010101041621785c90c82041423f405d9422283c11d82ab00b90efe45a84ca83872824502871d0b6a0efc0e18622869f29542ee42ad888e08fa0c8c9410c21044e089834e80e71c8c34a406980d201cc156819114590b4e21d82d28e4f1c9c34a482987ea1312263c7d9098d1b4e01b803509b90cd627f889f10510aa625b873f1019004e009800d05520cd21a3c3471a761b4a144c2cf09ca2a8414445fd8bfa2a3a4abc35918191fce47c87f30491250e50584ff0d310b8644f82e0921b08e40168b1c91cf2814045889891bf14ac4b140ed917203b411c455192d6154246ec72f0e3a077223bc9bd08ed209607989b2902b0ae41c5480f9626026417e47e39a762834306875e8f6b283c00e823d0a051e8e18a8253157d1e3e30287a90a651e3650286a1984218d435047898a561c123aec9d10c3d1d6e11e80868e870c8c17f44238f2a104a0fec1fd0e8104e609c86c6879f1e0c34941d383d60f3c21141d18eb634ec6a34049941a1cfc0e981d10e86147442184ff062a00d420382fd114a01223abcad50b711d0e3018195132e2822251c187094511b6155846c855f278c3af8d4708f6))))) (q (q (q (ReplayFast.packedGroup 6 0x40450287f902da027c5028b2f00be284c44584ed164e127c29787df155119b653b882a8b7f037400b45b7925a16fa1a3c3471b01160e50589bb0fb513363e8878c82e703c40b9405f80be283c50683fb1425017e50784cd013e19e450581951422017c0dc88b30235133604f887f0a5618dc4ee837b0f42265c07e866c893b064c3cc409f9426027c2db83ad141d05a663a849c813f28440b485b7013e12c65068a0f03861e0c28e8a0d04a613b438f8077130a01c419183150ac2153a156c5c50dbd070e28e82cb137619e431b871f00ee0ab415b82b50572070c07a8ae90df608fa0e1c6e501b2160c15c824b0962101419984cd060e070a2c1ca33047e28143648a40813f147404f41078782263c2d8409f9416064c5068d3b0d7a1c2435e82b9056a0adc506816914722e24148871f0b6e283c2768103065a363430682531a7639bc2fd8a0b1aee36dc6938e1b1422381c04f8c0d1616390410885830af6158c20f854f107a1bdc24381068e13363415a82b70b6e283c6bb81690c6e381c5088b9d01a6002c3068e6f0bf6282c6db8d271c361c7c03b89d1026e39043648a05181a03341f784a30e9e1ab43af847b0eca1da437280b700da121c5c48455055e2b1a018c253054a00c2375c35913f502de10081e304a60c5458f8097016e079c4ca8a310f860bc44c842af973a03344d18ad7055d1b96129880e8d930c1c48642af81a6128c2aa8901140a30341e086e4820f137c157409f860e041c04f46bd941628342db8a0f032605a45088a7705590abe25181d50cfa0aba156c25309da1c7c0b7807702060bfc2ea8761013222942a789630ab203d453a87810f060ab412445b78b6e284a330c7090e1e24c22dbc169141a0fee12980770d7905a60b489fd0c6e05a41bd8679132e03f416580498f0601220b4c1690c610a7627686c882d30fec5058a0d142203fc05d80bf142614ac38f89dd032616dc50781b9053a284c0c9825301ea03fc12580bb017e0aac18681b9084a08ec02d816900d20fc425883dd04d61c54166874b0a9a134c42d8559090516de4ee83dc87f7282c1fd8a108a5319842ca86eb0e4d0fee5068a130a5618dc38f89dd06f6265c3428ab914ae133c3cf8a1314ae133c1e7823d13fe00040c98253024204744e8897f080a29e41b58a77113e19b41ee805d07f610a418885b70ab214a23cfc137039100f601e8a0e8f33080403b81e28c1715543058aca8c1322bc55c45558b6215521bdc6830c12265a116c22d06f51e3650787cd061a08ec591854a8f13283c445823d158a259a3bdc3f715f11d663e889628c430aac212893e88eb188423a475390fe1d1e3d0866c80b7284c2128948807b0c3411d803d059a29bc02d84a08aab31d463e8555087500f611d842500791c561a983510e2718b4035ca0f064201ac16246c395161b0a00cc8e5003216fa16fcd2f05bd1bf62dc84068df7093c58e425b94220d2c1dd825b00b906a60d48c74893b16c424e46c78b6224b2081c1030d8d1ba644287d28dcf0eb44b64471888e092216fc47105bd1b9663a8c7d14162b2c21d80190aab31742274101820604042aa46c9806a2ba43c4434986a60d22363c1010aa50b36507823b084a0b321b4c36906750b16507823b084a0b1226fc077193d05fe2d9817e818f02fc06384de82a70fcc0a982488d8b0aac1868a848d87183453f449d98fa16fa149c49d05251ac63eb8484850308ec14046ab94ce0cca2aac71f0aa91a9e212828e826f0d2c09b405d9422283c212830d00b916ee69885ba83af081c39e81d68d3b271406a469593a625644db46918c1a2832340c24707e200c232cc2110d42303a018c315006116a611d825d0b5111f6610847c85bf0b7c69d8d428c5b025c11c44e18c4227dc485429f853e1382312c99104f5187614f823704f5180624c844a8bfb1cfc2f5803e8bcb1cbc38e81d88bc3081c39f81d686b70d2c1d9433f846e1282029c8db067e014a108c35b0c8e084452e87568b8f029410481d68b7f317450488e50846182c63a844e8b73094c50645af86d62842188ca0f0476109418845a7937a10dc471459b91a200fa2c4c431086a2642018c0310f8516165ce89a30b8d141627a86e689e320ec3288a6289d7180447e44df93b61c842d344cb913e2b92252c62d1279128e1f781c0819b0334323821114ba2a0223ec0d3185608443508c0f15010ec65028c0d0c6a1a9a0eac00b07de1d3c0e081d4838f170c47088ef038a071c4b483b08233034c08c42df9abe0b7a23acd5f14c1074650a81d088e328546a4444593c6074221dcc951455108e64a84de85b30b646364091812231aa1f7c09118d9002e048800a87cf0f9c36243e587ce1b1a1e0c3e718d10d6e56a85e485232b5437d40cd85221792064c0bf019a03244ad8544865f19e4252431f87820d6a170c6e30d010b0e35886aa84af1a0c2fe41f18846284a09bc255026d074e14a87e0835b0f04275417f819a1f1a0b0c3531299025e12b809682b30eec23e4155863e074a09ac89f07dd04ce4ea81f0822b1e7c16140ed818e1d1a06fc0c90f95023e08e80de811b0344412408b942627ec211404993fe142a002c0770cb2277400286590e1e1bf438987070e2a01245068a0500a2349c5098947062a28fc12982ff141e0bf415c82b5056e274404b840706ae) (q (ReplayFast.packedGroup 6 0xc140338a77146218b419982310aea25cc142894f04fd03f644f853513ba1c02072c057000a1f5c5068a13126a2774502814d0a6a1ec439980970e3a17e407682010d1204cc1298a11006218441d680e50f4e1ea452b84cf049e111c2d985f3032210142e78a77066625cc4a78945053e155c1238483037a0e12072c057000a1f5c0a689dd0a6a1ec439985f90402284c34481330c221c7449a8a11077203f45218875129e250414f8557045a091c263848304d6039428083330366123457f81bc81db015c0028a0b0e7a03b202bc2f9140a284c3cd80051416283433c8a4105f228145078a11016e277402b81b48693025c50782b10e250cbe0f880a28623283c19082c4823303344c7811885f3001429a8a0f14260aac50889dd0d1201ac50680970da10b861208e3905c2028a176ca0509b616d445b842e85c31b740f842958f0e0a5422f8e1a8503383c14042cb9b560f6208fc11f1c6d0b0e37c8e36855b11e43bc429788f238a214ac9f30ef10a064f98e2884c3366c6d842579b321d9a121cd991b61002e005874e848339bc3c542399cde12ca0f8ce6f05d906d628f875283330f3c11f400d801a20120cbc83709e105fe34281b482e311b4509404f809e282202ac055141d059e15b831082c31cfc12b40f7817602fc07b40fb81160f9a069c11102c1025e0068096812b1b0c506408b84220f02002c005142501ce53c86d2804b19545024005852a00143cd8a04800b284414b80731c3628345858e410116349c018831504a628e45ce80d3012a1f7c1558d77052a1bac60680cd01f639bc6db8d3b000a0344071851d004a0a02002ce071b1a17ec30680050ebe11ec3b287691b1a17ec7038487037e11544f98a4f1b5e366453f8acd02ce31d42518acb138231f20b3c6790e7a13fc4dd82e1055a0cca07dc83d09ea107c452809b05f90256506825302dd022e14a879b0116251c14b8115141a17e438e8295075a03ec15b82b502ce093c2028095008e27443b94167928e045438e83ad14221b9c125849714621e5411c85f701ba04743c940fb82de022e1298a0c80e70a54039879b140901ce14a8a11141a059c375809b14220a545068167056a0adc12983e1068a0c5421b899506160bf40c982f101f60a5c14a8a110116283421b8253062a28e40b38193114a1f7c077878504820a1403989ab080a0804047802f0d0103ee54a8a11072603ea0b3c253062a0d142098229032e2c02045c29501161e6c502408b852e0a545088a0d07c210dc1a2808b14220d140b98171141a2c2c4a3871d075a0454165843702661f7c15a86eb0882136c1638167049614c43d288110f2a0fdc04e83331192233c2f64167875a133c2f986e68117104c147808b032e066445d82c30129022e14b8295142228341f08437068a104c1478743032e066445d816706b20b0c0454167868a2584546817302e2283458583e1128e1c741d68115059604cc22084db02ce0d141478961141a0eb41b7826103e2092c26786e702fd059e4e58785048607c412584cf0dce25cc2d985f3125e12140b385f7118a234c400868d0f6624da163c8d511ae1312161c243111e0dbc54a4171928e1c744e7817081f7064c10089d1115101ce2fc871d0e7a13fc2608a75107620dc4dc86cd01f6100443e85870a1e25044a28859063a01ca14ac2970136282c5068679141626ec52084ff0e7a0c5412982ff130a0bf43ef8783052a1a6214bca0d164e283a140c73f0835046608c864684eb0f2c14041f7806e1d6a0b3c86102ce21b412441f586922842076c3ad13ba0dec1ee40578e3e03b431b8056836b148c40c409f813e284a0d5c87b11bd05ce50982ab0d4d05c64448a36828f06d41f841078a3a039c0b9410186a62c7207ec5f9128a273c499408784b2021a07dc71d01a203cc14b4087806a0f2c1188086811b322c0468c88816f00d4190823b028e29c413a407b820e31f202bc0fd01f61c5a02ac4e50fba2602024c9dd07b9009628e832f00be01240ca86790d061a145058025111625b4080824b00aa2842012ca1100be012433c819507f612e40124055911610dc276834503720dac4fd853b07ee2cbc201404f8de216d429f4025941610dc1a2841708420dac15a82b7141a094c1f080ef00ee080436489d1036206ac017849d02e202dc02a804f008207d419681f700f60092024c63700ae0124197888b020213b402f871f086e064c2b08a11068a0b0a024ca0b0b0626ec40b8a0d065e222c08082490f02017c50883450802282c03b83fb09da012429782c70fbe10b417c88431029015e508805714160cbc224804907f612c2161c53b0ef5015e506819307f62844129805f07c208042b080ef086e01dc19784ed0e3e12e41a2836b05e20fdc20b853b056e0ad40d3869b082210844e880b7058605c424e810306461bdc02b8401132a0c9c4c88a5513c2109a1fdc32f0c6e0dec4ee83fb0d0a0f721fdc637132e18c2197c621141e0126505863707f619e41bd8997065e03f402443fb87f62832310ca0f0ac3017c50881c3868a188202fc51d00bd027e4fd836a80bf283402f809f0ac2282c5098449022a284449a81c28ac328345858a0d14261af43cd871f00be284c0c9809f1116040424986430dce1ef42b08559088e284412484010f0220c453a87df14ed1af602f809f1116) (ReplayFast.packedGroup 6 0x1c7c44584ed0a76140c3b68ab903de2be2083c11509261c7c44584ed03de041c23883ae8533045c1de801d06b50a5e1ea866e814331f4050428d8c9e1d0450e4261937e0982144c9b5143d04a61328128832b0654507407f856a0adc4e885c6800f12fc003807e84a314244778250850b1e5c3ae427f84620d3406a42518dc21422017ca0b01de080421b802e846702a43cb8405045104c61cb8391048d011e0848253008e02a4098422f81e20cca0b5ca77066503360668c67171231f44728423011a05aa106c091001508261068ad1041108b627a846a82570c9c17e4129825204ac334420b935a25b2104c7810416200a0fdc06b0a1107b647c810507ea0cca0ebc0a50d8904e65c48138830f2e245ce8186837b2e242c241bb8972151209ccb9d134604e20d7c4e11b01065620083b6830f268c1be417d9c220a5a0b5c5a107c9052605380a90da1051e1488658824b0b640e040038006284a07ece2f0bbe0d8453740ed86560b4a012ca050e52009206fcda11b460b6c16a8849030e037a072c9790819037e534837e81730864059ce4105c1025e210868a80e72734076406b913e1f5c41a40658e92228434a405781f62392002ce410db9000e00280df032608044fc8109140a03f403580b9045a1f5c44f8a0d012e026c18a8253080a1fb422988dd060a07b4195832700ae060c001800108521d74280806700ca284405987c30b1226441f881bb035d000e0018a0d01720c5412980050136025c06f820101fa101418283270656064c4fc8109140a23743f68125142216d4039806713a205245188231050a04341a74003941a01ac05c80df000a064c116820113f204245028253012e03f4202809b0fda237422981ed062a0c14195832700ae04943eb889f000623ec28084fb02fa02fc4b9894f14220a7c072806700ca1a040598439028e1f0a072c00501be064c10089f91422253c05c8315141a094c04d809701fa101418289d1029208c45864003941a02e418a8253000a026c04b80df040203f42028305064e0cac0c9845303da27e40848a0511ba1fb4092806b045a1f5c44f8a750f0a0524126806701ca16cc03988fb000621844a78a11053e091c1b584310b1205ac50e40e580d6001405c80df045a227c53a87850fae120c50682530136042450281250326221c04b8a57036623ec1358a11006203944a7829f048e019c39a89d0830729dc50841478376051a0beca57036505ae1e9817d073901ce129831504d628441f886810f8601cc14f414993a21cd450840e5940a16d44998619139a274c33180e480af1f5c44f84ff137606d4314850b12ee06544bc8a7b1422015c1b586cf086216242658a1d07a60a6206fc00501be04244ec86be81bf05245028a0b137613fc03580df113e1f5c0da86290306065447d40df829228340358a0b137613fc04b8a3913b2037c04d831504a60aec12781d705fe0bf44c285c5057222943c1854702d506564bb8a57091206ca0c1ca0b0b8a0af40ca82ba8293283404b806b023a037c5028a0b12ee04944dd84ff113e1f5c0da8629105e295c41d8837036629ec2e285b50d2e1cdc3a488590466273407288e90cc6176a06fc09b080a0c5417f40b9800a0524100819313f20424002806b029208040c98125017228144a387a10466274c44f8121023a284404d840508a6237453b827f1492037c3d087d7113e251c08a896d0366125c23388fa81730014090811d0292064c506809b080a0bfc05c8452829300140fd8109141a060c0358115000a07ec0f4810909de282c4dd84ff113e1f5c0de82090291060e0c18359056a16720c1c00503f604240c14209840e225a0fdc06b04122814505897705720ad415b89d1013628444dd84ff03f62814505897705720ad427f819506ae092c232896c83f70aec2f285cf03f628144a3811512da1224125849709ba16fc2024209942228341048123026d08265028a0b12ee251c0358115137613fc1178209113e1f5c31487a1083e1224499809b036627344e98a7b05da094415e420984122832128c1950bc908be5028a0b12ee251c0358115137613fc0028125045e1f5c31487a1090625b426c81b30802026c07a82bd08ce0654229422f941a082604d831505fd01ae035879b114d06f6505853912f229642e5869680d72844002806b037906d63f589f080d7026c0028a0d012e28145058977141e2c9c5088425036a08bc4fc81d704120a343f8806b130508be5078425141a025c08e82b106920d441c541b5941e08ec5058977137613fc5938195033606741ab82bd056210fc000822f036a295a119c123024a24ca117ca0f046610fc1178489036b06d409a828907fa0912117c251141e08bc000832109fe0b341888351059e09140da82f90d3d0a3650584ff113e0a3217cc1b309a50a364f889790293282c4dd81490d2d09fe502894705da2734146422d8402026c2dc84a901fa048420341bd8326080450789f901fa0484158806b00b506d63f784f8836725e457840fd823a066c4fc40ed90f21cac51b40e5940a155c39184330c31015e371842a800b00145858a0c800b0014076879b1425001602b800501ca0eb434189dd07b9039602b8005126a28345088315140a094c4ee853514261a2438e80ed075a1f5c04d8097029a039407e87a70f52295c1278447080a))) (q (ReplayFast.packedGroup 6 0x12f41fa40078046281410d8d8d1b6e303c5c48b9d193e2b5c70d800d1166381c003817d01ce121c7038c0f17120a4410883ef1346022c005867d0756283c2fd8d7700ae074458387690eee090405181f104e2086452788911a760252006ca050046283c10d8db71b1a17ec6bb8c9f001a034407384871c0e303c5c4829104220fbc4d18b9d0116002c33e83ab15ae386c69d87e3160e1da43bb8241014607c41388219149e224402b8094801b28140c98023181e283c10d8db71b1a28441e58b89052208441f789a3173a022c0058c9f0cfa0eac2fd8e1b09da35dc70380070802100c33f842d1342267c11e81f500c603c456e80d9105a121c4da8a7718ea028469382b7056a1eac20281d105be269c3cb8a17050a1cbc0068b07112230842a78c5d003e1da42cb82bb037e1ddc2c58aeb05aa0d1c12b41d9856a0adc50b81930f56077c0d080d282830ad415b8a17079605020beca0f09da1004201867f085a018c46081ee8283153c555872f01ae1eaa088c3cb141e086c0c9895b09da259c3378379106e035c29f872f0e5a1c944cc87ab03fe29dc451874d11b21fcc3c28607002218aa031c4ed0a1209242a786af00f9001e50281930046303c507821b1b6e363450883cb17120a4410883ef13462e74045800b193e19f41d585fb1c3613b46bb859307d2202c3658551040e1d143a6836f1a4e1cbc3968ae903be028405380a9088a044450b82df14622c1c20289a704622244546828f0ed20dac13d8277149e19bc210843500c6086441b8007016504c6507895b09da1424201854f0aa212d41f4872f0916049c103836f1332077c0538607142e18fc00084d681df122c3f340898796064c4cc8109060e050451782290a590186148821107de022c33e8acd14fe121c28687771102090448580a30b1e07c46ca8271048627d2016c1d90c0e00ba011ca0f086e008c3ef877f1421008e50784ed0326008c21b8059005a1ca4030852114221dfc15b82b518ba1d742f787291422117c5c4829107620fbc6068635141e13b464f8c210eae084c33e8a0d0112299c24c82bf0e9a1ce42b9856d044e250451a40618bde147c290851b12b60dbc4098a0d0402094c5338331080203ac1638061089a229404740eb8fbe0fd43a185c908961854320408f8ad6107a016ca0f032610dc02c802d0fbe1dfc508402d8326008c28c851b0a4228145068a0f04a6204c10281f904020dbc21b895b14220d143bf82f1079603ac35a82b7056a10142108a17005a00344c884b90a8a045431287c30646259a02cc48107ed00be1b78813040218f2011ca0f086e064c2768c9f17120a44143872900da152402c8c0d07620fbc50682531422117c1a2877f069e1ad41fb853b056e0ad462e867d011203bc1f08923050a27441718793011e03741bb8375140e008c0178130811335dc6c68a0f0bf615246938c9f17120a441f7800b08ba111458382530c1a17bc31a89a312b613b461087570d8e006416f88911a76242c2c78d9503e60fac0be8839107a0224200417d941e17ec6bb8c9f17120c045328db70a0e28a45ce82ad077e090438580a30db207c41f1817d04e10166507854900da17bc21b819312b613b4506825314220d143bf8059079603ac1fb853b0f5608cc0a0836f031e0cc42004287941e10dc0c9895b09da281410d8a0d04a628441a2877f079603ac1fb853b056e0ad43d5823306c6285c142872f06de00b400683e9031e12e4143840086e31cfc55c87b085c31c3417042579b6e293c6c6825686df081c39f881286c3282c0c98201159d0706148811907de070463a838f052e15542fa8aca80db1ca4036435b9b6e27a43a843598b3226c21a4c5fb081a349c16f8d3b1122242c1ca858f069101ee08c807a84af08646ca82711452095c42a80a31c6a09ba1aac8470492170436f434f98ba0572190c769159a0c8205cc77701710d365668a7f11220e543bb8241014607c41388219149e07cc6db8d9513ba163c64f860e864329fc19043499b2a1ddc0f980b881671e1c05943218eee0c3e4488241149e028c10c82f784e207c216ac1ad077e34c4187406b81c603cc03540118022005439a40ed87be081407642399c7608e2002ce3b000909ce71d85a484e338e4002426f9c820fb2120ce410481095e72082f68397072c12b408b8116178a109c5b10bc507ee2c981fa831f260416a4179948e284a007c9bb04250036007800c8013274c00440eb831e18ba039c94500e500264af8008807728441a280a5141a094c19683e1009605e4221827304de09c45228b1d00760d5c075838706e21ad2188c7d715b10af61aa82bc86132824276888d0dd1015e62e8b89181e08446338a0500ae282217cc23d0d390bb6013840510110b864b88aae827f049c09f42d987ea276c271425d91161d6212ccc35186e29ac28a422984b2097458b412b84a60c2409540598c5e0f2c1298109008e266430f8b17028208a402c8af68027029c00942d591fe19d2169c4910fed051e324864d0949046608c8146857b09544c340538f0a014a15dcb89173a268c1f242b1864e193a14fc4ed0e09015e5c489a300ad028663a8b8904222e7456b808b01410a5e0458c7c842719e437185c507b507fe5078557052d07be10981ff0989015e2db86350bea303c02b4171886e0d140b883f70926) (q (ReplayFast.packedGroup 6 0x14241fa84cf0b92083a02bc0f101b2121c0b4877700670b7c187402d862e0f2c28482490d82098c27a846b114a283412981810c3a042c37b824704621e5c07080d2803f283c03684010e5213b43fb8a250eaa100c33f86150c2e165c2ca8509025a0ccc4d0899f042e1a3c1444007941e17ec0118e1b0326268c4ad8d77193e2e241488a05181e086c1088b9d07de022c005867d0756001c28c851b0a42147c2678a0d06de204c6db8d8d0c1a0804610801f01a2039c07988ad0b8622045598e0703a2071458386410ed217fc69d820b1a4e018200fc023141e281410d8007032614841b785190a36283440982011422094c28f812b099e2a7c4ad801f0fbe1f641fa831106d629dc17f82c10a8a1724452843111c20c4c0828641156215ac107864f00fa145c0e6821d031a0e7c3388677066e23da00fca0f140a001c28f81930a422834095881303f2081464f80231c36303c10d8b9d06de0804508800d1b1a36dc5c4829104220fbc4d1808b001619f41d58ad70bf635dc00f888b1a4e1114583805705be224452783eb0eee381c10c827104820cba00fcc211b1a146428d84cf0a3e2a7c5ce8e1b12b6283c2768e07003e00b420080330cfe05943b588aa8067283c200899f134218346c68db717120a4410883ef13462e74045800b0cfa0eac2fd8d770492176434384f518ea028420f81d11146226c62e8b071a76162c16a8769012a00ca00fcc21141e18346db8b89052208441f789a30116002c33e83ab0bf6386c4ad8d7707e6033c201850d003d00ce2c7877700c500b66108a0f0c1a36dc5c4829104220fbc4d1808b001619f41d585fb1c36256c6bb88c3003f12d4440854503a223b408a8b0718ea077a006c3cb1c5e38c42b284bf07420b82003ca0f140a008c0c9895b09da001c43d889f1422007c459800d01e6170c0168033085a267c54683f711820adc15a82f305de0bd40a081d90bd21d741b7859704a207940f58651141a18ec32f858909720a6a019ca0f000e227c0118a05003e00b43eb8193043621ec508814d1166003406884870b8635dc6c685fb181e2e24148821107de268c5ce808b0016327c33e83ab15ae015c0e88b0718ba03ec7038e1b12b613b43378837107600cc4da8a770ca2283415b82b505ea18343ae836f0692247c32040338bd2283c276887b0fae19bc41d883712ca053406884870b8602340798d8d1c0e17ec70d895b1aee1944019825112d2283469d860d0692240c1a6868f0f82349a019c8af113e256c58d88cd0e5e133c1608999096e18fa016c9cd0e0224143f2400d941e1f5c43d800d01c605f200fca0f0fae064c43d889f142205344ad84ed003e034407982a70b862c0c55988e9036e04444d0802d05ea05041b782a104a100b64d0895b15661f5c0a6889f0436064c53b8a8d0bd223641a8835304a21e0c3cb88cd05820dbc409820108fd007e0c98a0f10f61f5c50883cb09da00340718add141a20e4416817d14ee094c33f835305ca08f4403400d941e1f5c0a6889f10f6086c0c9895b09da14241248b1b0aa2050446684b50e5e049c098802d15da2a32003cc0f17120a4410883ef1346283c502821b173a022c0058c9f0cfa0eac56b85fb0046386c6bb8db71b1a001c4458885111a349c2228b07001a22c4703876900ae0b7c4488a4f04321e1c12080a303e209c47178e310cd623c445e88f3117e23d42f883e90836100425b8828801b35dc0118a0f140a086c6c685fb181e2e24148821107de268c5ce808b0016327c33e83ab000e222c6938445160e22344428db71c36064c01987df003e0b7c4488a4f07d6284453b80111c0e08643c38241014607c41388e2f1c6219ac47882090be2142420d822b096e0032019cd770046283c502821b1b1a17ec6078b89052208441f789a3173a022c0058c9f0cfa0eac003888b1a4e1114583888d062e22146db8e1b09da28440198c0f1712281410d8ad7173a327c02b403385be224452783eb002200cc4cf8e0704321e1c12080a303e209c433585f107d20e8c5068253030100ce1e58a0f1c36381c10c87870482028c0f882711c5e38c433588f10be20fa41d1840100662834129818e803f303c5c48ad7173a327c02b40119c36034407384871c0e02e2003c023141e281410d8d8d1b6e303c5c4829104220fbc4d18b9d0116002c64f867d07562b5c2fd8e1b09da35dc00387df157a1f743ec8011116622c42678a8d141a082c5088e070a86094c69383cb00ae08f422282df094e2c1c4488769149e08643c38241014607c41388e2f1c620e8c47988f501dd004650780070fb21f7416087df0046281410d8d8d1b6e303c5c4829104220fbc4d18b9d0116002c64f867d075617ec70d819312b635dc508836b14ee10d42188011151a381c1a883530f2e0dbc40985d507d208040d288a51842283463a80a10ffe183417f812b03a2121c0f6831304b22c1c4d681de8023064c50780070fbe008c5028abd142229dc1e587d90fba0b044ad84ed0a8608f40f782a70b862c0c1bc88d901ba035c3c2853f00221cbc3cb8999003d07be56887d90fba0b04502821b12b613b4284854f0aa21cb43e4833d0efa16ac25789e503de12d4245858d001907be124833b09ea03e423589311146277a0efc5d10ed2349c2dd877705be163c031c89104ad007e1b788f8801b) (ReplayFast.packedGroup 6 0x284c5088193084a02b44a3879105562932056c0a1015a21c40038a0b142202cc45981728167283400980a1142202b455d895b02b2001c50980b3084a08ec39480cf0e520a7c070c2531475033e42f82ab04a61d2a066c345075102ce1868006815b28445058007015a22cc0b940ad8142147c0038013142208ec50984250e5217bc4ad8931029e09a41868a3b053e09a442e82ab0e950286003830d1416284404a82531419025650981930556052417d40139416284c502821b0026147c44f808f141a001c5028a1302aa282c0c9895b061a0aac129809510d6284411d83cb038610943bf814914ee29341b7881315ba0fa40fc87f30492162430382a704ea076c09d8378812b004c50682531426001c155830d0a3e28140aa8a0b0326256c508823b079610943bf8149149a10c421a881313ae07e44c88771094224c443f85ff0e8d004e5058a11141a284c003830d04a6004c0c982ab084a28f2047c591045901b62dd8346809f227c3eb84ed10f6147c512806d03f6013c047407d9c360d32008c895043200443c3807d0595013e505819304021ca427689bd14ee0ae415a82b712460a14290835301d21cc403683f703621404027806e811f055c419408b942223b43c189bb12b613b40ac891b06ba08f41cd807f121102264bb887b0a4a0b4c519407f885a284402c834507120e0a004c4f70012283c3eb895b0cfe20e441b881f150e18142ff84cf14ae1a4a002c281052a0904002836680fb36846d182db0482215c051892905ed014e5088e07002100e643d83171229001e0038a12804706043b1833f0da9007e0bd8638800f001c453401185020a5412080a3000b07c4138800508be386c42a40078326256c50784ed1aee327c5c48291004617ec00385ef0e521524693801f0a32146c290851f099e36dc0178c0d07620fbc005845d0072170c0318e070c3e363408e8121080a17540c188d9141a34ec3c1860d065a1d7c51982af160e1da40084039941e001c2a48d27193e2e2414884ed0e52007c01783b107de002c22e8c0d0a3e36dc28d8519099e14842f785fb0046386c0c989a312b635dc01c87df0fb20fd42ea8a330b9216cc63a84a30abe19f42228a1114ee36341078b070bb2283469d860d065a2b345ce8a7f18ba0f94066889115d6242c5278e070e160d1c1f582190db61b643c38a2907c6090442a82c3014600141374039941e13b40038729003e284402b844b007212642b7857700dd00e60038a0f09da1ca400f802f142236347038b890762303428f8db70a36146426785491a4e18d42fd80231c36268c6bb844b09321004201842d0072327c5c4829107de002c22e8b9d011619f42228b070ed22b5c0c989bb14ee230463a8169056e0ad41a982df050a22446108a4f0ba208642dd8787068e09046ca805280730ccc263807d0a8e1a9401c405789da1ca40178521110a14f444680570bde064c4ad89b514ee26a405682b7056a1ce44918a67074e0ed202bc057111a22142768729005e147c29085ef057e157c4a085b30a8e283400084c70e8620ec15b85f11246299a02bc8fb114a283412986f680a7028c51481f110aa0012017c51f0a42146c28c85ef0326256c1b78813141a08041988a67080200bc0758052805f0dbc2f788130402299c4ad8331080200bc2a28615098e112c4da89a9110a223423040538ae2023a00fc0070e5217bc5078023032613b403f8a0f000e15242f7819312b62844029887b0fae007c03182010141014e507800714220f2c03685490bde008c0c9895b00ae039c2e18063040226640848307011208a4409813d145e0b8c11883510ce629dc029837880af008c0038a0f043628447038d8d1b6e15246938c9f17120a444d18b9d02320fbc005845d00da1ca42f786350bf6386c0c9895b09da35dc02b87df0fba1f6453b8061062e00b404480f10d221e046108487097a06f411f821305ba19f469d87e302d202544858b071122163c3b48a4f06b602ca02bc023000e283c10d8a111c0e36346db85491a4e327c5c4829113462e7408c83ef0016117403687290c6a17ec70d895b09da35dc00f8317011230840de82130cfa1114583876900ae00b203fca1100fe21ec3eb8073163602e42cb8595065203844a085e903fd01fe50885ef12b6327c6db80cf014a03bc031807f0baa0cb450640ef81720c5c48a8a0c819f283c2a48d2717120a441d883ef001611746c68c0d0bf6268c6bb8b9d011619f42228b07019e381c3b48010819f35dc6c68a0f0bf615246938b8905220ec41f7800b08ba30344d18b9d011619f42228b0700da1ca470d80b9110a223406787df14ee03440788691090e381c69d8320819f35dc6c68a0f0bf615246938b8905220ec41f7800b08ba30344d18b9d011619f42228b0715ae01b431a8e070ed2015c0674011941a34ec008860d112503864a08945136a26a42f8852910b1034628482490d6e13d4248846b07ea208c25e40cf941e01b420087290bde256c276850904921adc27a807d0a2e124423586ed1146216423082e70d6616cc35184270ffa133c11f81e1126d02e6507806d09da28943aa80b90fbe29dc03040b98a1216542cb8a0f08021ca44ad84ed0666100c096867f136a26a44d0821712d221641e440a181120bac40940638afe2a4419840618fba256c2768a2505a6)))) (q (q (ReplayFast.packedGroup 6 0x1c7c1288af30b861354559807f033d011e69d8a0d04a61834003895b000a004c505819318ea283c2fd8d771b1a180c03b871f17120a4455c8047000e28344ad80050026283c01c804f0aba190a023cb9d00be268c39f83ad0dfe020c1d7811907d2133c69385c90b5a0fbc25185ed083a284470380dd001629e45028c0f0d5a011c084809f055e0a5c3af8177086e2c1c0df83a300f9017e0038ab9141e13b4301895b0e3e1cfc1d686ff01060ebc2a283e9099e273c22385c90bda107420084d504420f344a884ad0676154c25d8338809f2ae4129817f05b2133c02040138a4e148c2678710800b282c0038a0f00260012025c013141d010e0c9877f082e0adc15a8a3113a2010a020c24f083a0bb45024013840609a4276860312b601dc38f851d0e7e0eb40098a0d065a00e40258ad90c86258c36585990ad215742b180f90182107c2678075080209ac2e180410c8a071455940138e7e147413484ed0c0601dc38f8a0d065a00e456c86430d9615a42ae8563083e292c200400584d2282c003895b00ee04cc28e873f009e0ae400289cf123a020c6938069137a10dc56e801300be106c40685c300f501a6002891d000e273c38780771416064c506804f0572284415a82b70256147439f83e9026609a4507895b0e3e023410089d10f32019402f880d0b2e165404486f7114a01a422c408d800e01dc134804f0572020c6938005123a1c3c5058a110a3a1cfc1f4860312b6004c50783ad0e7e09a40c984ed00ee1c7c02c8171034e2be420086f7084e0b1c45281e10c7213ac20f87ad047e12ec3d7841d06d10226276871f12c610545748101082d01965058193141e13b4076805900ca2be445286f68107283c276812f020d004e0038a0f1a76386c61081bd00ee09a428e873f141a013c15c8e07000a24744e7860d07d22e245ce89a3023204cc2768d771b1a180c4ad80131b6e36342fd860d17120a4425183ef00161ab43af8b070ed2221437b8b13090e1ddc12080a303e209c410c8a4f112229fc5668555115a162c4d483328027190c20580130b2e17240ff8ab304461902009ca0f0bf635dc5c4829109460fbc00586ad0ebe2c1c00389cf075a14740998c7509da190c4b1840b0b2e167c07c81ff047e08d40f0858b0cfe15542648401011a0d32002c00700ee282c0c98a0d009e0ae4508851d0e7e0fa450783ad04d236343018db702c2004c56083170dee34ec4528e0701062414267824b01fe03e428984050a0200144de88fb011227ec234408991a20fa45258832800b1cc4002408384d2283c003807700261bdc452888d110a013c15c851d0e7e0fa40998a0b0c06256c38f8939010626f421b88fb038e170c10f8ab28107001c03b8a0b0326283402782b91422256c1348a0f00261bdc4528317132a223444282b5056e04ac39f851d0266020c10089d10f32019402f880d08b2271c0344083800e283c28e873f07d2283450883ad02c22b0413480131c0e34ec18b8d8d1b6e0012034c55b156613441284065941608040c9834506c2270c35a8501010611ac20f8283107625a2002cc21141e17ec6bb860d17120a445ce89a30232128c1f7800b1a4e1ab43af8b070ed231d45058c5d103604e421d8acd14fe22445278005145236542c7890b13ee0d0c0118c0c809f001c5058193141a18345c48291173a268c08c83ef0016128c28e873f07d2283c1d685fb1aee3634301895b00ee36dc38f874312c613cc51180f9090e1ab42678a110efe29dc21b8e1b03da017c7038d3b0ebe2c1c3b487770482028c0f882710432293c4488a7f159a0abc6068c0f0c2a1bbc05c4013800e283c1d6851d12c603e426786430b2e13b4205873f07d204cc301895b0e3e05844d78939047e0fd40f085030cfe089435486a507aa065c200821f0b86179a003ca13000e004c0eb8a0c8027001c50982ab009e0254009806913fa06d45198a0d0496122450980071422109411d897714ae26ec03286b9116629340cd819d06ae10fc122886b06690196034804f002627f40da80891466001c5098a11012a2734248872900ca109411d89bb0a3e0c34435854d059a20bc2ca8844812b004c027806913fa06d45198491091202240038a1112ee295c3948a131376019428f830d055624cc16682c5128a2504167854b1296211442d882e80d3001c009804f14262814508823b07960aac0348425068a2a941c4841880d313fc44f89fd1376147c4ad80f70e8a023c4ba88ed099e058c1c68354809f001c1868a11141a094c04a88a68027013c034887f000e004c2a48953059e284c18682ab058a2842009ca0b1426004c0038a050212064c2548149142101ee1288ab280d3001c5058a11061a28341298094809f34ec5098007141a075c7038a0b000e0284509819314223634506860d193e2e2414880130402033c4098c0d0422128c33e8d27159a07542228b9d18ea268c56b807b0166006448584750396147c254811d024205e44c980cd1c3608ec394830d04a601a407e80df1af20a7c0278ae904f9037e2c782611b2a0e543bb8241014607c4138821903e6225436c82d718ba037a070c30d01c1033e50580071426064c0a48a108167282c5098193002608040038a05102628440a440ad8a42106a050c007061a282c506825314220252009ca0b000e256c00985ef0142) (q (ReplayFast.packedGroup 6 0x344538a11000228146c68d770a92349c5c489a3173a046462e8c0d01f60a44048815d184206f431a860b035a0b7c4488a4f1c0e08343568445160e1da4506825512b60d2c2f78063032618342848023151a26844cf83f7056e0ad421b89c51c36035410c823d046e1e1c53480431b2a28a442a8239014607c41398e351c5e38c433583a5005a22142f8803f0ba6004c69d8c75193e047a00dc51f141e1f5c43d80010696256c45384ed00361ca42f7801f00c605f200dc19300020d2c50782f10c66147c3eb887b077609542768a05022e0a640c58033047a006c2168a8d0cfe25c417782f5107e199c58d8599136207ac03c402d8e52283c27686010fd1008e39480010776229c50784ed004600b428e8056805b283c00f86c10081008e3008402801b28244538a0d000218cc508834b04aa256c0c98a0f09da045c14c82bd031608f400d82f112e200343ef881506060c9c386400d801a303c39485490bde018c011851d005d008e05c801f0046100407880470ce9008e00f802c801b00046c68a110696283c011842d1182003407980e3045d00360008a09141e28441a588a7032628346c6802307ee2a34319811704aa062c00d82f112e20a6411b823d1c0e30842768c5d14d214440068d27020e222c0ec867f0e5e07ac41f8a1d02560c9c1ac884e801b36dc50785fb1aee2e24148809113462e7408c815d041a03ec56583ab035a07445838769000218cc0c98117069609540c5801b057a386c01e860d00860b7c5368d95149e28a410c88550f0e08e405181f104e638d4161800d07c604ac36c84df007606a40c340478c460cca011cb89173a268c62e80fb000228244538a0d0c66064c08b8a11069609540c5801b05e225c415e8e1b141e0a6411b823d1b6e381c3068c210522024408c815d0bf635dc106878912ce109c6938023111a221441d8839107a1ab45658511088a06b458382df0ed2224452782190f0e010c6ca8a2910aa08e405181f104e638d47178e31090e23d425a866b001a17c4056812a8087268c5c48b9d035a163c69d890a808310040c7403d84fe000201dc0a9014e22e4089401b815e02d4058801b00ee0a32019ca0f07661f5c3da401f8932164c2a940138a3a1c84131849f0b2213a404c83f10de9003e0d78d94800300045044007913a057a000c0011426001c4ee800f140a17e40b68a11141a094c00f86830d0a295c4998a79002608ec07081ab00ba29ca00fc001000e1c7c4ee852b135d004e00380010092283a007c0070c060004509800713ba14ac508801f0d061a1452b8933141a094c019823b084a0aac186800f0026036c2d1895a8067007c00380010d061a140248a0e803f000400389dd0a561c7c4d7401387961c7c009829d04ed004e493803c80030004509400f8e3e0974266400b810204fc31f4001800e01dc000830d05560bfc50640058c121982000c0070002001428e8077141e1f7c2ea88a50cf21cec0058aad1419002e4dd83e9011e13fc038878106a90016003851d000e283c00084490b9a1cec276860312b601dc38f80050016283412980391012190c4b182b7056a2844574801313a22c74127819b001e031c07a8a051592007c4284013800e0014301873b0ac6214a007c4cf011608fa005ca0f000a180c38f8a1913aa26ec2e686790e7613b44ad8269123a002c0078a0d122a202402582b7056a00ec0ad400f8e3e256c3018a0f09da1cec50c89d5000a247413489cf08921734429864101fe283401c80410c8608fc0e781e1032e19fa005c5cd02061b2c322865b0cae0c22002c9bb0b9a19e439d83e9001e03642734001800e283c276895b00ee1c7c5058193000a004c5068253025600043ef831110121d0c17f88a50656190c4b186cb0626023c09985970b2a2ba400582010066124c0638a05159204240f181e514221dfc218858902ea0a34312814b07a6011a019c7dd0fbe256c1fa84cf088e288412489cf14221e04268804280172e241488a0d04a6283c00087df10122e744d1811907de002c251800712b6001400984ed0e3e01dc3a186cb06222294047848705fe0c4c321832b0256282c0c985fb1aee36346db8c21009e124c0638d27140a303c35681c1088a2c1c5088e070efe1da421b84311c3609643bb831f0065013e39f87dd0fb22af43ef895b07ea15142238559049228443c0866c808f0dcc1fc40438b4e1dfa000ca0d04a6001c0028a0b141e13b400080470496010c02780391012031c2028a05060e2842027c201000e283c249824b017602fc129895b0026064c3018077055204cc39f81d30b2616442cb85950e0612dc5748541140a2b2408481e303d60794027896700be09ea021c001008e2834003895b000a004c50784ed0c061c7c03280390c861b2c0214065817602fc003895b0026283c2768603055204cc39f81d30b26165c2ca84b7081e1504551815302fa0f5445982210bd9017e2c4809f1421013e1ea8a110ace27ec0b540438aba15a4207806e8003001c03b8a0d0256094c4ad80050026282c50784ed0c061c7c00088af0f06246c3b5876d039217b43308a11047a27544e7870714f2032c027805f0072258c365841515d2010c12885a680bf094c50780cb1416064c03b871f07d2094457985a70b861dfc55982b700ca27443cc404f84a6032c505819309da) (ReplayFast.packedGroup 6 0x281460682d10d423084092867d14162e7400c8d77141e381c5088a131b1a00dc20083a3069213b418080591c35005e00b80731576256c2f785e911f6299c325873909aa172452b81351492232c0c88556802f284c5078167055610943688a4d029e16a2008c00710c621bc3d387a910ce2aec4878011002e282c5098193141a000c50285ef013605341b888fb007a038c5338085040e043c46e88cd12e5005e12d8a12802328145068a0b0022283c0398a130c66001c43787a70f522aec12983150326000c4ad85ef01360dc43f68a11005e0eec1a582f113221dc44d580168023284c0c981431421001e5068253062a282c5098003140a363404d802b000628140038005002100ae6db8a3f02de1e8c4ca812b05fa283c6bb82b9056e0ad45ce88a50bf6008c0208003140a256c2fd88a51b1a2adc282802b075a17f401c88c709d6133a01cc3ad0b02256c2f6804d075e00e40e9404191a20104015cd2700a2000c5028c0d05a21a8461081250c6a2a042aa8445160e381c3b4860d193e006416f8891149e014c5148d950b1e34ec48540238326000c2f7809b138a11bc0228a6711f628441a5818b00450046505809b1426064c3f68003140a17bc4ad8007142200bc506804f141e01cc3eb8253062a227c02489bd135226d400882030076107c2008839106e299c2f88147007e1ae2008c003140a17bc4ad80071c0e2834505804f141e17ec6c68d771a4e014460682d10d4230840928c9f0cfa11145838b9d00320b7c44883950136284c0c987ed142200bc01880730fae094c63a8635137a26a44da802b1166231c17883f709aa118c325864d08c210240df826d047a011c5408c9f1a4e03b470d8c5d089e2bac0368d9500221c2c36c402b800617bc4ad8a11032629dc15b89b5135226f450787d7029a227c039831512621ae44f6885f10e200dc200804b07ee2a5c518867f0056209a025ca0f0802012c261824f047a02f4202404b941e1f5c0a6889f049210040268a49098607dc4be4049913e1f5c4ad85ef0bd223ec32584d50b92012445788cb026a06ca024c89f0fae23ec32584d50b92299c39c8a110d7227b42ab8a49009500fe46384d4807715f42bd855b089900de071831d006611aa003ca05141a282c0278a0f1426064c31980370076284401782f10006277400385ef12b624642c080730fae094c18a889f029a0eb429a85fd008221cc41c89bd135221d424181890ab6231c0fc8991007d00de5058a0d142618cc502804f141e01cc3eb8253062a064c001895b0bde026c3f6889f029a284401783bb06960bc44c889ab0f86177401b8231002e23ec0718a670c9602142f084d5120e27142e4824d007d005e118834b04a626a44da8a7711820adc20283770092271400b83d10b9e1c3426a826d08c1013e0278a1305561e74508404f81360c541298a1305560c1419583270326000c2d78005142210c43f6823b005e011e0238a1c807b026c01e839911d5012e44f814d007e23ec2c480e3036600cc2144049938a2a62023c3c5160901160f386d680872a3424d8484808317ac39f86aa801f28a4227800e807f177413c823d006e14cc0cc4033927a00fc26a82070ab500164ad89dd0a6a1f5400286850f1e12dc019893a807b011412f40058a6a256c4ee87d506e21e9c002403b8696284201cc4b70067184c551402f864a0f1c04b402d8bde1d144ad85cd137625dc0da801b14ce0b740b189ff087a139a013c7a1108100764a3800d0039006663a8a0b1842281460680091502006200ec01d141d008e38688c0803f26ec3eb8745113e01ac2cd401380c6004a00ec8770d61006e2f7895b00c5004e47d89bd08ee175a006c2931409002e509881306ca0ba415981a306d5002623e8c21140a303431a8a81099100065098a09114e064c50880090002050a004ca13000200240918a0d026e2842004ca09141a00240068a110036000450287290bde283c01c80a504aa0cb41888a110696256c276812901aa08f44b3867f0d76267c41b8839127a002c41c895b0bfa0b22005ca0b0b9a002c320840108ae0ca2004ca0d00020034507803904aa2824276832d014a0c440048a0f014a000412a832d0622045c01c84ed032618cc488866503fa07ac009852b0c8628441a5829905e2062c11e899112e20a3406183410cfd004e00080a5022e064c0fe863304aa009c1e18aa70a0e0d7c3fd828b12e1002650589bb0b9a004c4fe8a11053208f44b389a1133e1d1400486968027283c052800104aa0cb41888027022e0f0c01c8aa70a0e0bb415b82b506be066c58887fb03fa0f5c00e897112ce28441fb80d7070100365098001001a048c5068137142100365098a11141a282400d800114220d2c506895b1412229c0c98a0f001a28142f7806300261f643ef853b151a29dc00f8781097a0fd42a38703096e02e44958925076a2234442895d1319007e50787df00c62824394800104aa13b401187610a42007c0684023941e1f743ec8abd00c628242a48729000228441dd825509da150c030844b047a0cf428d854715d212642398775099e172413d8249042a238426a82a504c61bcc3268450802700345028a110002283412a895b069617bc0318a09114e064c50784ed0026038c0788839066626f453b83f7056e0ad417c8674802736dc50785fb1412))) (q (q (ReplayFast.packedGroup 5 0xba402d400f801a1bf408a895b137a1f5c44f85e9029a003c44f8ab1091e14da007c8330b86292c47c899b09aa12dc45984cf14a6194c546805501ca27342ab400d818a0c5401a82530b121f0a005c0071426229c50782ab0136064c2558a1100b600540054009862a00d41298718800f001c001801b1409001e00389bb141a000c50285ef01360c541298009141e284c0068a05141a001c0048a0f000617bc4ad801e801b0bfc17e82b9114a1d1403888d10b790026001809b005a28fc5094007800e026c5068a130006282c004800f147e283c00687dd002100360018a05000e251c006809b141a284c5058009001e28fc50784011422064c4ad85ef002e09a4313871b0026228c44d8019141e26f44d488c707ee135423184850c9a15e200cc333098a0274465899f1342116a009ca0f002623ea00bc09b140a28340038003128e00345058009001e284c51f8a0f0bde005c0038a05013628345098003141600240078a3f141e28444a3800d032617bc4de89a9136a004c452889b0636121424a89a107ee118438d87b70c35005e47d83331146226c04e899f134211840124013936a2adc4d489bd141e10044a3895b0bde107c524850500661dbc24a88891106118426a85c9118e2b6a007ca05128e0034509819312b617bc01387911422217c432886b116606e40098a0e8013026c5028a0d000e251c0068009142628fc5058a0f1422064c1a582f1001e1f74008400f813628fc5078a110696099418586330326003c5078a11069618cc1328193013626f453b83f7056e0ad424280ab0045003e47d88a500860bf415b82b50632003a008ca05128e17bc594820a801f2714022818b143900265028007128e00340048a0b1426064c0a18a108013283c00e87d710ee2a5c0a6852e800f026c5068a13000e28fc50785fb1b1a35dc69380510006281460682d10d42308409286350f462e745408555088a2c1c505825302de0ad415b82b9062a265409582fd114a008c63a80091b6e18342f78a111c0e00c43b480110e7e299c69d81bf159a29fc4488a4f00a6317400740119b6e026c5098a3f1aee349c0288003140a303416886a11842049431a87a3173a2a042aa8445160e381c3b4860d193e006416f8891149e014c5148d950b1e34ec4854007800e282c50981930006256c50285ef1576219c43180111422005c5068003002228440188d2700a218340038d3b0ebe218c43787a70f52219c55d8a0b1426064c6c68a770556283c6bb85fb160e28145078073136a26a44de8a0b1426064c4ad85ef029a0dc464f802b0322193401f402b8056080c01d8483080220dc2f88a668057) (ReplayFast.packedGroup 3 0x19ec178835314620db404984fd02a212e44f74005941a026c002831505fd002608a8603075a12d41ff80c9024e2b040e940058022283c0028935001500160038a13142203140058a0d03d2026c0018087062a00d412983cb060a1f0c193832b0546229c010877f086200341468117142e0014033800901b606140a240118022002c04d8a0d142628fc32e8a0a8023284c0c9800b0136283451f800703d2004450880c5084a293408d8265022e0d2c0c5897b03c604341584011941a001c05b8a10801f1cfc005c8a7000e284c508800b141a07a404d80030326244425587f5134a07743d587ed06d6081c21b81a3001e)) (q (ReplayFast.packedGroup 2 0x3408a8a110022101400481930556283c15b84051462034c0d083f68013093c004840f12d90026001800b001e284c00282ab141e003400482b903290046133895b049606ec014400d94260014005800703d20ad415b8a170136064c0f18205008a003c0018603141a0c5401a8253142203143e183cb1322) (ReplayFast.packedGroup 1 0xa090002229c0038a13000a0ad415b8a170556283c00780030016180c50681e90136064c0f183ad12b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x408900080400000008000a000000004000000084020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x408900080400000008000a000000004000000084020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x408900080400000008000a000000004000000084020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 86, 91, 122, 157, 159, 175, 206, 215, 228, 231, 235, 242] 0x408900080400000008000a000000004000000084020000810000000000000 hsat ?_ (by rfl)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j14.mp hpred)
