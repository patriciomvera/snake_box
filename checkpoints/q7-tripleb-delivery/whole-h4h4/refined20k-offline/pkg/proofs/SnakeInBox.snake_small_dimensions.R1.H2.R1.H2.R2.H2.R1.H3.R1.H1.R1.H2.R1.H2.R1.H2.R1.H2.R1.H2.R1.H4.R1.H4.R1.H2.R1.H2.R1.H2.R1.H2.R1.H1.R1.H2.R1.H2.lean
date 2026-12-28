import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de37c6788f)) (.fork (leaf 0xe61ac33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1be36c678cb)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xea1541a815)) (.fork (leaf 0x15629c51883) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcbd9031e)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635469893)) (.fork (leaf 0xea19422825) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x85)) (.fork (leaf 0x14227c4b88f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbcd722e2)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xda1942682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda1742684b) (leaf 0xd219c32863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13e23c4580f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdbdb024a)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c64851)) (.fork (leaf 0xda19431845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1422744a88d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0x11a804)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15623c45883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x123896)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ce1bc33863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4e899) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021e434859) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc4581300)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023846e8a1)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13583a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2644a893) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x114197) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da39452865)) (.fork (leaf 0x1e61cc31833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1de3ac738e3)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21e434865) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13224444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122814)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x6704e)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e23a4728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x11318f) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12689c)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e234466851)) (.fork (leaf 0xda1a432845) (leaf 0xf15db256))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x17a2744681d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xea1cc32835) (leaf 0x13a844))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x124898)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x19222424809)) (.fork (leaf 0x1822844f891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d638c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc7d8830e)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ba354668c5)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe35bf37c)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619c31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61ec39863) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1be36c6b8d3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a432829) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x18622c41803) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcdd94242)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b635c698c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x4f01e)) (.fork (leaf 0x1be2844f88f) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba15422815) (leaf 0x11d88a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023c440871)) (.fork (leaf 0x1762d4598a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e638c69873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdcdb224a)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a233464851)) (.fork (leaf 0xca18c22825) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744681d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb5d64234)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1d61ec35863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1942a845)) (.fork (leaf 0x1762b45588b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c4778ed)) (.fork (leaf 0x15a2744688b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd5da4246)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc658523e)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c437831) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2e45a895) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe25bd24e)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c2344678cd)) (.fork (leaf 0xd219431845) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422644a889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb1d5c2b6)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23746d89d)) (.fork (leaf 0x104169) (leaf 0x106605262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19226444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd1d9c244)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea35469855)) (.fork (leaf 0xde1a433847) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xca12422843) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d239464869)) (.fork (leaf 0xee19c2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc2d7e23c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde19c2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224446889) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdfdb824c)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 13 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1a432845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc778df)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb9d6c236)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x10f18d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd95ab248)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b235464859)) (.fork (leaf 0xf21a433865) (leaf 0x130830))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x1422744c821) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x102a03) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc9d8c240)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61dc39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x14585a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1288a0)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be33c4784f)) (.fork (leaf 0xd619c31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61cc31853) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x12622c41803) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121892)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e6354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x87)) (.fork (leaf 0x1be2844f897) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbdd742e6)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xda14426845) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d459893) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdc5b124a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c2344668c9)) (.fork (leaf 0xea19431845) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2844e895) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21d439855) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb4d62234)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf61bc3582b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xd4da2246)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f89d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1021e42c839) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x11f80e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021c43786d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762cc49833) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2644a893) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12781e)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x107163) (leaf 0xeadce252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb0d5a2b2)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d21a432829) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x620bc1682b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da394668ad)) (.fork (leaf 0x19224444809) (leaf 0x140850))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e636c69893)) (.fork (leaf 0x1ce1a433863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x79072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e80c)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xea1a432825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb8d6a236)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba3344e85d)) (.fork (leaf 0xda1ac3282d) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xd85a9248)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646b859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x120810)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1be35c678c7)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe45c124e)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239462865)) (.fork (leaf 0x1e61ec39833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3ac728e3)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a432849) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x18624c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xced96242)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x5b036)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f44087d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x11018f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdd5b324a)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1c234466851)) (.fork (leaf 0x1ca19431825) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10ea1b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1d439835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb6d66234)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23746689d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xde19c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2b44688b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd65a5348)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f899) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d638c658ab)) (.fork (leaf 0xfa1ec3585b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758723e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c428831) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x17e2ec5b8b3)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a25449815) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe2dbe37a)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1ca1a432863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722844c889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c71867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb2d5e2ba)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61b435863) (leaf 0x107607262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x11e23445883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd2d9e33a)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ce1a433827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xca13422843) (leaf 0x640a813024043084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc357f2fc)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023846e8d9)) (.fork (leaf 0x1de1bc3382f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1a625c49883) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbbd702de)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xda13425845) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45282d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19e27c4888f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12589a)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646a859)) (.fork (leaf 0xd219c32829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xba1540e815)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10817b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xcad8e240)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba36c668cb)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe65c5250)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619c31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de3ac678cb)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x121812)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635469853)) (.fork (leaf 0x1ca19422825) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7)) (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbd5732e4)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b42682d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xea1cc32863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4780f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb035e)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1b432863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2844e895) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf21d439865) (leaf 0x139842))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb4561234)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d61b43582b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd613425843) (leaf 0x20230440841)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1962ac45883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd45a1246)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ce19c31827) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e891) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021e434839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc4d82302)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x202384688a1)) (.fork (leaf 0x108a0f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2644a893) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba372)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x103163) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13225c4a889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61cc29833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a432849) (leaf 0x105603262))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15224444809) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x122894)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1a433863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x73066)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e23a472869)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x110619430))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62d459893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12223c46889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdedb624c)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1b434865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb8569236)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746689d)) (.fork (leaf 0xda1ac3284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2744680d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd7da8248)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23646b899)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d632c5586b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc8589310)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1da394668c5)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe3dc037e)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1c61cc33863) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec39853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21c434865) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa212422809) (leaf 0xda19416825)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xce595242)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x5702e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc39857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbf57723a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be36c6785f)) (.fork (leaf 0xe21bc2782f) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023e440879)) (.fork (leaf 0x1762d459893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e638c59873)) (.fork (leaf 0x10d18f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdcdb2362)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1c234466891)) (.fork (leaf 0x1ca19431845) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6565234)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2744688b) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd5da4346)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12222408809)) (.fork (leaf 0x1822844f899) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c436851) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689510))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe24e)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e2344678cd)) (.fork (leaf 0xd219431825) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb255d2b8)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1d61bc3686b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x720dc1a833)) (.fork (leaf 0x1622a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1922a444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd259d338)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ce1dc34867) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2402803004003004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f23c)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023846f8d1)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc59833) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdfdb836e)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfa1d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xba56d236)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21b43282d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10714b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1da2b45582d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd9dac248)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646a899)) (.fork (leaf 0xd219c32849) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227448821) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x104a07) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xca58d240)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d639c718c3)) (.fork (leaf 0xf61dc39833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe5dc4250)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de33c4784f)) (.fork (leaf 0xe619c31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf61cc31833) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b634c6585b)) (.fork (leaf 0xe21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14622c41803) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcd593242)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1e635469893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa611421803) (leaf 0x4e01c)) (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11d80a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdc5b1360)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e2344668c9)) (.fork (leaf 0xea19431825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17a2844e88d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5563234)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda19426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x114a27)) (.fork (leaf 0x19a2444688b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd55a3246)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be35c63897)) (.fork (leaf 0x1ce19c23827) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xca15426845) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3ac658ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f88e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021c437869) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2744a893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12789e)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c668c9)) (.fork (leaf 0xda1a432863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb155b2b4)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x105e04406))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15226444809) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd159b244)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235469855)) (.fork (leaf 0xee1bc34867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e88c)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762dc59893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224447889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae354698c3)) (.fork (leaf 0xd219422825) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21d432835) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb956b236)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b45582d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ee3d479873)) (.fork (leaf 0x10e18d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd8daa248)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a859)) (.fork (leaf 0xe21a433865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xda1341680d)) (.fork (leaf 0x1c22844f821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x120890)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x13683c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1de39c678c7)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2644b893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x128820)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x111197) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61cc31853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21a432829) (leaf 0x131832))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1941a825)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x18628c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xcf597242)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x5d03a)) (.fork (leaf 0x1be27c4b88f) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1d239c54869)) (.fork (leaf 0xee1cc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc05792f0)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1be36c4f85f)) (.fork (leaf 0xde1ac3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459833) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11218f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12681c)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e234466891)) (.fork (leaf 0xea1b434865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xea1cc32855) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11b806)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4748d1)) (.fork (leaf 0x19a2744888d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x124818)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c23646b859)) (.fork (leaf 0x398370680ce18823026) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x15222414809)) (.fork (leaf 0x14227c4c821) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d638c6586b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758730c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe35bf24e)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c66851)) (.fork (leaf 0xea1b432863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x112a23)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb355f2bc)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61b43584b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15623445883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x123816)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea35462855)) (.fork (leaf 0xde19c31847) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021e43a859) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc3d802fe)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1bc2782f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62dc59893) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe05b9370)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ca1b432845) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728a9)) (.fork (leaf 0xea1942a835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbc5712e0)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1b43282d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x20238440861)) (.fork (leaf 0x1da2b44682d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e27c4788b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdb5af24a)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21a433865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13a2540e815)) (.fork (leaf 0x10e1a1) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcb58f240)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc31833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1da3ac668cb)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe65c5388)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14bc28f455b8a3e2a7428a45539262294a231ca470e8218da230ca4b08c611840c245498fee1fbc3ed45438c4619622a0ca070ea628f229dca53125a2c4c49845398a5e1462293c5330a2706a428d45078a66146a281c35515520d5a27fca4b09aa10d227dce5d08fe397a27bcea70a823aa227ac1a90a4113ce75b82431d7113b632a8a4889d7228c46784d089d3228c24f44e7931a1e74355897889cb1eec3e2880c89a71b8c370821889a31e9444644a190a21282263ca0b14c1131631a8a46897b291c3a08634894b23e44be44a1909e08620c4c1891495127e464888c8937206440d8a60893309f4529449793fa2824530444b88962aa4226448794a2202c57d880888df11bc55784708903214c10c44678f3a25e2232c7a512f10be617c8a5088bf090c2b3445b948e228c31a4455853e0a6410b4453888e113c051847b0439110e5258123099e0a3a220c12308d110e61bd8377043910d60c18a4a885f1c6c212442b901a2bdc4084425903a205c110441b87de148220ac639148d104e2a88514880b21ac202441186760cf410b440590da0882201c63d148d0fa62aa809b03ed0f8e41b883b04310cde19c8337042d0f6e4078a5087ab020c06b43cf865a0cac10b43bd85fe0c1410e43af9db23ba2148c2911a5d0ea61488d2c874b0a4469543a3852234a21d0c2911a4d09261248c42873309246204395849230fa1c4c24918790e161248c3a84a3094461a436584a230ca1b1c25118610d861288c2e86bb0944616426384c6305a19ac26318290b8e1318c1285c3098c60842df84c6303a16dc00b180d0a2e1458bb885ab0a2c5db42d185162ed2166c28b1765094e1298b9885070a0c5c442c985062e1a142c28516f5093e1428b7884972dac125824f16b90b161258b58857f29142e442a991162c0444742a38666085a14ec27b05e10a5611485eb1082177a149cd411a8609f63c5827d14a10a4669180011a490a3e0bf8a4a851b020c03d4287920a241c10c427f9722024c5c94263981608c46064251985230ac092ca4b0249093660c8a8d1835092661b823d1871091e5fc8bf7179e2a1c5e8400b80162f945fa400b851a0a3c1458bbb05122eb41438b9d05062e3c13f8249049a0944131824700163b9c7728b1e8017002c5964247848e2cea131c263168909461288b52849b09345b1424984922dca13fc27f17010a3e5de8bcc851b0a2c144825317c22f8c5e78bd1177a2f245dc8bab17322e4453f8b928497092c5a382251691092e1258b4a85172ebc1198bb08513094c1438b9a84a70a241458253049e092c5b68b6f16ce2d6c5ae8b57169605545a4428b850a2df2144c28317150a1e143828504fe2dfa143c28317190a165ba800316ed0a0e5c18229170909fe124825316e10926126824916c10936128824d16a1094613182511685098e131827f1dca3b8c58e427f80162caa131c2471671094e124824f16bd09261268249169d0936128824d1681094612882531dc63b8458d425380162ca2128c247166d093e124824b169909261268249167d0936126824f1dc23b7c58c424f80162c9a126c2471669092e1248b3d0496093476e8edb162909360058b228497091c59842498492092c76f8edd162d092e0058b2484932ccc123ca43165d002e51f8b2080130024567800a848b0024566800a84870024565800a84830024564800a847f002455f800a800f0024551800a800b00145388006847b00145378006846700145368006800700145358006800300045348002846300045338002845300045328002844b00045318002844329145208a5c843b290c51f8a5a843329045228a58842f28fc5218a56842b28dc00542139442002a106c9af001507d64d6800a83e326ac00541ed91c6002a0f4c8df0015076646d800a83ab1d8400141bb8eb2002a0dcc619000d06d630a80068347175c00341758baa001a0b6c5d3000d056e2d0800282af167c00141558b3a000a0a6c0070b3600120a4c0070b3200120a3c0070b2e001209dc0070b2a001209cc0070b22001209bc0030b1e000209ac0030b1a0002099c0030b160002098c0030b120002097c0030b0e0002096c0030b0a0002095c581001104a62b08008824f13a4004411589ca0022081c3e90011040614a800481fb0a4c00240fb8522001207cc28f000903de146800481eb0a2400240f3850e0012070c2850009033e14180048197094c00040b1848e0002057c243000102b61208008815708f400440a982760012053c1390009029609b8004814704d400240a18262001204fc12f000902460968004811704ac002408781f6000203fc0f9000101e6079800080ef02c40024075815e0012039c0ad000901c6055800480df02a4002406d814e0012035c0a50009019e051800480cb02840024063813e0012030c0770001017e03a800080bb01c4000405b80da000202cc06b0001015e032800480ab018c002404d80c2001201dc05f000900ce02e80048063016c002402f80b20012016c057000900ae02a8004805300bc000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x294c2a7847289b719ac4bd84db14a119ce00086728ec708c41f9810701fd19b619d866c8c7b1c9c5274613845218f2304c2050216184c304407b8452026c03d45ff845217fa2e6c47d0b991d861148083064201ea004c009147917162e28a468bbf08a42ef44e589ca29423afca0d14a6284c22045438a8629222a0c0090a811d761b68aaf06dd1d6e36582948eb3291c31b8adb080504f611e847d02320634086813c8c3f059454481668be717cc119872110f6187a3aac51d157a1462395c72b149d02ce11980b288d311a4529474580021d9a39ac92d14a51cbe49a8a528e5b24bc5294729848628aa391c0050f2d1c764958a528e3724cc5294717901229422bfc2450afd036e06d8a468c6b18d452347158c6e291a389c72d149d1c463948a4e84ab000412a460b813a2914305423f847e2392215c42b14a11c3e4098a508e1b2044528470b901a2942384c23101fd0fae11f83ea8d4708f43514707845201ea06ac0d5148d037e06f8a4681af035c52340d981b2291a06ec0dd148d00d61128034830b06145254297800a0a5a235c46b14a511c62388a528e0b08f409e41818302292a034c00300d11a0e118868285e70bcc5284703848a28ca17dc2fb14a10bc61788a508e03002451e46598cb2292237fc2290bbd197632e8a488cab1954524465b8cb6292237ec72f149d195e32b8a488b071cac52742e38e4e293a168c0090b050a1617182d11802300c1238be517d62f545de828485a30b4437e86ff05a22ef41428bd7177e0b340c1827f0592093c34d82c516aa29d45ab46ff85a22f445ea8bbd05091bf65e78bd5177a0a122e0ca4f0e821702159c2ad0566085a37dca530ab2294c09182da8df3291c39d85f50829118e52385b108c51bce4448afd111d1bc65258117031a0622377c31b08720d6a376ca5111921e6c40846eb87f6085a374c97b15fe25d234dc69b16d113de27b8eac8dcf13dc75542d185a22fc213fc27f1729060e0c18ba28b4b25d44bc859d0f961692372ce8713423a22370c10f01520722183cd95060e365a0bfc229065205fa36fcccb0e1a333236ec8c514911b6e68486ad1a0d1b4e66c8cdb1996333465f8aa1196d1b466ca881f1b2d11ce13d84728d9f048c23845c38b862922361c9890cd51afe21c86bd86360efc1ac4187830e292a35dc9e513be29822f6c5ed0bce291c1e180d68d73099c29f84468d6f080c0ff46b589aa050c25846a78d4e1abc10c46ad949e1d5452446a18c0e195234fc03902c50bde17b8a508d3b1ac4359821889670fdc259844688db11b452942db89b21872144c2250b49098e23c844a84a7210441e821884a30de41ba8a5e849b365418b8d968493223458288888017093434e824904a20a0c613826300162ef41298bc505b6091c5ec400b85b6091c1448bdd17e6002c604469d8cf63142126cc6318c21a741268c528d3b0a0c611836507320cd633d8c4e85070cd434e82d117e60a0c1448bde8d3b30141688be517dd0b461418bdb177a0a161258bc08507092c1298bc684970b4434e869f05060a1434d824a8d3f09fc5cb469d83062e9234dc69b14922d942e18b668d3729445258b6700a62d92003cd15000e345a34ccd4f000a354234bcd5d0f72357a345ca491c2e0f9c70c46819cfa263c73f42d59d920914765428b9da20024769428984a62f2c145818305122ea2129c2d50d0209fc129468183062e9a33dcc45149e1ad462342939a860a4c52982811a81114e1f684528cf304640c6818683072e7c04e8ba0808f291c2d98a3f008d05fe042807a8117292c0bf808b030519de119821c8ce709d415682548ce322bc4558a608cdb179c2f585ed148e14bc1e1825f06a119ae4bd8b0312ed122e72e848b1cbd18f642385e90bbd18ee31c871d093518e638f8721084918ce2ac85d701230244318c0990439175e08d85d685470cbc151462580c6019c0e2462380ee01c40e2462186ce03cc1b6461d84f611a230dc8f111e608622edca490cae176c30cc6630441185e0d281a7042d185631d8a468c272a040e4460f82861836085818d02d11826102810b039517fe0d3807a8bf31eb43d982188bcb12d41fc8446881f11ec23e821c881b103c20682168bc3294417d83e71491177641488330441176e5248657036a19522ecc52f07ee14822ebc20503fd02460fb81fd01221756103821c8ba7023c06b45cf9cba250472f43f58b9e0fd44ba45cf92ea23fc52945cd821a112a2e4ca5304e611ec2e3c473152611b229cc31f0a7113d62aa84f48b8b17a431a448190aa12022e0ca4f0d4a1b8439445b98f4208622dbc8530b6d1576757855d1d6116de3d0888a8b6b215444545a9949e1d3c36c872c8b471d0439445a18a7e0d422cfca910309167647e88fb04310bd617a8a508b3731fc64a420b9996082c6664599919222522cbcad70cb9157e1f7855e898f27fc26345378a6e0722248c49114bd16565258189152610d22c9c92f15ee24ca2c8c4d905ed090674882411d2515ee451857a8b1f378c1be8de48b1b397472f894d129e08822c5c31f0a31162618f851a8b0f36e46e545859c4608fc71245659d6615922c0c5310a3115f61fb85168af71e6c24f45778e5a293a2b3ca5109aa0bd2279c4f31d7915962798eba8ac724ec49c8a6087cf23641f38a508ac3281c4fd8a608abf)) (q (ReplayFast.packedGroup 6 0x383223cc479125d25264a48a5281cf2fe45fb80e701da08724a4c2790b8d1df63be8868928f376c6f8407d80fa1c1a4a1c051113924e6528842504421df438746a78d4e25da49ace431caa399a499c789133e1c3a498ce8709ba3a22497c47714bd24b63c1876f11e21d12494c92914a524ae6548cbe925311dc26484708b4f169c14449278b5e198c30a45fd949219842fe8658924312d435a491f8c061bfa3a3ca47116216c452385f50e8e18d248eca470cc217bc20a48cb8856232a48dc0b5016e085a48cc99b130225f2488c1fb152207f2486c0b5016e2182484c1b303621fa2481c8ad030d23fe4cd88f7930625f206cca47007e03b406c48e582ca2a2c0b546a584ca0ddc1ac45ad8dc61a942d684d281e303c40778a5e91c7155429348e18b560a2246fc22f0e251aa610281170401164e2c98a528d4b1aa435282188b5b16b414448dd87e60fc410b45d38072174a205c40b11fe294a46dc6ad013a195246cc8ef11ce156c2a78a528667041408f870881030ccc05a8080919f04fc38448cb94a6048c2ac86fb0e1a1c2c14084dd08d1231e103809903f5230e523873b0cc217bc4518414917f291c2f886610829158e44b88a10ac522f63b787448ecb1aac398419d8eda1d920cbc197033a10e245cc93d127e088245bc6ad0e2522be0c880410c3d08060ff8a830401167e525859f08691bae1fc86ea8ba7291c11585d2915b08e411d8a5e915721b442780890a0522a601f840e914f044426082670d722b04222489d807202dc0a08034912709e412a4885821a05a2441c533010a0d42440c1b30362085a43fc531035a145a43ec25f04a921ee35682e290f31d34399871290db06340c8843890d705141714237846e1c4a433c11d0e1121862048407042d217e260811110bb058454a8162909f06340c8821c8bff14bc29045c78b8e294a040c09b010217fa41cc22f0b51204e020819102cd1b0e35586c28fd30ad415b82168f871e0c3a247bd8b1e37c206fca4701be29f406c47bb948e039c3d9c08901b51e5e71e8e528f2b38f472743959c66383c1ca47939bd237ea3c8cdbf1bb11e3e6df8dd28f1b366c6d8478b9ade361234bcd6f1b150e861d086968eeb3344673476799a233b22bcc57919751b6e6528cba8d3332946604385870a325216fc2df18e11a0662b8c708cff0b7c635467b98ae31aa170c2e10f7a37f2170c2e10f7637aa170c2c50f663752162c2c50f2e3702162c2930f2a36ca149c0070db63672003c0070d32361a003c293058a0b840038d3885270a4c6b842c58cf60b143c98cfe8cf719ec3c88ce88cf717443c78cd28ba315e43c68cbc8af315e43c58ca68af30e143ba8c9689ef0004528878510261f0c3b3438586ba19ec640435d85be0e14636428d8452004c1e7828c85bf0d7416f8c5889c7269c2e843af945a19fa15dc4e3057501262bc80488497092c3f4424f84962fac127868117fd0d76125835d075e2fb2120c24109ed1f8e12087e28d371a6c3f148339cb639b2417ce591cd920ae72d8e6a9053396473548279c723922412ce391c8d208e70383a49023377c6fb480f9bc237d2406cddf1be9202e6dc8dcc901336446d347ff9b26369a3fecd931b511fe61c48d7a852333cc14847f799ea0a423faccc919b91fc66648cde8fdf3274658400b801632323f6c00b19151fa65f5835c84971fa41258bc28fd32efc5eb428b9d820a2a1cccebf05150d967608ec4866b3afc7624283850631d2142c28318e5002e141800b18ed09fe13f8c5a85071fa419a839906ca0a141418c248fd309fc62f47e784fe3172145cec3051513ce75a84f289ef3a9427b47e39d4613da373cea10dcd1f2674f86e6848339ec120469b9cf20902345ce750d350ea673883a8874b38541d243a39c260e8a2c2ce110b0a1a2c70e45858b0a38a23decde70f7737443d9cdbd0f2f36bc3cacd990db7360c34cc2931ad90e2669f838886c734f41b143619a760d8234bcd3705c10a4e00386970d3234d41498d448d331a646a946978d2e3582148cd0505210b3668182cc8593340416443a199fa0b12003c7930742001c67d86db1a15001e0038d188f2733943c8cccf0f1f32e43c6cca30f17324c3bacc7d0cf731a41c2c2df18a90d765fe824e85bf1a0433d838506ba30745fd82de8cf719ec624468197d20ebe5df8bd283072d5c0c142d596aa060a145c3af05160b54767428b85163b5a1d7c3af0d020b54766468185163b52120c2411d1e1a04742424184823a6234dc69b1d1a1a04741469b84823a5a1d4c3a91d161a0474043a984823a521d2c3a50d1638821d2c5851c590e8e1d1868b1c3d0e8e2c28e2a872b0e543458e1a872b1614713438987120e541498d4c872b1a646ad43898d2e35a21b1c36307120a4c6a543898d3235621b1c6971acd0d861b08363052635221b1c6991aad0d8634b8d6485c30b841b082931a8d0d8634c8d5485c31a5c6b1429185220b8436d8d1285c3001c69042cd87520b3436d8d10859b001c68f42c9874a0b2436d8d0e8593001c68e42c587460b1436d8d0c858b001c68d427f84fe0e541428c2106c509fe33d8c4c849f093c1c4836105c2307a127c67b1895060e166818304fe0b2412782c50d351dc60228a4687cf0f9c52440ff8462052c08e80fe8ecb00043d587850ecd09161228a3288e7) (q (ReplayFast.packedGroup 6 0x1ed457d4b0b9bda2c1e52b8dff0b092c0e3a08aec960301c403b81c695fb01b403981c695a3291c20a8ad10c292bee36b86d504312be6527822f15db160c576871095ef1ebc44443159b2a0c546cb4af58ee61d12579cd971b2a0c44578c6d114a12ade6ca8ab71b2d0c5640f831514a11e4e3c983949577297c265819308691e9e3da869c8b731e9c2dc451d8a2e2aec28e474b949e1d2c39b871295df2924464865495d71ac447e897495cf232444f889495c71e744c7897c94ef05ac53b816895bf2b3c10c87b51111037606e8a4681cb11e407280eb081d2b760e1806f039124d63458a5512692b6e733868a8cf319e45254ad9850e1ed43a245d5840a17522e9c46901ea11c205bca470786291c05b85d295ab15440d48754959f2124426821886570cac12d82991385114e29f826508a5176618f85550bb12b3642588c50de52aae52882f715560bd2565c275063a21f2514c83f14512b2641f8ac5913e222a248ce5d1cbe122c2484a9d88fe124c529821d129a2a7255fcdf11cce380c72a83a315672954721499389aa0a3a381c73d13261c0a558c26104392abe55283548907120c4a08a52955b099453e4aa9914a226c1aa4a118db228444ec4aa786da2aac1b54a7d86b229f41a94aa384ca087213ec78704f9256639d85f50c69000e4ac80030439283e36c8a0f13b1047e08f8468953b000c1104a978f0e1d1203cc5090a1a01e247ac8f5029522f6451888a82971e8445e407980f2052c525407980f20424384407980f203fc5254a8f931a25fa546c8a511360d42543c07901fd02ae0558250950b089c1284a7f91d228344ec4a7b80aa00cc0b34a758e261ab40c44a718226059a39fc7390e7e0592537c623011a0d52536ca510da2367a30cc6610c3102860b180a102c929ae524865715ba196a534c79b14cf228c4464a65820208723b0c7af1261170e04d87608afb14bc2be405380a6170c5284a6387860f5c3cd889094bb2f941234a5b8a6226ea1a7c34f15720d42505c53306a124c64648888925f292c08c818d0309208e1348a0b0e8909fe3728c671496314c4d3827f18de320a1d4c92f10450e56498892f07290b5616a83a88b0b24bc2c247e78dca1f9a1d0c95107410d864a8836086c725441b147f992a21fe2142c6e505092966372827e85bf060c37282de85071b9414142c58306254437282c51ba5001e37289510306001a2bcc6e5030615e22e8c6e503061742149c1830dca25441498db08cff060c372867e86bb1b940c1835c848f1b940c182468fdf002c3f7469b85aa1a6a120c2d504811f8e16a87e28d170b5434548279262209a412c93110490e8e49783a2874b24bc70483a494af24c471a4a55926238da526c8b30e05291609087088947128c4c789788077058c01d81689487099c1df831b06a1290609181fe947f082c66c4a3d93022614530449994a6088445c877f0aa50a06140849881bb037453980da94771e144b44847908a211c10c4a3981ee087251bc181152e062251ac0430456217a1c3c31b0872140a1c0c381070e297a150c2a1054e085a289c5550a2528ce1e1850294632fe43348bf6849f36ec2c7824e945f293c36c8a4f0b521d3c5718726870b060c3728c67070928b6460889494570ef413882fa9453226c4454a278246061a4dac53f136928961838d89144735ac6b94a21926224bc71d8d8114a235d46c48da51b6e371c6ed8df11c060e8c71b8e43143238fc71a85851bfe37b46eb8dc31b6a287e6cf8da1060e35ac3c54a1985aa395c4db88330fc61a2c4ffc4f30f9215944ff4a138d3a25d2505c7990f3e0862353c98d0d4d12164a0848514a526b626a84e10f4a1fb64c3897c80171b943f6800b134e3192005c285001524c6717840b1c611b9660c811318350b563728a531262292a0c1c183135a291c2d982d4925f3834705892f140b22d452349ff9d8e0a2a300c6010dfd1336529827b099a11a24fcc11102c50b6e16d8a528abf153c2af495b9b0236224acc95b12b2088226ec4dd099e25e2442c18d11091646528827b0b2127d64d486a5043927ce50788f913b127be1f388c506e127b626e84cf12f91da63b4877b0e89278e13d83df06e1249e52386630b5e249c4eecad90e29199e332866714c1249e4938a4693af024c2fa85028bb7292411085bd0bb5275652486610bf619624e9c037009600d24e8c4cf09610e664c38398939f1f7c3f085b3131e058a2efc6010bbd00265058008926f1e2449b49cb94a2292c091870d0e1e170c26e828e841b294c4cc820d0e5d09164c58244938f097c4e1c27704a9270601e8034937f103c23749bd861a08724ddc5510a41025604a807c9373282400449b79cce39a427d8e4b1ca11dae3b58744936b023c4ca41a198f2068463d49b194a6046423e846e8a6b14d422f424f9b86092e6eb8dec848f092c123824e887710ec23849af886611c24d6c2d5008a060a4d5cd731b1126a6044837b0a05269e63c819518f5268610e884f007e2392499c93314a1266e529846d155a11c21ccc98f08990cd619a8398932f3284654427d84fa0dc24cac111038526462988520889b04442264009934600224b7c98d12ed25ae13c846892d31db43a2496189ba292a4afc2b10556085a4aaca510e162bd41ed49538b7a1c2a4a8cd3104d234ca497ce0b07ae) (ReplayFast.packedGroup 6 0x1e565298e4b1ca21e523e4c7c90ac9148e291852914bd286641a88c516551d1e2fa87470c76058a4b0c22f0e21060e4b08bbd1702060a2aec55d143126e62ae896114410e165c08bbd07091e364b0878c90172584405458792c2161a16fcbbd05bd0b164b08bbd170226e41624579977a2e042bc45d1977a2e042e8467f977a19fa123cbbd048d166e5c0859a8fdf2e043f7400b9702002c64e8cb289e7157427945658aba15925cbc9611b692e565c08c9a97272e0464c4b9192c236da5c7c223031e05a254fc69d12fd18ee45885b30c6917f63d785fc8b2f29243a786190b2e196228fca5111a616fc38b442f8c7610bc24d45178a3e2a7c28b4b8d8c3218fa4ffc89f11151c26083870891b7044429884468bfb227c51642939492234c2fe85da800f2e044b08bbd000e1e3436982928fc715743f189fe8baf102c47c89d114a507ee026803307d502960858a77014a072208dc11b040a175c46d81fa9717262435589768b7723243d7888c8b4f16ec2d347678ece0b225c4c98f12ed2e1e08c8474970b261c47789768153040402ac0a9043900b601680550b290f961f282d0890b044424246d39afe2adc6c04199998a1b4a0cbc1970332094210fc41515a6100a10dc21f043608725c1c1451495219e08388669703323c0d58c90947f32dc6618a3e96ff14bc1938516954b0cc42aa8515954a14525bec25f12352b0e2aa8ac296f737c449a47b1956639523d5c7ab0f6208625bcc3f716ef155429c44b384ce12ca0e5c60903952dd63ba83a096e7099c297844e813f027c05482008397175410e808d03952a0e1b78a8306e10d6e21c831f06b52dc629881c896df04340b34b6d84322b3c3a240ff821203fa1aecbbd14922f94518835c94bb2ef452e45898aaa16225b5c89b16d3094c4454b67947636322bec52f07ee15f454f851e926b2c8449a444d896a11325b2c7a30f5208625b1c1111535149e2aa831f0a661464563852696c3085c5afc09b06cd2b0e1fb857506622642552cac30a352a8e36486cb04312a061fb851c94df0c7c299808d14de0dec5528352823f294c430827b023d1a0e358868287770eec540405780ae037a14bcaa30872087420782968e170f9c3854ab98592335467549cf814a08721b4c36715720da23b8c7df139e1dc25aec24f160d2d6e4cb821c8ec70d440388358824304843b142c993720b220c1c9b903050e864dc83a0859b26e416647f793721fda148c9b90521001e4dc8006852726e41494ac18a7e04442228ac1088d2d6629783ef089d2d5e18d836706d60f841284b5593b6199a5a9c8a311292d462ac809906d52d3e1368254969b23e45a5c99f12f914ae1b6836b07ce0a0438745258a4a14ac580446994a609ec239809f08d1037e523803f01bd017602e805f03ed29c6091847480c301740308366932f0dc40358366876f0efc18d83b68d131a2453846df99b21b4c36f8996890b14fc0e144838906121410e490b931e242c205844680071214001452d8a5a15fa3cace631cca173c71d87948ceb397472f894f0ce92d266ca8d97049a26f2001c48300052d1e10281c8968b07240e2822f012618d2051c0a3089d0826104820314bd2d0e270899f16252d063d2889b111517766ca85dd1b2d2cfe3d28a28967b263c4f9c7a512ed1b1e36389f296732ce45294b3b89b2294259cc4d9162526e667c822f19ed0a0e1418c6718dd25866d683231b5519d672e89b91cbd1386270896114a2267c52940fb94a209bc1b880fb05f119be337867504412a6e047822b038603ce54d81c0819f033c0798356966f040407c8356966b226c4528aa901ee0d421eaca47042e246c1ea4b33850209dc38b4b1394a615442204b018326063c52f46ff8bd21bfa57ec21d0baa023457e8b01162602ca572c97d15ca25d2598ca5305b6136413d8ac108d52b2e016805503012b161298ac4942f285c3804aa18eda094c3a247658e9e196205ec74f0ec9012602480bc950f023c0e14a81878a297a52ac0930c2917c652385f10cc218524a8c1c91502072a0cfc08d043906660cc819f0871240e42588c51111209e1ab8a8106b120963a782e28a3b14c428e47f593e21ca23f8c7f50fe2332c6668cc3196e2a82372c89b107e22520dcc715037218d22c2c5bf12a90e96525837906ea21b44814395874a0e521b0c3a510490b261648360850b0a146434283850632221caca55104d0e2652a8e4485c316146f48e0083070e544a881830dca0b821b1c36312a20e246be4a5786c635e251dc3631aed16162c28a56874738141d144e189c2292a4e3c2b3042e1bac56548d988162362192c2ab064a271a03fc07f150d1e663cc8a3a816302c4057833f06e12cbe1f889c6925b1e8c496487990f2293a596c6cb0bd61bfa199c13f0665067641e819c953b0fc413c887c8d9f294c2a886ce851b0034146432b880e0caa51bc84d123d23d642988f49373125454e43f987f20c7412f867291a328dc52545f791a226e22f1c6cb0bee178c37f46818fce1a02595c89f111d1ece3d98a4696530c6c4f14b278f6e1ed410c4b2582220702591c40114a52c8670183a2963f102c47c8516963b014401a4b1b8d1a1a0a49eca53127a1e043964b198a2e1c1c58bc3fd07fe085a1d4c3a910492c562e78a5280a7014c5254b1380c6019c0e34b0f8f6e)))) (q (q (ReplayFast.packedGroup 6 0x55e0ab8634814f314c5258c67134e029a536cb97156e29b258fc039148d025e04b8a4b09b2294450f8a489633362431d47ed841633523e8c4e111de1fb43ce87d0961b213c4724a898c3625f250ec89b0f4a222a2adc54f0ab503a607480e488af116422b847d05b91ade11c86b6932333bc16644839cba120c72f452d8d821cec38943c58ad60f1429648d58d3a224657d874f05c521fe0888b708fa32cec525476d99062e4a362c979161a25d2150c2a1112518061518b608b1714cc2c5433986722d7a2f5c5eb0c0118ee6cf8b96812f025c50f8a4889f306a42aa8102814f19ec2cd409794a6138404b8b830f4a2ed204bca51012e294c27080a709f2029c3dc889b0762222a27cc7b90a6213e444d86c506620aac31d840b11f22c7c43f876c8c770444298863b162e02023b8c1ad0edb06bc10b44f98f720ac444d888a814f294404b8a5309c2029c3d2889b0222292c53c84f90d8a0cc40408531162e18ec5e388f910fe085a362c7a5111514160338077154d029e04b8a4f14a2292c53c84f90456294c27087a51136231c5758bb50d66044429886c5014e102c2ce822911160cc45e382170361029e35987a512fa18ec4c78505162e00ec0b480a704520a04550869c8d8b0f9c1d3889089f322743d2889b1115011602280430fb1029e223844509f2029a300c6c50c011d1e3ce8bb08e8b2ecc72f471b8db20b8a0e3c1c51512071a337c59b1955190e04c8910898b024c262463b8fda25f44c784468c43244431085d48c630a0438e46258b361b6a309c31b0bf710e418845e98bf62e622c0c6e70ac912962aa8990891b35d46c443bb813a1972093cd9f172e370a08ac115024e05a2186cd95061a365a1d6c8d5172d0dbe2b089d886bf00f430f40a7814e0b720b8cab31d3a05c2188c37106da09bc31842c999d60b2216ec371132e2992169c27506cd05f65e78a4714922f945188578812f025c52387a513fd05c672a812b9cce04a634587e2812f291c5298097149e05f40d484e10f4a14c41d68129131e25f4252840b0a321552094c4e10f4a2ed452584cb14f21acc5c188c70a6215ac0888aeb148e04ac1d683a707620ed446d8b8f088a102c27c83ff02520b4c1408aa1043208a42f48b17006a18ec1178b5b02e10b4e17c8b81149105f65288b81149104a616b83710252184a081c40b11f21602054c191009a187a04bc4e106621e942988097131e25f420584f4812f13845298a4f0f4a231c5da8aeb175e292c5dc88db081625f40d48111171e14c422288db07fe102c53c84df09960cc41ef8a4714a605f40888b8f0a62111446d83ff08161acc3d28a7909be132c523833107be227c52984e1012e04445c78531088a236c20587a506620f7c14d88af0fa212341dd8a4917021d1442f861f059e08b45df4097815208bc1168bc10eda06745508769050204a452f810312be0ac41cd83b305a6025c16e840b0a62294c50e85010622291c2d9863b0eb2024c58c835f178a2922188c61f109e0dfc249836f07d61c6c04e8695149219bc3a788bf0cba2e7c3ac42dd8a3620e4524410387be0be407e83df0622040c3ef836f0b66292430f874f109e1c4c360862481531acc3d28a79148e0f7c44f860d0076058c5e0876d033a2a843b882810e8e2b740e481c3043a02a4186836f17860be20bec555154a05c40be895f05ba2d7a0bec22d0d661e94198864302f92f1e13a825496b71acc3d2860d00762f040ce8aa101f60a045ad4643833a2a84140827d02520be4309c10314bd05f611786b3148e1a7426985e90c26237c10f8643149105c62aa8a7906620f7c306803b02d205f40b9817107d2257a5e2c66907d5025e1c0809706dd04a62a2812906e12f0e02c895e8e8f291c39d874697831acc57d869d0bbe29225dfc30116011d1601e82c717760be411482810e8a1a72463c8e70fd905f65df817d118e292410e8b8101f52efe04880fb17022922296c22d0a5912362a2848f091a04a428a821d06da1b1c3124991962e26425dec98f12f92eee298811109822c5c2234bb994a613845c187a517692ede20588e70982236a5dac97512f20fd4473898f11b52ece249849504392ec6473899f0fd92ebe5288a47170229225d6cdc51bae163c6f64bab949613545288ba71192292250fc8c9174d219e11381648d2708642df82888d0b23e43558a1e8c731a143498682836306c4433442f8c7210ba339c673042d1b1e4f586c697531e343c74ba791361e9444a4ba5860e35aa5d1c68f12291e363c5878c97431db454b482190420f6a5cfc16d0441147e2fc851e973b0c9c2be4ae1949e1aac3668710951f292446986070cb11dee35480908ed71dec3b54a1f8f3a2a3a05ec6d90179181636b86049403280453049d5949e1aac38847c383561c422c9cae10b251bfe44f86348c0b181437f47738ee61f0a3bcc5b311621de43ec433584821b9c19a48d59b0229446ba8d89143d1c0646a87008bfb20d42fe4593827605242c945db93aa176a2efc5e90bbd2e6e117874101492e660a481470c32197456b89d48437332c10d8ccc8e5f2c9c46288948b27294c45c872f0b261dfc34a82208ab70cc42ad4b818f5e2b9a568cad10c2a16cc0b14945928a252c5304b2b8b5618d21edca5107b62b5c3874a218b7e238219ac4f30aca0cd2339c3370ce5) (q (ReplayFast.packedGroup 6 0x31ec52581a103352c9639d853f011a08bc5924c2b845e04440b14c2983561b340e34c2786460c6c4454bb594a21e744cf8bb49763228c4258bb0984b0c8c1bb8a7c982f0644027859e96df10e44368b6e848b1d0c4f08244976b29443c488d30e2d1fb652988dd0b8d1d9e3ce898f096a2d322cdca5d0fce31bc3b6867b0b361fb465085d104161d9a186c5510a310b761ef804f00a20a8c16e40918d520c3404848318b722d4a416c82d1061210e421883f180126f618b89bc9683226c2dc888a87c70f8c5da40a38146111a28ec51d07ee14c444d8b411086305a5a0c89b180220fc60b451d87ee1d9428e883f1681038617a80e105e1308e138847486671ab41994bc780a2085a197c32f178d035e523822b01ad0c3617f830c9843161c4064c1f83561c4260ec2810e59306e50a87009833045c10e4c178aea1e944454c158baa0c3c104418b8286213c0c54bff906a301a2c9c23b17fd0c3613782fa849b18ec2c9830d049a086c5ba43e58aae0f9207fc1a501fd304e10b861701fd30463a08710981f1d04398419b83360872605c6ad1815303602782f498171d043954c0989f6398a0bcc21d077a013c17e4177836605dc0bc83e8980f23143794333824a0a3a0d6c1ad066511a6529854f08d120c64188a608f03014455544058c0e10143c08a1b10d130165938894980703dc2ea454b8a96297a075c0eb00d11336529854f099914760d4851c980306a42aa851897ff152c1f24bfd80a619525fdc551024607da538c55114e129062a88a4097eb008c5fa46a18e9e1a82007ca530a9e003a4cdca53023211f44cd409197e602425fac0f706212fce027830515552fc636687390e212a7e3ce898711ce2a7a3ccc9010f312fbe39d8710859b33541664bed8d3a2082150c2a1042d2516482890712892fae4c3879d12f9052652988e702912fa641e88410d3a0fd25f3ca470b5e198c38a4be38d3a2d825f0c1410d3d2f7e524874f0bb5208e52388b110452f764e4897497b7006c5ecc019003a26825d5cda31015025e5d5809697af0fbc2a78518960b1f544be4157960a055c1294bc785562f1a411c82304a52f565288d7f0da21e3216ccd950bba0b5c11e8d9516920b644cb49f994a236041838b18823f0aac08f4365845627e2145c36505152f4e39d8730816702240594b9980862e625e6cded07452eb65d683a297971cdc20a4bc994ae36322e7c5cf0bb92e5e04e8368972b2ea417044f58a660c7c27a45939b0229446ba878b1b1235ac183863a8293294c2c981488673155419c4507863e141a55bca47116216ac4ac477391e21dca36ac2470cf50f1e6d18b2a81af010c1e380d681e32fe40788bf68d232adc733468791e61b5434386910d052e467208e511cd21a2c12083650516160416a84fb1cc52dee6b5878a95b30c7c128836c8fdb328465486990fd91616528879d09c21ba44828907050e292c544858495ab37746f84aa18502171a4adc95b0c751e2e34b863b172e1b446c0878a8acb398c2b24a2187de14c456a49c3994217445ba820a91fb14cc56a433b9bba2dea001ce5d0006397a08fc33b1385003e009800f023d17a62f48a488fef1e8409b8aa0817b1d0405e4135826204d456c4133825a04ca31cc8fd0d9218e23cfc79f14410d8e3fb836285230a441b147f98fee1fe2279c2910ff10d96279836490172e444054b9397223722595cb911b8d0a161428b9485070a0c5ca42cd99e20b32568cc8517252b0e5688a46894b06a42524825904a293a448c891149d14ae553852a8933126452847278e4e293a296c52d149d2a7641f8b808d0b267c3424773906e1dca411cb2b148d1d960d48ac28bd71d9452444538042007422944c3826a04dc41142b98f720ae2237c8410bd506c61ff81b0879315ac1e443c589860f1210fc21f148d0c961f88324810f11bc529407f810e01fa2bcc31d15390e862bc83a0976b16745da49458d3a2d944bc426b928a397a04bc0971772292212ac26b04a92f163a28e669787050409f82169783023405947458e8a3972094ce671d3a04a2208c7af12e90cf619e8410977f07dc03381fe8823104458b81b0917333543b34723880a22e4391822092b325645234aff8a5e0f3c28b47d78fbe2bfc3eb4933918224ca28fca510f12147a304c6090a662bf23bdc5550ef52bde4608af6977323145d349958a6226525dacb65174208625d9cb1711b51dd62cd86988af315e4105877497631e944628894866b1a2c16a83348e5f227c39747778d161592391c7810eee1c8a544c4d914a21e7434e86930f961372125c24b07451b1654486c4975f05a4539816684ff09fc5c94b979b422e5a544c9870d621acc5b28a88973f0a043004b99878e0b3a3a4ca4b18ce269c00346e793161d24526456584820b5427986e706ca1594145413382662b12227c44f15161122294c74d0e250f2625f8529079208d42bf4b7f87fe2c5c4af889c904b1b044124b7183660fa259dc19100d125a6358869d16ca25a2410c59d0dd119de19885148b9f08f45a4449596760e82249ce5d1cbe163424a84930ced12663bf8820836304fc0d84149829a04ec0a48498825739542ae88331c7e38ec2e7812a96c31ebc36247278e9e1c9a433c18f10cd2d7e1c48e54857f014c15f4b5b962e2dfa59dc6250ee92ade72a83a31565) (ReplayFast.packedGroup 6 0x2fc660c8a4a879f1d3c1e742a185460a82397c8350e5d296e0d48a5a8d271a743494b9b8e762e6a126c24d14a12fbe6088a4e977320d45dc46658cca291a28fc12d0a3d2e860968c469723305c525400d835e0032475cc41149522ce3a08c2a8edf23ac3b7424591660912576cbf1149d1a863508a4892f32fbc527494397e629423bbcb910eed20de41b8ba087f725e452740ff87f603fa422caed149d20ee15889428f3321143cc46e793ca1b9a08fc407023d181641d86048fef04c43fb413590a604d2635c08d155d31a600e801903352d8e011801f03352bd6359869d0d62094c57a47e98d5a1d3c0fb43ab84c20ddc413417f949206a41d88aa5149e1ee43f483ab11f223dc5e58b6305560ac40bf821718d12d8e52888c9133e2d344ba8aeb13161acc24084f716a616642698a47112e14bc6328b6298d3292c0d84bcb919a26742a046658cca2f2a47bc99911ed05fe0d483b302fd319643c836e82ff026c0bf4a85846a2a121d5c3b103520eac529855907de17fa631c253143d31862d288ca888313844cf8a530ab2110262fc84f175d1fa615b82b50c2e1fa262eca530ab217223f4c2b7056a292c3f4801317a92a7e4cf8a9e8fd30ecc3f4809b02fd316e21c8a8286df1aec1b74b5591f2294a17dc2fb00620bc202fc05b00be071a35cc11109821ae24f0c9e116a931661de82f8939f061c01789ce85f3294417c8a7905f5315e03c892187ee24820e1c085034e070a62ac07700d607e2628c3c1077211e2627c265089d31363568582989708140c6870491c3081409e40f3822214fc07984848383081c0e046278c4e195a074c25b06a10396027843481c7039407480e3081d1c6e06f87b3081d15fe38d8a4e8a9323842d5854888970fb423c844a8adb15b42bf4c498786020c1a84ad3811a07120e0c08d03811f7656987dc988f1ea434e88e08a3f29444cf851e8893097c2244c3f906a2ee235bc1a90d6d3096527873b15461c424b7c96f14a530662cf8187009e30623acc8f90eb100be0c3802f051d2ba6464824892f3160c57482e282c308ac0888365152a0582038c07112f10cce1998c09952a060259ac08d15870dec1aa4ab1824a0a3a54bc3e707be1bca4b7c2711671249e04681c690eb1aac4b7486f909a2bda3acc99f0f5e2b92201c75908061c5404983cb06a11e5e437887514c11dbe3b78a968b03291c451892685ab16043bb879718120b52554c09306a12a1e0278566936b085c339c25f088d13f641f8265184901be046806f038d0c264528439155e0d640468ab081430c2410440798f4a143403c8575014222f4523822b13690aa61bb826f13dd02865248575139a2154429884b00f2142c27884fd0a1a293c5258143055219cc28684f100f204440504673948e228c4468111038612d40498ac30d3a192c17142a9949608ac46f8839148e1ab4354857b114629444468c4307ce17ea050c22b150d01e625a8a490552294452786cd0a1613c42ba88c914961d842bd879b148e223461f822f0e72028401c803f00f20dec5544079855229442ba857b148e292c0a186730a1613c403c821701062cd4442821c8143293c39c822f114a20fc0a1873f014206444fa4c3f949e15d45fa8710986b213c0c34bf58ec21ac4359848097b3022406e42a98552292a321c37b00c60d52154cc3f0a1613c42ba82a90c8620fc4298855149e1b3426a81430d3a134443d88a5188631044fa4643855215d437942a985522314524418b822e062a154cc3f0552142c27e850d14920f9c5278643045e1ce461a8a4f0e7208bc0a18bd917e930d60a18c3497eb0f9c2fd464389aa050c52786cd0e2616a462186ad17ea310410e85050c8531060c68c46987f293c3668575148e2fbc61f885310aa1a7261fc8a3149e1b345f7897311150aa61548c3f0552229428584f11136023c1a84c3f9146291a154cc3f10a6293c3668855149620fc1548a510a1613c42b4856f189229f40cb869d188131265278a470d3a2fba623c117030d311634e8bee9883292c26a81430c7a1ab40c38c43022e10e261fc5750f4a222a53fc08301b90aa62ba8a7f107e226c1544a7f8aea29fc5238a49149e1b345f78761149e214c42a869c94ff142c27885750f362924464888d114a023c1a849e993d2212c53f46738a1613f42ba8c3f011e291c33980af068631045244673802e004400a8ac70ce615d461f808f148e15ec52446738ce62942620c8a313de1e944464c3f987e142c2788575158e097c1a888a5188a1e6c6204c45802e004400a867314a1310e525814309aa305a620c88d1192292261fc575167d1e5611181c88eef392c7208e510f2a39a43bb46e58f361b92232c46500e32c444bb406380e2018c1b64b69964e2da261ec7a514ce22345238aa981122aa2557caaf06a501be03b8aaf00dd1b7e6548a3f198a1b7a533c7a514cd105652385f5113e105261dca5111821ebc3c4871680df01dc0378352987308bc0d58710986f12d4088884f02862eba61ac4b5110930ce4c7898d02d11a4e2fc869298630f7c617c27b132d30b673387e38d161f8a609ca4b030e174c42746679492199c2f5426b84d639722e2ca47116217125eac6eb182528166b58bd48aa72a9c1b58a510502267c2a943cb879628121e7c6c110d5003600683cf03430214383419b98f2))) (q (ReplayFast.packedGroup 6 0x331e3558aec998b319c142800b04fe32bc3f88a4b148e29740538cab033226441b188091016368c6c68a3b146a35aa5ddcdcf049d18762a7861c94ff291c48d8a7e94db269c52549f993f229b431d47ad840e0dec3d645d980f217623bccbaf0ef2059a186c53107de06a418645218a66146c03c84010a412c8e26c829c84ef294c13b8b3893bb19ac4bb87b905391f7e2988bd684bb005412e45a1835e1dc412ec25d177515b652786ab13b90f2e04285a0871f0d541a983cb04d21f7a1c5c38f07162c0229ec53d045a0f042b64b0391be05a2258ca4f15f61c9a152c2a50aea12c24eecb03149d133659184cc8243048410b461593ba185260dc999130625fa604c8b5077e16ea147cc09051d2e966c08a510ffa20245d28a3a86e700741378372910f221c5f449a5934a1d4c60d4cc3956631f2616ce55185933062988c0096971ebc5a5430b8616028214eca5107be0a7265ec2531129175e0a184b50bad3256191837715052c7e36f8990958f1cec58f47798ef2291a048ca5107be024228dc51b158e14624c9c1431325121e098812d19290bbe02982ef090d104e44084128b6b228c2da4c6b887231ac10e4b1b943a210441e8b1a98ef31dc5a345c58b8a2d925a3c555168d07f604c806703f92d1e18f85fa910731dc52540cb84ea032c54147ff8e6e1d0c53040f59496294c3678b1301ea2902204cb471bc50cb61968882835b10240d647fd8ffa1ffc3698d8c85a7085c19b82d28cf7297433d465f8c0e234c32f49cf8246273a49cc56b0ae2297a21bca510f3a24e2218c431086e2eba65dc8c114d105963b18351109e034c0b24cb998de1db265ac2531585106620c8e5c9967094453e4063863e018a07cca53043a10e4139835901f2171a652ca510042008c6524b118042008c00e852f144d164e2b885928dff1bfc5234637948e186431b47358f361662396ca530e5a2c4439a4cb1949e1d3c389400f94a613640074ca799863362447cb09111e21345934bdf8f4a2c222afca511afe1b4458c4077863e157a033c06700ee0db23bfc77f17bd103620684f498b70c6c62d4ca587be3162651c89f193f17d431f4c9d80a61ee413d83df09b21fec1784b0f97162c3c607459b98ce292c629859a8bdf18642f74c9b8ac229844edc9db13b12a6604c8a988f6f092444f87b704a6223a2b1c7a50ac6223264cc99f0f5e25f23f4c7a5118d018e21c821d00c62aba32dca490cae196c04e87e8990f1ccc6434c97820205e263bc117031a29e212dc25b0541177e42085de97130f641f54a41824600bc5208bfb00ce31da2f7c73b0bdd273e52584d9051d095e4e78b2684ab095c12a49cf9546179a0e4cadd139e072224ec40b093a2e22606ca51077a13646068a2a85ef0ef413882f6992b1a746494b1b8d3a28524c4c98f131222ba074c08f0a6603a2351c97509c20a3a347c68f0e3e1a8a584c88d1612222a50ac7a5130e01c20fbc1f703fe019c4274701942a1d4c4ce870095632ac458d4b478f2e37922cdc9a70b35043e0878b469927267c208461387be184a25ec5b109793166528829b18b132463d78c16981f1aac607488589822212480c439155d2216442886d0872010447244c392021e1426145ef8bde087a647c5ef0441030e4c680c2923f120445e402b94960644472802b0b29106e297841a8f3f1acc3cf485190a2247a250c907050e128448f4197832e2fc2072ca4b0322039235ec2670d790cbe12f832e991b0c6c35245e78bce28da645c79b093d32263588b68969f0cc4252425984b22d3a643c74d0e6132163d78ae88c7b1ab431e4a458f6e0a22084c10914892aae270899f1555168e52786ab0b45320e29789f4958702245614c818f4a2e12419c8330eed25ae4b58a5298ff29740534c7d9caa20ac6164c7b871a2c020f8c71703e21c3247dca4b10da29e2220ca4911a61a821b9c31f08720dca20dc54f083509e64cf8a53149609e4220483791f620da061c7a518f5030606180c106a129e6525818714f2062263dc6ab00e131e647d87b512f907e65248607118a1d3c32c406580ca01cc0fc4b6d9496135c0918aca8f0708643c18b6c98ef273c08c821c98eb23243cd8b5298e70f0c1c34c7189422842636c5cd0191313e0928682988f0acc35a45e584be1792620c5c3042d254e528881d12a530de5c184e1172126fe52983ed137d30ae29783ef061928ae515821c983301944884c1791f230464cf897497830c6c59a4a13826204b447c899f14251eb604c8bc08ee71eb43b94a2787de032610e840f189d031606280c906a11dee0d4877a92c70a1c43a49058d9a1cec45b48d7920a0a1c2df8ba08fbb156430040f781ee04042224541934a1502372c8c90dc91c26029892e8ae712d42e6407f8ae601fa375c5e7043d150646b85408a97292c2678a2686cb1f743f0431d824600ba168c2810f122a0a03fc3e105a101161b28a4b008a0c8418e8039042e01fc3758b830e12185a1b2c6ab170612d41b240458d56292c5c184b517e6304421c896312e614bc4fa8a7d114a09a402283648a8b15142a543118aaa0c42608c6ab1496006400e8c3697e704340c68bae95eb050c4e84ad38a7e2b4a54cc01f00320c8c21c8aa685d70f9c17584868b0b16145274285850a31e41418a5918a62a6463d4091812229423d3c7a715e9) (q (ReplayFast.packedGroup 6 0x2922168c52f00a6292428b8aa50c8e0ff444082130e29098653386531491084e2d9803481171ab40298143086a129c01982610afa12d41cd85d70786014c35681b914a21e6c0a1843509c223440928595116a1cec10983c3072e014c356859514a6049439d82d1067e0d04524808b080616fc39a85b30d121a0a109c53b0e3a084c10a8a490e9a191c3298b5307b61c544d9849b0f962932130c0530d5a06e45288033116a322c524421f8fca1fac44641bf86e6213a019c73b0066063433e40338a6600ca056c867046a0942045c647149100ce02986ad0a4e098404586a50e76087c378821d006616cc2d888e50f4a06fc281834f015a014c35685270b2a294c01985b10b660d3c30f84210ece3002056c26914a2132c26f861f097e263c1288365015a26f4034421f86f6087c1aa408b8a4e1ab439d8053086a022c33e421f81262b0c10f8647149119f6436819113ae320c10f86471491149e0a2897884c3149c0c8818d10da14fc1ac826118d5172e133852f06b1149e01984ff0b6613042d8861e89ff2e0c4bc43af8f7e2c1215fcbbb193d07b63e185888373050c27f41a38352149a019c73b006621b46778826806733c43d289790d561cec67988a302b6051435680530a5e140c352835106f609a408887d70fb230cc0d1898f045606e438a81bb0c8e07b415f85cb075e19f401986f099e7228c049863f0c8e2922678c9790d5605141338827110a06fc6764cef9146099445589d70c6933b6133852f06a133ae2998c6a98af0abc62b47359146120439a4ce9909628b2255c40b170612ac4ba4467931e119a616c83f13b1125665b820b09292e762ba8b9c955f20ac7258c2c944b0f1c5128aae957f2afc3f14ce7997e33961058ab899b7099c16749f993f22dea64fc3a306c2330a505c08f141530ee25a8bf2985f267c61d45c994a60fbc2e44c19878622942dd407380e630625f7c6b112ed1bae39d86ea96930644027806895e32f0c525491396ba04aa487c73b193d1f8629785168f0f08645678787029518be48789130fc1004e049862f002523d625a8bf31905236e07180dc8bdf17bc52344c391ea0fdc5288853098612d446d4a2d914628b24e2c9c50e2123d6528878511e920ce1c48e551065285e4ce8a16816f291c05b8bee924f12d401d44b98b66187a152c4b90549202e2a78c2e8e6f2d2457846d397560c8440545298e6e14a229ac207124d123e1e38aaf06431b4c6c441a181360c840d0420f841e123c29a4cd791462232663ca530ab22cc45254bef8102085a371c6e317dd2a060d48a8082b308bc115863481fb213c0ac826501fa1112019c84f043a00cc30f4cb58f7221d2568c1ab0d5a0b8a340c68115a2319c33d40eb909e03ac10e4caf89c2167a147c28f14952cde140870c819f2cdc067846a995b0e2c42741f383de07cc0c44197832e292a655c7751572082a64dca4917ca28c433f4c95934e1db2095c389025531de1ef801d04de316a0cbc37b06ee065a60ac8bb112e22525d0c9a70c4925ee27084d512f52a6e29f8a9a870706440c6861286ff213c1bf838316012dce18f8b728dbb1b745fe43138a9e162a050c0a106261752050c0a118292e4e4ee8a3e90e71ca4439887104412dce2a881a90a412bbe0298aee90d32304426886894bf230442688888fb716c445187da8a6f297c104853680db0c6c1c386a500da0872532cb730146299259eccb7041632fc1664b319662294a595ca530246021a251c79d09452c7e2988842848f091c5688c670da929b6536866e8fdf1fbc58f4ab58d3227743f88a3f19b52ac663b8a4a91db23b455848e991d2326a16fccd505bd2abe6d28b2a94bb36945c9480b9b4a202a52bcda317251ff652b87fc9477295c6c742c994761ff2142ccd70591002e142800a85070a0c65649dd850632ba34cc28300150e161c286988db70e1436d4909870a32aa340ca5d0d011f9e52e87e6848f091c34045538aa6294a26dcab512110e3e557838e84b7136c4ee4015802a096a520ca41149528ae5158a5094ff005453f47ab864632d23c1c7ab0f052a6625a8b3c8c3b187452949939326292a507c84b192917662ec8b788b27137c2c941a590962a62084c1a50211106e18f841a93ef23e4507470393ee1c0a52dc3ef14b50f5e1eb8a4e906f331c52742ef89c20bba32bc0530d5a195a32ec6ad013a197230ac615148d0976008825c8f471e8c41b451f825e147a098c13117410bae27082ea867b0cf42094ce3918a2b3c44a4cdf8f36226c66ec2530b31334e5678c068f430944553476f8f4221243b74a2d8f3628b2668c84f0b3d134644b84d0814f09fc633828519a629740534c7f98ce0a1413f8cd119c20a444c88c7f19a5247e3d2891e963f1fc458f4cdb93220a4258fcb1f052133663d2897699ab091c3f34cd3995e32ac0cc4af588022bd2653ccb70416329a598c123166133460058caf0fe1333e527852d8e9e14b25b6c22f10b92b8611787109377267c463461191462c221ebc73915c1036e0718a4b0476048c5b68065081d004e52383d701b50036009800c89c7184427182be921324244dd433394961ab40928332999b099407b8352936b14bc5f98141162e26d216ace3b1c7e26dc345824105aa0a2a665c37715590dce01183728a5721dc2954cc986360eaa5a1cb431495) (ReplayFast.packedGroup 6 0x138e551869d043221ec47643dd83222d1c1ee8a970a4a12042c443e3819e3342152c14305490db602984e1051d0b661688a490b7e0db41298b80833b002c1f7873b05a206d42a8831f0bfd05565918a5081a3002c06881ab0835034e3ce8c9d14a10346168873b0e2501ee240888a801701ec0058a5305a21cec2c1871302b61b2c551859d033901ee00582d105b201ec2ba80d080f7034c528815505a20b6439d8a530186185400581b5157a160c38984e302b61b2c55183e3000201ea069c73b05a2002c45886f9156e138c5248649075d034639d85830e26056c36486cb0b722b1203dc55507be20ec0d8891b0c02085c137807b012a034c0688b0c898b155400087f7050206c430043af84a62e9a0aac00b05a2055452442e78f4a28a216cc2d1001629240aa873b036a1c4c3668aa482ab0db40aa42bf956e0afc39d8555036a19dc3668712857f1e942eb42139722316a0bece5d1cbe05f42c641d58eea3392005c00b05a21cec0da85d8801715540058a5305a21cec4cf879d036a0754109826d057e160c389815b0d9a1b2c55185390b3a1e1430a897d14920f6c2de88170f961f14327823d0a5e155418f808b02fe0e741da83a70c861a9410e89d3162e170c262807a857f002c3ce84e91491084e297873b05a206d42c486cd0e250756529800b0e760b443ce899f00a61fcc40282bf04da29a42c183970e26056c35586cb15461674571897d0c2a06c41d78a6907be1554451808b106205fc1da863f03aa0b9c3eb82130c010afe297873b05a206d42c486cd0e2505f64a6894f0bdd002e32086cd03562de432086c90d96294452982d10c2a1c7471d8a490a2a190436486cb16ca1b343608555035614e4205887518a62964529827f13ba28fc1688615134e319c7378e9d1b02294418f858f1b76392c39d805311461bf44c7800b0b06338463f815b12ba264467183af174a373c31f8d6b0b0e20341da82d917ce0afa005ce3b18ce002c36486cb16ca21d46298a5904fe27743f886c1147e269c73786cd1d3a32dc6c08a511bf21f942758dcf17ca082c36a866f167a32fc1b18ba50b0e20341d48ce1067e2f244dc8b7502fa05845f9803f0bf51bf62aa831f00a625f423284e1186e056c2cf8ce3031a1bf216cc5c316fd0afe52c89dd147e26445b38dcf1b76247433d858d05b214ec1e38d731bb636246f8863b057d145632085550d9a06ac18f85148e3b2d9446384e100a6167c0c68b910aaa0c7c451860b0dfb18fc130464f8e76323c5c646418e760b44389463f8aaa0e0c2cf43af8a5e0c9c31a8bf3075d18d63ea86348c17239c3058a148c2b05141fd460b82b61e1a29dccb70a75138e36486b10df906d60d5871282eb05d432081b509c6182a2ebc36d158910d636689e887eb1c84439418b831608721bec7af133e32441fa8b7682ab1edc44f86490c9e243c3ad815516d10db636486b117a50d0615785751241085610a8a0085a307f401986cd03560fdc5bb41fd80661b340d581fd063e30aa0fec0330e4a1b2c36486cd0356294c5b281fd133e25d42058b7683fb00cc6708be519aa319c6378c950d822e4c4c88ab50e4a294c36486cb16ca01c44c689a718a61b5465b866f197e33943fe83410d5a1cec0298d8117920b4452487530e9a191c329863f0d8206ac36686c90d962d9418f855514a20f7c0fe8d8114a601c44c381b11c76262c7258dcf1cde3a746dd85d70b1e2ddc1cb83830b0e28946b5880d0816376c6b986e91be23624270836111460a3c21a811702822f0c39b809b0c760db430a8bbb06fa1f2c1d1823f156609ac63e42d180661b243658b6511460b4231fcb271946227c0aa8cbc868300cc1a086cd03560c7c61546358fa60efc1338aa90c690d0652980330d961b2431f83e302aa0d043238a488c7f00cc3f281b11492191c451863f0d921faa31fc22502aa1856297832703561cec30a863f0786024c1a8825f042e246c03d45d7864e1f4c3ea80a30c2a1b1c5bf41f7842e2f0c08e81f70311172e1df85d6875f099c1df8ced0e3a0a6c1d787d301260ef45cc8634814714bc2608267077e172c38e829b01460ef45328041059d117e080844e8423084422f48678faa256235ac2af0d6920864cf8820900318ec52e47eb91461e94671461b930e186c4bb47e58f4a184203ac0750a051f662578442852b392c14a47bf95ee21bc4248be28e3b099c29787628d8f0f4c0418cec8d132f24512467d9ae60d3a2ebc2670a5e172c3b18cac8a7719bc67344ff8cde1dd2253c1450e21123e52985591661100e04d8ad88783048c26c828e87370abc65a439787fa0cba1b8c1450286305a1b2c83f0d8d0d3e51d848e868322c4487433f99c23392036ca7b00d90a564148abe81172b3c51640338f4a00cc52486530c9a0a54045426d933e2baa045c89f112a20f4622403380660c8c18d87a5117900ce3d2873b006622d419f83c301162924323871502aa338c3588978811700cc19f83c30e7622d41e0839f07720e6c1cb808b10da2a540c7819300a615141b683711492191c38a80990b66026c427803504da06c410b433f94ce194c52442d1911a194c5244261961222341f388010bf62942045c033116a1ab439d8053011613fc3d284350b2a13845298aeb04c20e6c1e1839d073e0b4452988f912ea056c24088950ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x22a41ea408794a21e7452380310d9a2b840258211027e294c11f86e904f202da025ca530ab2048c2358c5d09c2102c3744031948e08fc18d8a5114a6015c0a2803101320dec5a8875d05020f841ec82eb01120dec010801f00320f0c5298559024614bc1f783c90d9e1bbc4948115086100c652981230ab2051411f8a510f3a292402b804b14a6048c2ac8a47028a096c11f86b314a21b34356803109c205cc0438a8b15c6102c1438c5d116e08dc1148bdb13422394207813d158e25240e788cf042d021e5238a5317e62c4452389a1045e22da018c23b04721ab40a28a470786294c2ac81230d9a11ac427859f015a12fc25d83a50062021c1f740ad948e2fcc11b89a08097048427080ad15c6102c083814514a6048c2ac812109c229443ce80ad15c6102c62e884f0b2a12fc26484d7148e0f0c18d802b0096089c128803103a60a0446481f6820f103c2368281119207da056ca530246156409084c909ae13845238a5117e602b400e827305ae0a5a056ca4717e60f0c529884f043a26842ca8baf007e00b40258235044e02b40838a7f0062098410b42d798b6207c385426191ba2522018c40f01c611e40188b8884b7294c3e8846b109e096c5d78423135d096e216843a847f29443ce8a4914a6015c5fa85bb0ec223241f789c911961f143354211893a26820fbc96512da1c5a0e9ca530ab20dac04d87ec82eb19a45358064824311ac61a4115909e063c58084790a460842069c1450dd103367258cc2812f0f0c18d8a5319060fbc5f986f91361015e366805700661cec389405780ae1aac576405781a623e41308a4700a61b3404b811514a20f7c0668145027e2b8437484e102fe2aac17882751786246c04187a500ae106c08b8c72819b098408a8a51148e025c06988f900a61b341e1831b135205d411780cd0242045c0c68a7482eb0c6c1e189a917b604843d28174819b29cc11a822707be0c6c5c884df099609445198a83019a0b5c5a44175822e06345f9864f0309048663b821c822b034c47c8a490b7e267c3ce8aeb169a23dc4c580fb8f3a150447c86cd0902166444b8c64812f034c47c8261148e292402986cd13d630b42aa8a0713f6048452883df1076025c0a2813f094e18fc37482a30e661cf42708999124a248c48b85610ce205fc55582f1105a09d45e1809b0aa621dc11f865310d5025e06988f906ca04841308a4714a220ec1ef86cd0aaa2924029817f02ea1ac43598097108e08bc1988115116e03ec34e896900020a04440833903ed025e029812104c2291c06988f906ca29440bf883b07be155435886b3108e0cc407d81b104b62684427811717e61bc4086859f131e138404b897d08622d94382822903a505d652888f90dd213842cf8b91031a05d21bfc09d05a5074e0e982d284b7026428282d3036624420bac18f03260f7c19883c904b5048606988f90d9a27ac61689fb140e0d942aa8261149216fc56b899f0f3a1e643748aeb169a23dc34e8331107e262c090887906de126c04e81750ce214ac11f425b8b260556188838106fd034e06986ab15d904864238b2c822b2cb4326823681a7294c1308a471492014c36681550636123c52885bf022a29242478a510b7e294c2ac8a4702aa09841e1831b1352014c366814501a6102c1438c5d0452213c2ca86ad046e2f6c4d088e5081e04f401c8949039e0482069c14502aa0984523822b14a6156452383c3063626a40298bdb0156103c04180d3082219044d0827318ba1fb4213841f0d3d0456570811501a6096c205828704522f0c12f817f1125096e529812308350456529855907860c6c4d481150816317432389a0822b0f0c18d89a914a62f6c207825b131e2fcc4d089f518e609cc27780830fda171c01c842710b902ae5ed83c306360e1c281818d021a2fcc497813d0b2a045425f84d7015510465ed89a9199627d4427810d082224ba235ca5304e611ec23546418e1206340868411986627b20aaca5304c22924029883f02fe287c0aa426184c21aac576427987e209e2130c6fd0c8220fc19184110d9a291c47c8a990f4a1ba420d811704c200fc0b042618aaa320c452826089a31b3464341e7917613420f2c1e503ce2a9a320c4110dfa292447c8bcb0d9a190237ec6b10d66120420888f90d9a29245e587a50de6222c47b88bb114221e41b744119492014c3668a530dfa214c42a869d10f6048c1b6841107822942208c5bf050e104237eca490ec22944529855916611be62708ae2893b294c5f9898f093a13744d842e3828a0b8a341c02300421cda33bc01900361cda327c4e11779191e4cd8bf31362294427084668c831e943798cd911ee22ec329898b06de1ccc39840c7818e239231fc6470c29182e4d489be8bff1b441e345ef9ad62dec34b8a5c8a4b06ac4ea439196021494427808907220d520f2c1e103ca0a3a0adc15b0351175e45087028b870c7c21c8aa68b732a8c34686828a732f941d0443592662942074c91b1881035e1938a4707a606b404780e9148e246c06b441b90f60db44ba42a5899e100415243dd8ff6201c4be415b8836294c2ec874714a2239c4c380530f4a28545f7815b028a0f742ec841b14a628540ad88e70f4a261c5f7874714a2291c3058435159e29241148c0710762d6a1eec8e7135a167c0c683dd04760f9228ac7210fe9) (q (ReplayFast.packedGroup 6 0x2e940078c67134e2874420883d0d3a0fec51a874d0ea6210441e869d1c7632146c08df914b22e4c4c88e6f1b9e35ac3d28b67049201c445d86510c96194c4c5898304d629845f2858f0be61b5429d8d730da620341d480991b2e17743e586390512094a04ccd891c763a746e7863b025a376c6f88b21156620ac3f18e671caa0c3472540878aaa00cc1ef800f107606c408e812101320fec3d28071131e1ab40bf80870ef600fc0b040eb861e03aa090c22906fe1d6a043c3df0aaa09bc04383fd0c010266359869d0b3a00045cf87f6801f29240198a4701320f7c0bf800f148e041c090400f94a61bec0078123080e05d40254099948e1cec20a889f020e1edc325864507f61d6c3598b6880cf026403389108243291c2fa8a490e76105444f81210a4e1854365864b10463012090c17f00660f7c52385f514921cec37f85b3082a2adc1d788230c96191459682bf0b3a08641da8b1d09890476524846f0d821c9c09086b1023a094c1988b40823b00cc08e848e82ef0f9c1ef8248823b292423781210b3a1b04393869d00021ac4129852d148e0f3c2aa8033143a25a454b883b050209f43008367023a07bc47d41658852108462f41578f7a04b46ed413d9b9e163c406412d94ae0c8452e41218d662092081c52f09b209ec2a783ef0192103c5c340f98e8e173c4ad40819b9e19d42e78080806700cc52880f90d561ce40d240f994a600c418f81a918550206414863b0fc6093c3484033820600c42c78a5100661b446b58c5314b2269c6708d7f1d3a39bc6e7815701f21d1c71d8a490a5a28c465b8c6704fe31fc4ee8a3f101226445b38bab101a04845288031010104865e7867b0a7635cc6c4863b14ba376c6f88361025a36ec12783a31566157471f82e10f1e28145f283a081f3055c081873b006214bc18f8a510f3a15545298a4907de01dc615879f03561f0c0da84a70d620b440bf88c911460e741d383b518c603e40188a5307de29241e1873b063e30ac3e186b10356129c45b8a510f3e01dc09185550b9214bc0bf88c918ea04f41d383b50af21eac4558881024206244e9845715420bba07cc5791196190c48e85811102205c11089d3047a03e20abc10314a21e742748a48820729440818a47006202040198d6b1afe33846298a590d0227744d38a5102062924633867b0cde06644c88b670b1e373c3688cc5101a1d1c71d8a47006214bc18f8e9d1cde37e46428c19075236ec66588ab078e376c6f88b211566157471f8b07049e18ec6c48d730a7606a4360874f079e2ddc505811108422c0a096ca5111921e74136899f18c6287c09682250d6616fc4438c60820700c418f830d14a502064cf83310aaa33040d48081020604441158b1715c62f82083c6c90d6225e2019ca510f3a05dc0e7810714a2267c0b28a4904ce0efc39d84c102ae0894153803d059e207c1ed878517da2a8c37587130066192c2154157839e041c5288165149205dc018852f0e7606c40e9800b03ce2944136873b0bea2b9c0ab81a483cf290c04988c908561f3422d41d384ce0cc41f78c2b03660a820bbc1cf020e29444cf81651492099c297873b066213040bf87af17321e7c40f83db0f0a2a8c25381770085073e51a8a4682ef294446487af039e1acc2df81770511073e3d7826d19bd05de3e6842a82cb29443d7817709d22922021c2670982010c6658164834b1f0c1be416587a605920bbca35148d05d6296873b0f5e2b9c420883d0d3a1f0c1fd8c250d5a08941f48216827b292439d87af11920b645738841107a1a743e18c250cb618a414441078062294c1f7831f198103a66bf8a51179217fa056c09906f62a9a018c6cd015a1cec01881450e2100c607480ad120a041c18d803107be220c2fd855481d3041c018801b027a04540748b5482e70a6c0208305077e099c26082ce827b00c400d810701d2294c47c80ad0d661ac424087a511ee1e9437388f90d9a29245e58c150a520dba083c0ad0d9a041c4bc4115972213843744107815a1ac4359891e81d30f7c26c827b042502b65238031016e03a447c80ad0062291c52486cd0c7a13445e58107152a0f3c09f84a70e721cf408a80ad142a03a208aca9919b21ba40f3898309c20dbc2aa852f034a13f408a8a99007e058208ac21d022e04340c081771369041e0188a47149203a45e580ad09a223e43668ae11532336406181e717e6262c4c1836f0aaa14bc0d284fd134103a6018848e815b291c05680e881f712fc25d843f087a32ca074c031016f20ec1cb81b1110203a2056c6b30d6200c452486cd09021e940f386f311162334450848f11f223dc43c836e810f0f7c13782590c01015e1378ca4809709ec26c82f106722f1a018ca510f3a294401888f9133e284c57588ff169a262c07d8a48806300c43558aec806329443ce8a49006213a418d890514a615640918057009602641bd875d07ce05d43d6404b8062292448286cd0e76129c02b813114a2294c2ac8123024213840258a490062015c0988a510d621cd2025c6e9120e1cd2018ca511492291c11f831b078600c437289a8806300c4528879d170a012c52986cd148e2b8411f83c30422050409f808709c212ac25185cd043a00fc1ea817f0af1021e528879d148e00c43668ae10096084409f8141047e0f0c52985590246021c205896b08e2) (ReplayFast.packedGroup 6 0x1d345308243118a158c10a8b09114a012c603884d0646212410e823301120344028817d024a061c1fb81b115fe140c2b7856918f50656603872d02fa218c28a414793e213540a1800d09c603442d3814707e905f6603884d10922314396893d10c61fd438f82210b4e16e456f40d191ce13540a1800d0372138c19981950b4e24f43478220809700345248123004e301c19180d100960ab459740d188021354138847b14e102be0138a5302461332025c4d502862924462828f02fa014c3504027801a2924603884d10922314528879b004e261c34e89770c36102c2df81a501cd009e0068a4914a2301c424884d153e00345288a49004e1ab40b983fa804f292452984010aa2133c091814317fe034465d88c50096110c60986a101120194057802701b9065e3598196834b1e944c389770c3623cc52287c7111d02be3cd88c114a6133c09181430de62c2419188a50aa210045898059182602bc0448c5506ad0666473856314c227c448a4197959e24b410c418994a6218413b821682fb273c5208051110103562e98a5307f61ab43a78a41182606ac61c808900ca25e406a41758ea60fea0b9c8c50d6225cc3598acf111105865168107159d03be1fb84b5001a1f942ba834101de2bd415a82b70679055e3a885f6825729440068a53001630ba090c5bd0cc6197a07dc987114628b4424884d0d3a2f8c2a4861a81eb03ec67140598aa2048c4408bfb01ea29044308059019d047626c804f17220f043568614821b01441e041038d66259c67140fb8f6a095a078c00d008a1faa073c0e714a103be0068a5300162ed2073c9550e1a0a045a140cd864a2204615407f864e1f82022c73b0d6604c40fe8582806703643dd821c806308ec03f400f80ca1eca006c031106e00c43668a49001e003425a80cd096a01e41fb81b1063e17640d98c4714a20344019804515c1034645283c319150336372807907ee0b9c35a8a50810f294421786ec8063003401887390bb206ac4ea40819ae6157a025c053088500ce0a18bdb11e900c6006804b00660c7c007852f199600340a18c3b149215d4040800d00660c7c007852f1996050c26a83f90aaa00c40568051109e167a040ca51191622944d489a10bb2011461c404b863e15f2021c6c10e9e08da019c00d149200cc5288a810aea1e6c5744033801a0d041fb87a511362c7c445403191021762007c00f148e00c4663803314a100c6523800f198e29443cd800d0062294a019c6cd12f2041c3598735149100c603b857509d22922007c00f14a21e6c0068a4714922324274857501a210ac40c881b0066130c2a08030806700340d14031948e1b344bc873b0aee041c373813112e21a7424086eb03760dba007c00d148e041c00786cd12f21acc62b891e801f0c7c006814309aa291c39d8b7907f215f40d588810ade15a445b8051032e07944c9400d8066123c061800d0066003c18f8555015a123c2978ccb109e00c447387e9142a26b40a28c3717e2087411c823b01f62fca018cce118a6296413f800d01022e4c4c88033149200c400780b70f4a03e465b8c7f063e14bc6658df9091e319c2aa80ad0b1e36ec4d38e9d1cde373c71d80871c7600cc018800d001e02dc63f87a514920c7c6fc848f04fe319c6708555015a163c6dd8c5314b2269c74e8e6f1b9e1cec2968a6709d22e4c46688bb1b0226445d28587101a0ea45f286d50a762f245128ddb1be22c84559855d1c7e2c1c1278043028a185403887c30e9a262c615826b155d010e297831f008603346b587451ae6012a043cbd10cf614ec3fe8587101a0ea407781450c2a01c435687530e9a263c4c580870362045c0868b711369021e135821d01ce013c04383c11bb60a52077cc5314b209fc4ee89a718ce19ec337819913220c7c2aa80ad0a5e332c42780b71bf2163c6e7810317f22fdc07380ef17e6220c25d84bf047603c4128820e8207021c6ed8df11642033472e848b0e8a10c45c88bdb14fa137c54240f99176225c44640879b76269c1a78d7517ca0e82040c0331492003c18f852f1996155405686c10e9e0f3c11b89a117e6220c25d84bf047208ec0f787a0809719dc58c400d8066123c007858f1b9e36ec6708c5314b22f3c3408a47149214b45c98991156a269c633867b0a761ff42c3880d196e28c4018831f0aaa00cc74e8e6f114616040be80870062003c524852f0066230c2c78dcf1b7633846298a590d02291c2968b9313222ad44d38c670cf614ec3fe8587101a32dc518873b1d3a0e5c0258145178607b404d83b50019012e1cb817f0aaa0f7c29781b1063e02b42e78c67179e163c6dd89a718a639bc6e7804b148e290c35e84c1012605cc22d85b316dd012e6b5867d1ae6376c6f880810e8e03e46c0804b049e2f9472583a307420e545ca812a81030c7c2aa80ad134e38ec0818e4b18ce0c7c2aa80ad0b1e36ec6e7867d1ae6376c6f88361010214e434b40879bf216ec53384eb1b020aa45e48a251bb637c45908395010e051450a85391371021e18f8555015a213c0d88c67134e3a746e780cd11ce26b42cf8bf100a2021c5f28c2b0742392c1d68912819b38ec066810389b22e4408140999b9e055a043c55503660784169400f801e0cc41918a1c801f00cc2478087163600c45248c7f19c2314c52c811d04fe2e4c4c88087190a))) (q (ReplayFast.packedGroup 6 0x1de4988a5f063e212434e812500ca31b203ac3b500ed0196044807501b9003e3d78a4918320034529800f1492306452983c9064e01942a886cf00fe103c2b880890166036c06e400f9262297c18f88490d3a048c2a886cf1856103c0d58c3915a21c9c007406594a605043678065081d053e5e18151029e19ca0f3c9b113e9074e207808918aa140a0e6c3d7039900be356802e834306244db868b02b6068414541cd839a2de40d581d283cb0a2c6e1833b02b507864d38cb883a71ce44ea41d182b60a2a032c52f185601943b141cd818607320e7c98f09b9073618f8a5318561ce42924039934e00e20ddc80d078e0ea44a38829164205c20dcc0890726140a0dacadb02b5069e145868b02b50696145893502b50686120882f032a13ec725419d9bda0b820ccc3891055065e1c48e56832b2acc41541899566395a0becddd1be505d66ed881082cb1a643f8415f9d3a1a6a0adce9d0f9102d605a8a4682972aec52541159886045207ec15f01f9005e20084da802b005c00a40318aae00c2092c4b508cd04861e08a4a823b0c2c0504109804631da081c6e3149d04060ba8a4e80af015c52840fb834e068207ac529149d0386070838481e312dc29e40ed87e60422074c68901d10386340890881af0f0c18d860a81a30f0c5c1813f15c20f52067c00d141227f452888d30d9a21e438885850e7a1d7c24d8b36819b1e74469899f0f1220842df85a5102903261e1871a811f1d3c090402784562f4429783a117f22fdc50581a9011e04440e680ed004d031e1328164818b117c55640ab8d9a2b840068a5111a6294c091855100260fbc297844f0d9e11b412f8585050208a41778bc3011e02aa05ac0db0e35025e009832714a2003405a814514a60fbc29780af12ca025a05ac3c3135102be52888d30f3a254c0648c6d047a263c57184370bc62512039c25f1785019612f888080730b7c3b6402784ca1752009c0af004e004c52480391076003450a876f0d661a745518a3700b308a40d8866d042d015605a883b064e0f0c0d8852f162e246c4af825504be03143b18351109e031a01cc013015e1d1c528403391ce26044cc897c802700340098c3f1491004e05780131492041c0784013804e0c9c01c883b0026294c36680cc802700e4009840b0df5004e529803909b2009c41d80af001a0c9c1e1805514921d3c01c800d0c0e1b741e780430026231452984d9004e0f0c497803280ab1544091817d110201545c1898713e5015602c86ad10f60154486886101060254383809d0dba0f8a02ac00d0d621acc5678039004e2ce4140814b0d3a08a40d8812480671a840fc815b07620e9c1da80e10065004e529803909b202bc0068065081623c400981ab0d962f8c34e8551024604744b786cf00aa0fea009c06511e623c4477840b0f5e2924529803909b2009c41d800d064e004c032840b1492294c01c84d9004e0f0c006874f0c0e010c1e786dd125e11040fc815b076a03643dd80ce802715440be811d167225bc440841305d20ed41e086ad10f6185411b86b30d3a24bc6718a37043a01cc00940558d5a0152067c96f0439019605787af149200344628a5300721364013883b064e0f0c032817d130e06244bb83dd0c060514080865480cb02bc0068441130e0f7201cc02714a600e420588ef11f900e605780d7130e003452887af01f6292452981230aa2009c19383c3031219ac4f682290d9628dc0a28093019e0344486886101ba00e42f6822f008622dc03240d1815e29443d7891901ae00344c38bef0cd629245f58103112e268c2eb802703121b2c43c8a6113e228dc049884d0bc6051452989ed01f623041e18b4316560a044ab80d10f822e8c21240d18dda272c068823b0ad60ed446d40d79492294c091800d0aa2294446080d7020e03d4478819d03561b2c55186930b7e069207ac0af001a009c06b8107149214b452981230aa229444608195035606d4486817f032e02745fd828d10c2089444e819901e906d60ca86cd004e23f452941a58c52196a0cec9790bce1a720ccc62d0cad065e3d7800d118206642df81fd032e03d20ccc1ab09da196c39286290c5a291467141978c5a19620caca51001a009c06b810714920c9c1e189790bce1acc3c182691415035e01380d714a50586006804502c106263d7898717de065c335417d94a6101c13b41478982336a059ca530246154461583ef03c607440f586cf0ba6304c0c380e307220e34059406580ca30d2040cd6b0101049641d818882031ab402c40d1833a056a057c0270ec9012e6178a50804f00345248c071092213401380af001a292402586ad02e60fea057c9870f4a1a743628977142a186c270840b14a60894367896f04ee048c2a8811d1102015435683fa80ab2924462836d0d422efc02a81fe80971e9402580af001a29240138c07109a212446285d701f205cc473870118360fec3a682150ac629840a38053004e13540a1800d1492012c0b980af11ce306c07c8acd07f61d342eb8215118a1c042b18a61032a04940c38c07109221340a38051130e2c245ff832301a204044c382310d1a066413483f70a5e2bfc53e856f0ad20e2a080c219148a1f3c0cc811307ee12d4297826508a2040453e40d1801a29245ff8acd02e60fec0138c430286135447585d7015e239c60d80f90e02) (q (ReplayFast.packedGroup 6 0x82a043c20715a5001e5188006810718941058b7480ff13ec58a407d864e296a03bc329079501d6417877680030004527406b8e8a1cdc414863b02be02640d24065832206340c9818f02a901763568bfc80b3046423e847480ab23242ed404b8f62399c345880f16160ea471f81991ca21592013c027026e1a9a013c0270d5e2daa022c8c5106a1012021c757119a285a01fce6f0d1500be3d78c10804f26343d28464802f1b445d5401396422d7c1ca882f025100060068001187e2922007ce3b0341000600b83f7001a14bc52488c500260c7c0078001063e004c044801707fe0ff448d883b14662c5c035807d0365003e1bd8c3c8003004c524801700020ffc1fe83ef14a204ac0078c19064e246c0324013801a292400980010a5e005c20581cd005e1e9418f803f1492003400081cd0026005c3d2831f081609fc63388f70e020fbc72583fd1cde269c6298dbb1c7605141e78bc30c2a029c0388cb719c231fc363874d131626445f28d6b08120b2436a85870a7635cc33e880f004e00345248017000200bc05b40279bf22b3407c861116120ea413588a51052009c0af8b7b03c900fe0638a7d007e14bc41d8c49162d00fe6038b09109a2124546869d01062a6408a8b1717e60894028821d19a62a8c07b887b0226313c351402f8816294428f879b04da326467187c50869003e007800c80530d843c88829179a05c200bc1cd001a005c01781430f4a0d0418f80291612006445288f4805300bc0e68143002e004c61d852f063e00a4621821c805f003452488c50a5e0c7c0178043007e00bc524800d039a005c18f83c300aa019402281070fd5010e1bd8c3c807f00340178a49118a0c7c297803f028206c429783c30ec6097c440891b012a2f0a01fc37b187900be00981cd001a00042978a49002e1e9418f8029007e2b34603884d10921a74038898f005e292400681cd00261e9401f8b090002301c42688490d3a01c43e28d970fa635ac4c188a1114a184407c8acd1bf2314c5f28247063e1c047378a59134e36ec71d83cf0282185465b8b9319c203343a6899118ce360413584090daa009c5b38cc50f1a14ec6ba8b7b078e370c4078ad50f220ea45908b0b032a38fc0af8189008500be5f989a1043a29cc11382351872013c1fd802f0a321ab42a685470295010e4db81a6807f005c05b402f843a013c075402d89b224ba014c2650189005e000800d14a21e24460899f0f5e1c3c00b8a49134a00a442586cd141a23e42cc820d13b207a443c86ba805300040068a490a3e29443c487af1182267c387804b00a600a43d78001133e00345ce807f15d60ec4671889d0f8a326463c859d1546016451b40298b76297c007859d02e61f144bf400f94a21e243d788c1133e1c3c0258029001d005e000800d14a21e243d788c1133e1c3c52489a5005a212c3668a0d0ece23e41b889030b3227640f489e513be005c5a6887903ea2982016c001001a292428f8a510f5e012c029899f0a5e00b40d885510a5e0004006804b00a601fc3aa83b1036622742bc8216805b1d8452f831f10922b3c28b869d15462bac43d87d8805329443d78a5f133e2bac46086b30d3a2b3c2ce84f718f1003e03887c5043d000652983ef0df6294c00786cd0002133c0a184b5005200fc0c8873f116e0c72014c00d14a600042678a49001e212c52887610246035a00bc52f064e01e400b89d080030034528800f19d20034007884b149229443d785990ec2231453186cd14a60734009852f064e00a40c88043024606c443c802d0766246c43e800104be228444b8281089e0d4453e847f08b2024c428869d020218f40c0805301ce07c404380cf09361aec3cb8728805b15440918191007e0f24297802d028a05040688ae104be02d4227402d97b608bc57088b714ea1acc0c3802d00a6138406e84e5012612844f640299492003c006884b14a21d8419383c90a5e23145318a530aa206c4014805d081e00bc5be876280bb003c524800d109629443b0802900ba1ac43668a53002621e42a883270a5e1ebc2cc88c514c61b3c22785c709c209a414083db026a206440d88a1151202bc24b8603037221a202eca4914a600344258a510ec215440918327118a298c36681cd0c7a074c055404380860f3c5ed402f881e036c5ec40299492003c006884b14a21d8436681cd012e1c9a007ca511492003c0778160801f29440068a4914a6003c01f8029099e050c0918551173a30640b980d480530734529800f032200fc2978a51001a29243d7802f00ea24c452f831f10921a741fd86ad0e9e048c2a88c2b00ba30e45ed8029178602e412f80bf018225ac432857904f20aec0bd83db05720c64034402f94a21ebc5248a53001e0034059800d039a292460c80770f5e06444628a5300260f24193802f09c22a4c03f8c2b076206ac0d980c90aa214bc0a28af1029e049412f80b516b103265ed89d3045e220453a887d00a62cca017c32700260f242978a53024601fc61586cf0ae206ac0d980e3019208dc0a7802e8167048c49885bb14be0c7c4248c2b0d3a06ac5708ad101be2b2c27084dd0f8a21941ed407783f2010c06c400f802614bc528800d1492294c60c87af001e01d44988a5f063e212434e89a903ce073c636400f94a21ebc5248c19002614bc0068a53001e138403b8a5311f9) (ReplayFast.packedGroup 6 0x29245278575035214c45298a5114960e5c5bb8111010e228c1da839d0f4a231407d8c8d112a2f0c58b884f109221341128051195e2fb2050c14517862be40e1405b8aaa039a007c037035236ec6b58a4914a636045288e3b0fce32840608283148e37e40808a671146373c18f858f0346155473782a9015a066c52780c30222314c13f8c670cf632a436f80cf0eea1fe45d28587101a0ea419f800e806f028401b80250a1a291c59f88b114a20ed41d88a4b036214c40888a4702120e5c02d40a194922ee401bc037004a143403a8a4717622922041c2030f2901d65258111036214fc0128a51148e04241cb88a3076a0ec402dc0fb1786085c4e98b1d0baa16cc5a24007996e001a025c31b0a7e2cd4646821c806f291c5248a4f1496269c6dd80251ad6294c6c08a510fce328406082831bf22b3445185b711f2020c27587a50076314c2da8c270d021a7465486df0ff233840898991196e2e945b38cbf0b0e02cc0258113022214fc52884d5095212b42578037088e04a411780c518720994626820115a6016c0b78bf0809739bc633867b0c4a037c0258019003e2d1a01bc0ff0a7e04442f28143096a294426a81c302d2058c0e08bd5056603f43c04025804a06a201ac08d06f60e3a012c0250a621622012ca5101ee00d459f83df0222292c29f80750172294c01288f9149601d40a286e909c205045288a4901ee293c01a80370222021c59f81090a7e0f7c117822d02a21cac35686a907ca087402789c501aa0ccc0bf81c70142032205cc48503860d1c5e180cb065d01d65258a5114a603dc5278025006a04440438a47167e042442788f900ea0f7c05f822f017212144a881cb02d612fc25d834b068e2e440fd84df041102fe5258a5114a6292407b8a4f004a00d401b8111010e291c29f8e3b19422f3c3f38c6703c232a414186df167a35ac06087f9174a36045b38cb7197e082c6708ab9012a04f46b989a711f201d4629867b0c4a037c04c8361092a22c47378dcf1462392c45f80bf0b9e20a43c68dc5175a375c3d88e67066a398c7288e3f17ca036a03aca470b621d0443a85c10b8900de59f8a4b07be03aa01acd6b179e1f9c65080c10506292c5278a53004a319c0f086df0ff232a473789a7022203dc6e78a47149228c47258d811c7636ec29f858f0186314c33d80cf0eea2e942c3880d019a32dc1058087067e189467080e901be2dd44a38dc306c2375c5e687b100ea03dc5258a4f14a60094528803507be030c0668111010e05fc084853f11f208bc1168037028a1ba439584e10d5a1aa41f2821d009e0bec17a8275023a04945e14037844608b452388a3149604440438109109e0c6c1ef853f022a187c2d98b45018a2e4401b84df099615542018b4e80eb043c39b878d0f1e067403a8be50305049604281c6822b1e940888087109e14fc4c78a9912fa138461b859f0baa01440e38085169d03365278a51006a03dc525811114921b643a7883910d625440ef81d703b60e0c53c40b58ed2186201acdbb1ad61f9c65080c10506292c5278a53004a319c0f086df0ff232a447c8e6f134e04445238a4901ee36046fc80cd11461e9462985b70b6a19ec34e80cf0eea2e942c38113196e021c19f862519c203a406f804a804b292452780f70a3a292c0a184b514a2291c45184d5022214fc01283df055e03c418d80350a7e044452385b1020e1aac5a28093090a302c07280c4806b04940188109010e213c30f85b3168a028454380c4804b291c5258a51114614fc0a184d5022213ac53385b70f4a16d4613869d010603fc0438035028612d452380250e561c443298114806b03ec05a82b300a200d42b380fd0b3d04a6528804f0152159a092c53f028612d40888a5115ba183c493885d02d2087407e826f05f1045609884d282271b6439340838f4a291c2db8a6708c6192c32485ad181d012e71d8e4b0b1e373c4a38dbb1b86375c5e687b1101a0d84529804b16ba19d43a28075027219dc3c980831751041e25e8a4681ef03dc5238a49154a04064628a6681ef291c5d88a4881df328431d89f90d06066c24a40eb8222021c2aa86d90e9e20e4435887f01cf075c0ee81db037e29e2071ca471162292c72e80bf082e17c445f85b316d9037e6c082851356093206ec31f011a0dec1a940db858a163c0ce40d98e821aac42240d789820444020881310be051457c40a39b76163c0dd40778146099c1df8077162d0356042834d1765033e65080ce81a30c7c63540cf8eea022205dc1ab0b45016e08885d503162c9404381ab0e21012637484e1058e0b0c17a404781ee09941ac403b91461e9454c85b70b6a1a72012c22f10ba009452380b90076213c0238049199a1a9402d839f0175033645185b70f4a16d435340c994a62aac31882f8818f0c7c5eb40c58baa06f466640c185060592007ce4b1c7603a44a38b210f6220bc5298531001e057c119828b036a02fe33a858d15ba08bc5f340b9845e1d040b440af860a02ba007ce3b01d235cc4a38d891642003c3d88e3f105e2c2c0af8dd70516370c0ad863b0d1619dc5e240b7877e01da05ac0fb138d02ce1e38a250d0619dc10d8ab8800f2f3c0038a46815f01040a3400794922f9400340ab979e326c52340a7830620ca04bc53f114d020e650849318d2020a04acbab0da60c1c5114089859a)))) (q (q (ReplayFast.packedGroup 6 0x2b543a48028806b36ec6508a4b179e291c5248a3117ca00e465487e705061b7c0078a530032013402d8a4f00ea314c1ae89a7019e35ac6708cab0cfa35cc3ce826d01821fe416485870f3e0c9c2988e6f1c9638ec2c78035101e319c4e1878b1b862b541b0882902be0a2c0ad868b1cce1ec45e68dd70116373a01ac58d0cea20742d7803480eb267c273405b801e291c524804d0f3a294c527879f04da1cd202cc74f0bd1013600c87648077215463a401d8916124420c82510772209a00cc00f148e29244648a66801f292c528800f09b2007429883ef035a00ec13d854f00320f7c0358755035e257c14e82fb00b1006600783ef0a62006450e88428077006461f8a48803b00645258a51001e136400e803b04f60f7c035812311c201342ac82a30fba265c1f882ab05f6016a02cc3df04f613641f781ad066e016416e880b13c628e4227404d827e03b201dca491762291a00ec83f14390066007809714a200ec5258019001e0c941f780868033003c01d83ef1ad6292c5288075009e19dc00e80190a7e36ec26c84fb1b0238ec3f38ca101820a0c5238df90122314c088884f0d021b7c3fc88090b0e01340a281430282338473789910fca2d9c6e7831301462b443b88e4d013e0602026c019003a213c08883ef14a2013c26c8a6707ce0c4c13d81ab05e6039402686ad11be05aa04fc45d08910246007803b07de291c52787410d56307c189403b9496294403a804f0a7e003c01d8325022202445c18bc3038608bc39586ad024102465288019003a213c02784d90b3d01ce3a7857e8077292c5288075009e007400c800f09b2291c5278a670fca1e94088884f07ce22f413d832305e60c5c0268091091e156447c83670076026c0b38073158102463d2898d0fb501de52882f7043901d6524800f14a2292c523807507de01dc0488325010d02463f284eb063e202a03bca4b14a2003c1f7853f09b2103c513811900ed021e189806b0ee101de13d854f08e901d65238a4f0a7e003c5288a4b00ea0c9403b808d0222081c0438b251852185c45b810c80ef01d45258a49001e294452388e1043a2ec40844075948e29240078a5114962ec4451827b00ea0dec3d28c2716a101d6523827b09d61e9445e88e1141e0872035ca5109b20144158829c80cf0b04196405b881e308c10e4049845a06dc456809e806f293c51788390db21d3c013c86b14ed003e0078a5314a2292c298811109820974013803700b60a6c1a083c5009206a403383df00ae0cc42aa859309f2019452388b100d6013c18288131556034a035ca470c42175404d8b45178612e2033c02717722922024ca531496291c524800f006e035c01388b114a2019c02d83c506821304088853107be015c19880490b261754032887f168a2be42d981450c3d012652781110c0a1e8c34e889115f21ea4098885f00e2014c165890b0091019e527874f098206ac2d08cb110d600f4459405b804e291c5248a191b9e227c6fc8a51001e0c1c6c087e719420a0c01b8c530d0233843f788090dbe26445278ca91496269c08885311c96294c71d8a1d167e13ac53387a5064620f4420869d00b632dc10581a90aaa02e465f851b08ca2ae47378c670faa2f2433d8b451756125410283ad1aea295c6c4809902ea0d84035804110b6056442f405b948e293c448872715f216ac03a4037801e04442988a530966030c5274027804e292c524800f19c2293c52883071c96294c6c0831f00b600dc6dd87e719420a0c62986810fde20242c386df132232a46fc82670a6203745238111096639bc2608445176e292c4d38e3b0f4a228c0808a6711ee03e46338dcf119a19ec6558bc90146397c33a87451296198440987ff0e2a05143ea846480b7293c29881110966030a013c00f0d721404288850f148e29245258a4f0a62044425984c104ce11145288a53004e00dc29887a51146335c2db85b5117a0aa434e89cd12c2217c370804115f900de260853105360efc03b86bd015e050401e8b6e804f030c52740258aaa0242007ca4b14a2009401b800f016615546e781a9148e22c42988d6b1492392c5298d811c761f9c65080c10506338427980270aea15ac2b88abd07be1d5473784f90222269c633808303c232a436f8991174a2d9c0338c5301c619ec0ea8d73012a04f46c480b9015a02845258a51004a00dc05980270a6215540d48755157a04441ff83fd0ae20f7c2b5806500b5028631d849501321e341b080a0817306a400c801f0c460c42056ca4711622bcc18a85cf0a6e08bc45f406794a20f7c55e8a4f0aaa06a45258a4701b2019c05640278fce32840608d6b148e292c5288a53149200dc00780b319c213cc5278555035222c42988e4b1b0238ec1418df9143a1e94191883d10822c7c27c851b0d3a009c08889a71cde1194629827f18ce038c33d8ca90dbe033c0ea8ba516ce35cc04a813d1b120ea4414815f0516056c3458e670f622c8404c863b1b2e1a0c33b87cb0baa2d12059c00f187e2922056ca5107be04445238a4f0ae215ac0d48531149616c44c686ab0e820e6c0838b4512f6160c049811d0d5a265417c815d02a609bc5f840a190522eb40b84075835604c44ca864914a9003e0d4800f015a01d202dc1a901061554050805b038a021410b805103e6167c2658ad8815b00dc012800f148e) (q (ReplayFast.packedGroup 6 0x19e2018c039149500ae4778c81130e1e94451804d0d6201ea014c695143624fc4cf88e7126d00766e7858f128d000e00181a8802f045c01540139b9e163c125400b8f3a26ea001ca4f0006002c0068a4a8017000c00580170026292200bc6cd12f2291a009c6b30d621fac523400b9496291c3f280030e7629240058a4714921ac435987ea80172884005871102621b243f54007808e293a001c0030f4a291c4518a4b000e294424f8a48800f293c5248a470006299c4518049063e14cc00e800f179e28c42aa82a9000e01e428d40078a6614d442785bb1b02012c4d689a70f4a37e418f89870fce328406082831ad639bc5c5897d12ee01345f78c6704fe314c61b8b8300f62dac33d8ca90dbe1754241859f180236ec06787f9038e01441648b6719c202145f28587027a21842e88e4b0eea373c65580df1ae602645ae80128007292400e800f130e01240258575149e01345e787e7194203046b58ce109e639bc2c78dcf0a660a0c5238a310006292c00e800f0aea00ec5298a150f4a35ac007801d0aea293c01d8a530e8e36046708bcf0fce328414180490096261c63381e10dbe26445b38ca9134e1aac629867b195635cc2b8856b018213cc1648095009e12542f7820b0a6614d42aa80071b1203bc65b83df063e0194084813d1706392c5238a311cde163c6e7897d09c230dc5f8859f168e18845488053021600ac5f2865d0cc2173c0148dbb08661de2001ca511afe292c368879d0e8e1b0c4d3880917de319c7268c5304fe19ec65486df019e32ac5b38d730102005c0968099027a2f944e1820b0a6a28146e28bad1bae0e5402d87471c9a261c02c800300621e3c6318dba806320a4737819d16be399c34582410062074202dccb70052318c6dd404f87be0c7c0328109001e294c3a787e90aaa14cc29a8b8314a6012c18f84e1186e2fc45a38609152207bc01588df06ce250437b86f5183900ee024831f0a9e278c1bb801d09b2293c2ba800f0096261c01d866b009e2e0c356874f01ca18ca027c3df04f60da404e898717d60f7440186548077012418f854f13c609ec26c81ad07be14cc03587dd0556047c17d834501620d0c01d404d8d661ea44bb404b881623bc473831314a5012652387e50a66003c024840b11de239c3aa854f14a50126524801d148e293c00789870aea1e944bb86b317de1faa023c60511a900ae0858c4a803b0074015833114b500ee0e3835518060d4201acbef04a500ce524874f18e22784547402b803a0cc4527802b001e294c5288747148e238c52484c300762a7a015c01d154a003c5298033006a00741ef855514960e0c01588e7066226b464087e9170630dc2cf862100a2026c252402b949615540a184d50056167a01ac035003a0c9c4714035948e2ec45244033803a00cc19388e28067293c01a800f14a61b64523874b048a239c4c388a30f4a1fa46408bef00662674359848113ee23a444a81d90c5d00d600e8341149500ae299804f00a2103407d809b00be0dcc2ea40198032292a014cdc31bae05f45e683950f1e0674053401d801e291c527801d130e0c7c2a788d90a0e153c3d2831f114616dc2da869d0a42336200eca4f14a6292400e85330b11007652388a30b7629440078a4b0f4a22f43f28a6707ce239c4c385b70b6a273434e8cd9028618f46218ab0803306440278184801f06a45258019005200ac523800f1492011c0258abd0ae200742ba803514a6267c527853100923002025c02b1496291c0078019005229240238aa480931ebc5f48b80803b0f1412e84c1003a01242e5804a808f097426081110a6232142dd88b5063e099c537832d008e213c5d9804b97860d7a024c4c1003a099c5d9402b948e00ac52787410356275201ac531018d00ae014853100560c7c5eb402b94a600a400787af133e0c7c5bc84f915c900a65238a4b001e00645248a9d0f3a1304088857b0a7e099c04b844514a60dc452786850982044440982670a7e1af452186bf10da0dd41bc8885091200dc024401d84ce02da00cc019003a0c7c186401d9492003c372801907de38ec01a858f1b9e36ec6b58bcf0fce32840608283148e292c00780191492293c00e802918a61a0436f87f9195200ac59e82c90b0e203465b8cbf041628c45f286db117219f44a383611ae60d742ac81231cde15ec4d381110a7e13ec3688031131e0e64131847719c212543a48c670f1637143c8878f175a06740ca8e3f032e0b5403e86b71272060c1ba8b291afd00ae00c8a4b11c2291c0078a49149e0074014857b02221d3c36c883905c603cc026802b00960d24560898f006101360eb81e312a100d65238ce9001d00c63cf879d00761cd446b8bee80531e7c3ce86ab0206258a00eca4f1496003c5248a470af60064088853f07da133c0a184b501e211342b9845300522e3c018844b07b20072014c143099e1aac605854b024602ec0ae81c8803b11dc29f8b8f18a20944225806d009602a41f54019801e291c5298a49009a0064527879f0f3a09b463140199b7635ac5238a4914622f3c6508be5001e294c00c804d00b6293c03a8c5301c200d41058059196e1b6c45c8d7306ba292c4d38531064e144c67084950f16370c2b8856b007232a43f382830dbe033c33e81110352020c06087f90592161c7378e4b1c76163c600801d101e) (ReplayFast.packedGroup 6 0x292c52488d30012003400780290c0e000c1988a4f0e9e110404780590bd6165c5fe87f30cd20014391804719d5001e528800b1496001c01d831f001a14cc004800f11ce000c1df8c99006a324a01dc03d149d00d601d8b831311002e00580150ada291a005ca47149200340158e4b002a000c2a78035008209ec52584d90016250c527874f0a660c7c19585c3087202744f78bfd0b2201dc17f808d0a0a31ac03f81c68083291c52480150012003400788e700062944525804f0b76324c18f84c1114a2e0c4578533004900d60158e4b0a9e292400a8003066200d413d83df18620ef41b3809d1496293c26c8c590e9e2bbc17e403586620054004800d001e239c0018a4714a2292c4cf87af12fa2d845c18989009e14cc1df803a805700ac52380350fc900f6006800f0012267c3df40358056293c01a8a511492005452380831492291c00a874f064e000c1df85330c0e00ec46281f914962ff43348046806b00ac193800d0a66291c52480150c0e0024007802911a6292c01a8a4f0e9e110414985eb00a619a40028009133e000c1df8bc10076213c020804700d21ebc24c40358bfa291a003ca4714920054004800d001e294428f8773000d00ae52380150ada163c001803d060e373c5e787e7001a32841418be5148e292451880310dbe002400788e70182002c6c08a4f006a36ec67089910522166c0248ba501d2049c610801d00260e540158035007a000c18f8533077e02bc01d402b8056006201aca4f001a002400788e7009600d2026cb21072a0062025c03d001614cc00183bf1496015c13380af033e0d6a005c009001a002c0074049948e2f3c629800d17ca2924518859b00d6123201eca47002a15b40068a4b14a2292400a8009001e239c0018a47169600bc18f898f170622bc0278533181200961d58c6a802f373c2c7803d060e019200aca49002a293c0068a470012003c4738010802b00340d4804d004a37e41058bcf0fce32841418ca7196e2f945238a49146200c449582cd01820d8c5278049002a22e43fe858f1b9e000c02d830719c22dd40368065063e002400788e700a200340d48555009a162c0128a49149e000c525831f0a66002400788e7133e1ebc5a5804b0b7612ac4c48309083a005a028cd81091a200400e8b21072a00646158e4a809b00940068a47149e00ac0074025801a06a429980250b120ed407d85550b16292c02d8009001e239c1c18a15135a2e0c2cf8051162d009602d83df0212293c18f8555001a06a45238a491496002400788e700060e0c02f8987009a1e943f48a15135a2fbc5c18c37004a167c24086130c1218843568053047a237c32e80b509a5017e00680090016003a02dca51001a00243a3800e8097291c006889f0012003c47387af090e09b4129859914910096528829b03520092024cc67015500fe6338072801b0034527803f0d621acc52387eb149100fe0068a470096002452780490d921b2c59380710a5e0c9c01f404992f2291a023c30500822cea01fca470e76011c02f400d949e0034525403d94a21b4403240338006291c3dc829b159100265298b7314a6002418f830c803337e4590803f1616375c09380351b7500464c3805a801300240d48a471492294c52581230aa2000c00c80330a1213c428582db14a2232454e8c09075606b402483b1076a0e9c00880fb042e2f0c4e989c1007a018a024c7af14922324527888d0ec22fd44e68bdd0e2218f41b6862b0cb500f6029811a8067294c18f8a5a8033291c5d88a488013002401e8a471492293c03a86b30d62247a004c0030012294c1528a4a80130124193803d1492294c0018a47149e333c004874f0db202f4658800f0536292c117853309b20b8c03086070066048c00c807d0a2201bc0528077077a28ac17285e117f901f652984d902461872030ca4b0536018452940499492291c667800f007a294c0018a4f0012012414d8a4b00c301f41ef850900c20eda03ec33100f9020641a8a49118a227c0fc8605180a1a1c30c407b8e9e2c3a02dc04d0f4a2fbc3f5403d94a60c7c3ef8a5300f6291c5248a4f00b61d3c001832b03561dc446f8a4b007a217a01ac987143a1e94026803480ff227c52781ab0ee21c9c2ef82251911018626c83df053609ec18f854f0656278c618806106ee21845e1817900a200b2035ca4b18ce020201fcb5f105e01ac145815b00fe00fa041ca4f0c0a1cbc09781370d6212c2040c9a7138501f652984d907be09ec2a7847308d2136414d89e31862325a03dca47149201ec52888c914d101ee5298009080215d42ad40458276053402240758226293a039c7e703c2292a01fce67007d01b66ba8a3a80d739bc0af40659756203202fc6350005015602a8a4880b70364527402d805a292a00acba114950046008801480b301645244009948e29246678009149d00ce52484410b7e055c3a786d90c0e234c47780730b521ac42a1803310a217e448c4009948e292402d800f14a21d3c36c88ef00e616a407a86b10d661d0c46487af0902225400489191132298426389da80bb00c4633867f14da292c4d3877480b706a418f87df14a5013e5248a4f0e9e23245c08841107a1a7446a8845025e16fc31386928097228c5ef4049907e23bc4f38a10808f000c52388b110cd00ee6648c6a8073292c26c892f00ba))) (q (ReplayFast.packedGroup 5 0x1c006800f0052292446286071436291c02180050f72239c5a58919130a293c13684870b2e199c56788710ef9001e0058dcf179e1f9c0068ca10506291c5248a3117ca00c436f8005002a002400788e70182000c2c7831f002229446c0830705360a7c14c8771002636ec527807b0b3601740448363174a03a4610801d19c2012400387df1c95004e0068003000a0044528829f05321dc414d8a471492002400a80430f72003c473889f149e27fc1248133107a216442b885b11761a743328af912ee28f4501893b0e521c6443f401194960c7c00685331492002400788e70022293c0158c931706291c004800d001e239c0018b4b181226240124011949200143dc8009001a003c4738a47113e293c136848719b9002e0068005148e29240088a51006614cc001829f05321dc414d87b9063e0054004800f11ce20e40378a4f00f61b643a78a4b05c6002c0098455020a29dc427801707a20eaa00bc533032606440c7884f06120eac44683cd0a8a0aa2009c533010a240445782bd00cd0046523831f002a0024006800f11ce000c3ac8a9d169600bc4c78b83149620e42998c091312183401240079bf20132002c005003e008c00a8a4f148e292c2b6884f0216000c524874f000e06ac46f8026800f293c003800d0012003c4738a4700222922003c009001a003c5258007028a2852003c02d1c962f3c3f3800d19420a0c527803f0dbe0014670899116c6002400788e7002a291c633856d18a619ec0038a4914622f944e1806d000608f4085801f0046292c427800b00420c1c0158d810092200400e858f0fde1ff400b8dcf0e9e14cc00d8a77173608b41118af911be1acc36b8afb0026293c3588b270d660014015823d148e00542b68009001a003c473810b003e008c525884f1492002c010874f0006227c56282530f4e1dac0bb88bf050218dc30c82f904420c04181816d0a8a0eec5ab40139b76049c00983950032290c35e84c101262dbc2d9845a805b00145248a4b00160c7c3ef402b847a291c00a856d0012003400788e70216007c0118a4b109e292400580210e9e267c64988c900aa2e0c0a4802d007209ec2a782ed172d008600a8a490e9e291c004800d001e239c0018a51133e1ebc64988c900aa2e0c3bf814914ee1c5c46f805303561184189400b8046007c00a80030216213c01b400789fe3392002ca4714920054005802b1c96000c00388c5007614cc0028a4f03f200f435086691496014c02384d900ee008406840058076000c1df8007000a14cc0158e4b07be2f0401a403b80162924523800d002a002400780450102293a01acc0d149500160058a47002a) (q (ReplayFast.packedGroup 1 0xc00280790345001600183f709e9000e00180050012294414d8a49000e231452387b9002a2c24444884d1092293c0fc869d0c562112004c009002a) (ReplayFast.packedGroup 0 0x600040888a9a8003000c0008a4a8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800200000004000040000000008002000a0000004a0200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800200000004000040000000008002000a0000004a0200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800200000004000040000000008002000a0000004a0200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 55, 58, 85, 87, 101, 115, 154, 174, 205, 219, 235, 250] 0x40008000800200000004000040000000008002000a0000004a0200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j11.mp hpred)
