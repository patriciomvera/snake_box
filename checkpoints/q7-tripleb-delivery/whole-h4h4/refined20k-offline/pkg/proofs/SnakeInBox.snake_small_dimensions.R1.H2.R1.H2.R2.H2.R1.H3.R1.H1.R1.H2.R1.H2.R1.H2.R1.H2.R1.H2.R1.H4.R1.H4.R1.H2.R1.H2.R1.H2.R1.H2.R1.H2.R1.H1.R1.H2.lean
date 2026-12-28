import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c619c32863) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0xdd5b324a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1021f43d86d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x134838)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x20238460881)) (.fork (leaf 0x1d61b43584b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf7de825a)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbfd782ee)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x129e4c276)) (leaf 0x2023846e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xde19c31847) (leaf 0x14685c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x129822)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3ac728e3)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11a62d26e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xba1540e815)) (.fork (leaf 0x1de1bc2782f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xd216424809) (leaf 0x103e00260)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xced96242)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 4 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 8 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xea1a432825) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe35bf24e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec568ab)) (.fork (leaf 0x11e23445883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x11462126a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfa1b43284d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfedf625e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc758723e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x132e5e27c)) (leaf 0x1e639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xd219c32849) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12b8a6)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb6d66234)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12263d272)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0xde19c17827)) (.fork (leaf 0xfe1dc33857) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x109e0c416)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xd65a5348)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1418d2)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xd219431825) (leaf 0x145e84506))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe05b924c)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023f44087d)) (.fork (leaf 0x14624c41803) (leaf 0x15687c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11161b434)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x5d03a)) (.fork (leaf 0x1d61ac2582b) (leaf 0x14b866))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfbdf025c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xc357f2fc)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12de54278)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12a8a4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb2d5e2ba)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11e635270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xba16c0e81b)) (.fork (leaf 0xfa1d432855) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x106e06262)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd2d9e33a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13a66d4d8)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe65c5250)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1da394668c5)) (.fork (leaf 0x19a2b44888d) (leaf 0x63e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x116e2626c)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15222414809)) (.fork (leaf 0xde1ac3382f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1308b0)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xcad8e240)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x134e624c2)) (leaf 0x1ee3a4738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d21e434865) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xf3de0258)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbbd702de)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x125e44274)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xda19426845)) (.fork (leaf 0x1021e434859) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10ce12266)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12589a)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x140e7a284)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da394668ad)) (.fork (leaf 0xd619c31823) (leaf 0x144e82502))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xdf5b724c)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x20238440861)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x110619430)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x87)) (.fork (leaf 0x1d61ac3184b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12e8ac)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x11e80c)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12be50278)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce19c31847) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb0d5a2b2)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11c63126e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1021c437831) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105603262)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd0d9a244)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x140850)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 21 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe45c1380)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x19a2744688b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11562326a)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x14620c11803)) (.fork (leaf 0xe21bc3382f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xffdf825e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x120810)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x133e604be)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d21a433829) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf1ddc256)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb8d6a236)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x13a8c4)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee1dc33857) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x10ae0e41a)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xd85a9248)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13e675282)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 40 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xea19431825) (leaf 0x1448d8))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x12789e)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3345688d)) (.fork (leaf 0x19224444809) (leaf 0x15787e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1358ba)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2102202402803004)) (.fork (leaf 0xda1ac3282d) (leaf 0x160eba572))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfcdf23e2)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11f80e)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13065927a)) (leaf 0x1d639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee5d5254)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb4d62234)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x139842)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xda19416825)) (.fork (leaf 0x1ea1d432855) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x108e0a264)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd4da2246)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13b66f4dc)) (leaf 0x1de3b4758ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [118, 119, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23d4798b5)) (.fork (leaf 0xde1a433827) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe75c7250)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ea3cc6a8d3)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11862926c)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xda1341680d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x121892)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x136e6627e)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023fc70881)) (.fork (leaf 0x104169) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf5de4258)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbdd742e6)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13b8c6)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0xee19c2b847)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x1538f6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x10de14266)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdc5b124a)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x141e7c4f6)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 19 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23b4668ad)) (.fork (leaf 0xd619431823) (leaf 0x144681286))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x12689c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb215c2a853)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x85)) (.fork (leaf 0x1d61ec3786b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf8dea25a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc0d7a2f2)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13c848)) (leaf 0x1d639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe95cb252)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac738e3)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11b62f26e)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xea1541a815)) (.fork (leaf 0x1021c43786d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x131832)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x122814)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13866927e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x114e2226a)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x11620c05803)) (.fork (leaf 0xda1942682d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xff5f725e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xc7d8830e)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13365f4bc)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d21a433865) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xf0dda256)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb7d68236)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12363f272)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xde1ac1782b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x151872))) (.fork (.fork (leaf 0x10614b) (leaf 0x10a60d418)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x124898)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13de74282)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3ac7386f)) (.fork (leaf 0xda19431845) (leaf 0x146685508))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x13224444809) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x111e1c436)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x73066)) (.fork (leaf 0xfa1b435865) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xfc5f13e0)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xc4581300)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f65727a)) (leaf 0x1e63ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xed5d3254)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11a804)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f637270)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x14227c1081f)) (.fork (leaf 0xfa1d42a835) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10760740c)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x123896)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13ae6e4da)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xee1bc34867) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xe6dc6250)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de39c678c7)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11762744c)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1025fd260)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xcbd9031e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13f8ce)) (leaf 0x1ee3bc738a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023fc778df)) (.fork (leaf 0x1d21a432829) (leaf 0x159eac556))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf4de2258)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbcd722e2)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x126e46274)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xbe15c27847)) (.fork (leaf 0xfa1ec3585b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10d613266)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdbdb024a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x14167b4f4)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x103163) (leaf 0x145683504))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xdfdb824c)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023c440871)) (.fork (leaf 0x14622c41803) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x110e1a432)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x5702e)) (.fork (leaf 0x1d61ec3584b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfb5ef25c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xc2d7e23c)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12ce52278)) (leaf 0x1e63ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x10f1f5)) (.fork (leaf 0x1ce19c23827) (leaf 0x15069928c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xeb5cf252)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb1d5c2b6)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1388c0)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0xee15c1b817)) (.fork (leaf 0xf21d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x105e04406)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd1d9c244)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x139e6c280)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 5 3 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14585a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1288a0)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x19a2344580d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13683c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x12222408809)) (.fork (leaf 0xfe1bc35867) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x105147) (leaf 0x1005f93f0)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc9d8c240)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1346614c0)) (leaf 0x1da39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x10ea1b)) (.fork (leaf 0xe21a432829) (leaf 0x149862))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x12c828)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb9d6c236)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x125643274)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x20230440841)) (.fork (leaf 0x106a0b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1338b6)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xd95ab248)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13f677282)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 6 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023c4778d1)) (.fork (leaf 0xea1b434865) (leaf 0x148689288))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba3544e895)) (.fork (leaf 0x19226444809) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x113e2026a)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2402803004003004)) (.fork (leaf 0xda1ac2682d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x12f8ae)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc658523e)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13165b27a)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21a433865) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xeedd63aa)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xb5d64234)) (leaf 0x115195)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12163b272)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xea1941a825)) (.fork (leaf 0xf21dc33857) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10960b414)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd5da4246)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13be704de)) (leaf 0x1da3ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce1a433827) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe7dc8250)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc6b8d3)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13783e)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xde13c1780f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1035ff260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xcdd94242)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13766727e)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023e470881)) (.fork (leaf 0x1d61b435863) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12d8aa)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11d88a)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x128e4a276)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xbe16c2784b)) (.fork (leaf 0x104a07) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10e615266)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdcdb224a)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xce19431843) (leaf 0x14267d4f8)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 8 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 34 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3ac6686d)) (.fork (leaf 0xd619431843) (leaf 0x1438d6))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x12681c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1021f42e83d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1348b8)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x5)) (.fork (leaf 0x1d61b43582b) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf85e925a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc05792f0)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12a64d276)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xee19c31827) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1298a2)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3cc728e3)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11ae2e26e)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x13a2540e815)) (.fork (leaf 0x108a0f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x103e003fe)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xcf597242)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x137e684ce)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 34 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 8 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xd219422825) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe35bf37c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x15623c45883) (leaf 0x2b3))) (.fork (.fork (leaf 0xe214427849) (leaf 0x114621440)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1b43282d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfedf63ea)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc758730c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13365f27c)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0xd219c32829) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf05d9256)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11b806)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x122e3e272)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x620bc1682b)) (.fork (leaf 0xfe1dc33837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x124818)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13d673282)) (leaf 0x1de3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3ac738cf)) (.fork (leaf 0xea1b432863) (leaf 0x146685286))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xe05b9370)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x18624c41803) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x111e1c268)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x6704e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfbdf03de)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xc3d802fe)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13d8ca)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1478de))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xecdd2254)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb355f2bc)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11ee36270)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1422741081d)) (.fork (leaf 0xfa1d432835) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x107607262)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x123816)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13ae6e280)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xde1a433863) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe65c5388)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c678c7)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11762726c)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19222424809)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xb212423809) (leaf 0x101dfc260)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xcb58f240)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x13f84e)) (leaf 0x1ee3bc738c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1d21a432849) (leaf 0x159eac292))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf45e1258)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbc5712e0)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x126645274)) (leaf 0x1be36c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xea1942a845)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x10ce12422)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdb5af24a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x14167b284)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x145683286))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xdf5b736c)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xd219c32863)) (.fork (leaf 0x12622c41803) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x4e01c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfadee25c)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x11e88c)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12c651278)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1ce1dc33827) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb155b2b4)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xba15422815) (leaf 0x138840)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1021c428831) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x105e04262)) (leaf 0x1de37c678c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd159b244)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1408d0)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 9 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x390360680ca18822024) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x128820)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x19a2b44688b) (leaf 0x2bb))) (.fork (.fork (leaf 0xe214427811) (leaf 0x115623444)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x18620c21803)) (.fork (leaf 0xe21bc2782f) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xffdf83ee)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x120890)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x13466127c)) (leaf 0x1ea3b472865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023e47a8e9)) (.fork (leaf 0xe21a432849) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf25dd256)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb956b236)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x124e42274)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x133836)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xd8daa248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13ee76282)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 40 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c4778ed)) (.fork (leaf 0xca18c22825) (leaf 0x147e88288))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xe25bd24e)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15226444809) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11361f26a)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1b43582d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12f82e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11f88e)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x130e5a27a)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee5d53a8)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb5563234)) (leaf 0x3283505a09812a24842014)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1398c2)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x15a29416825)) (.fork (leaf 0x1ea1d432835) (leaf 0x150870))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x10960b264)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xd55a3246)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13be70280)) (leaf 0x1da3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 4 (by decide))⟩,(low h 74 [73, 76, 66, 90, 106, 10] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xd219c23827) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe75c738c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be36c6b8d3)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0xb615429813) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xde19c2782f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x102dfe3fa)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xcd593242)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x136e664ca)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x2023fc60881)) (.fork (leaf 0x1d61bc3686b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12d82a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11d80a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x128649276)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xa213c2684b)) (.fork (leaf 0x102a03) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde14427847) (leaf 0x10de14426)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xdc5b1360)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14267d284)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 8 3 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xd619c31843) (leaf 0x144e82286))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdedb624c)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xbe16c2b853)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15587a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x110619268)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7)) (.fork (leaf 0x1d61ec35863) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf95eb25a)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xc157b2f4)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13c8c8)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xce18c23827) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe9dcc252)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3cc738e3)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11be3026e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1021c437869) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1318b2)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x122894)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1386694d0)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 13 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 20 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe45c124e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x15a2744688b) (leaf 0x2b7))) (.fork (.fork (leaf 0xc214427811) (leaf 0x114e22442)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12620c09803)) (.fork (leaf 0xe21bc3582f) (leaf 0x14c868))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xff5f73ec)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc8589310)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x133e6027c)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d21a433849) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf15db256)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb8569236)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x13a844)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1622b41882d)) (.fork (leaf 0xee19c2b837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x10ae0e264)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd7da8248)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13de744e6)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 40 4 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xea19431845) (leaf 0x144858))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xe0dba372)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15224444809) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13583a)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x79072)) (.fork (leaf 0xda1ac3284d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae12423843) (leaf 0xfcdf225c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc4d82302)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12fe5827a)) (leaf 0x1d639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xeddd4254)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb4561234)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11fe38270)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x7a0d416825)) (.fork (leaf 0xea1942a835) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1328b4)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd45a1246)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13b66f280)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23d4798d5)) (.fork (leaf 0xde1a433847) (leaf 0x14c691520))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xe6dc638a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba36c6a8d3)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x117e2826c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x13a2340e80d)) (.fork (leaf 0xde1ac2782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1025fd3f8)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x121812)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13666527e)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf55e3258)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbd5732e4)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x13b846)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xde19c27847)) (.fork (leaf 0xfe1ec3585b) (leaf 0x153876))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10d613424)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdbdb035e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x10218428821) (leaf 0x141e7c284)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x107163) (leaf 0x145e84286))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdfdb836e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023e440879)) (.fork (leaf 0x18622c41803) (leaf 0x185703604))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11161b268)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x5b036)) (.fork (leaf 0x1d61ec3582b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfb5ef3dc)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xc357f23c)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d653278)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1161f5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12a824)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb255d2b8)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11de34270)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x4207c0e81b)) (.fork (leaf 0xf21d432835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x106605262)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd259d338)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13a66d280)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 5 4 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe5dc4250)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba354668c5)) (.fork (leaf 0x19a2744888d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1368bc)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1322240c809)) (.fork (leaf 0xde1ac3384f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x130830)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0xca58d240)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x134e6227c)) (leaf 0x1ea39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x110a1f)) (.fork (leaf 0xf21a432829) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12c8a8)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba56d236)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x125643484)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x1021e43a859) (leaf 0x152874))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x10c611266)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xd9dac248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1428d4)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023c4768d1)) (.fork (leaf 0xda1a432845) (leaf 0x148689510))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe2dbe37a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1922a444809) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x113e2043e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x640a813024043084)) (.fork (leaf 0xe21b43282d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfe5f525e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc6d8623e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x13e84c)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xf21a433865) (leaf 0x148860))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12b826)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb6565234)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x121e3c272)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x7e0dc17827)) (.fork (leaf 0xf21dc2b837) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x109e0c264)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd5da4346)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x141852)) (leaf 0x1da3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 1 6 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xee1bc33863) (leaf 0x14d693524))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe7dc838e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c728e3)) (leaf 0x11018f)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7a0d40e815)) (.fork (leaf 0xfe1bc2782f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xce595242)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x2023c470881)) (.fork (leaf 0x1d61ec3686b) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf75e725a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbf57723a)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12964b276)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xde1ac2784b)) (.fork (leaf 0x10817b) (leaf 0x154878))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x10e615428)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xdcdb2362)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xce19431823) (leaf 0x142e7e284)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 8 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 4 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5a290c88d096e130a232cca708ca32a228fccef09b233c2160ccff0582340228ec7510ee61cea28dc7510a19146640085d70fd5145e30286030559145625088288a1f1c6c287451390b6228a288c6010bfe0ab2287c719055907060e0888c8a1b1dbc39d450b8dd21bac451450790a6216445145038d261b6a280c42b11e610b227fc8910bae193227ec71f0c02151a22ac45511f2115a27dc71d055913e6449831111ee0c32188c311112513ce2fd889689e3222c3a8857a89df109c21780cd08c20aba276c88d02b612c418c44cb911e218430e44c982b6113a263c845105513161bf837b055d130e0dd888c8967225c41c88510965130636e89350dc112ce417889689431e743cf82ac892f1bb437382b0891f14c437686ba890b15fc445447b8e961d0c45144798b06222a23bc10f02220aba23ac6df112511ce19d8339055511c644583d108df021c0724317862e0c74157446b9a4234c218dc31b16c9106e18d8b62882f0c6c5b0441186362d7a207c31b16b90b261648a78881b0b2453b440b859229d21fbc2c914e50fd61648a7085d30ba453543f385d229a21f8c2e914cd0fa61748a6487c70ba453142ed85da29321edc2ed14950f661768a48879f0bb452343cb85da29121e1c00b14790bfe17f89ec87730bfc4f543a385fe27a21d0c2ff13cd0bae17589cc85e70bcc4de439d85e626ea17ac2f5135d0b9617a89ac8597267c16582e513210e66165898c86cb221434343639112172a1a6c0a306930fac08043438e2a1da439b4341867e0aaa195c893095e0c9e1528308815f02bc1554321856a154c386854686372d640008b5a863306dc4464307820200bc083430390262234180c05d11250bde3d187a505590bbe4e28093138d0bb652082b714850ba652f8a6102bf22340af42e3949e236c52842c994da0aec53742c7945a28ac50188d31409002e4f8800b05fa0bfc51382c713ba27b44fe800b05fe0bac51382c7145228445098a03140a27e44f5830113b50b1e50c89d311962752005c303060e0bfc4f782fd13c20bdc4e882f313860bbc16482e305d20bb4163800b1a5e34b44a9400b80162582163c2c712dd0bb6176897885d30ba44c342e385c6265a164c2c9134d0bbe17789b4860f27c4500430385fe0bf41758a15142e280c50289f113fa27b44ef8301939a271446189c685970b2c4bd82b312f90b2e165897e85ff278c15c89e485fb0bac17b89ce85d70bf417f82eb05ca0b2c4d089a31336263c4c8898b12fe085c4be42ff85ea26c217ec2f3137d0bde17b82f505de26ca17bc2f313810bd64d4800313550bce4db82b513710bbe16482eb13490b2617182c913290b8e17482e313090ba617682e912ed0bb617682ef1a5a34ac4a842ef8016257a176c2c712d90bae16482e513250b2617182c913050b8e17482e312e90ba617482eb1a5634a44a742eb80162572174c2c712d50b9616482cb13010b2617182c912e50b8e17182e51a52349c4a642e58016256a171c2c712d10b2e164897105960b8c6928d2312910b8e005895685970b1c4b242c985920b2c6938d2512950b2e00589588593259c163c88712c5002e441895480130024489800a858b0024488800a85830024487800a857f0024486800a857b0024484800a800f0024476800a800b00144598006857700144588006857300144578006800700144568006800300044558002856f00044548002856b0004453800285670004452800285632224442889e855f221c441889c855b2214444889a8557220c4438898854f002c43d8008852f21d40054287903e002a142c81d00150a0640d800a84ff1e04005427d8efe002a13dc6a1000d09e634e800684ef19d400142758ce2002a139c5cf000d09c62dc800284db16dc001426b8ade001a125c545000d08c62a180068457148c00142178a42000a10ac0070a3e0012109c0070a3a0012108c0070a320012106c0070a2e0012105c0070a2a0012102c0030a2600020f5c0030a2200020f4c0030a1e00020d4c0030a1a00020d3c0030a1600020cbc5010011064e264800882e7131c0044171898a00220b7c3f5001105b61f8800882d70b040024169857e00120b3c2bd0009059615d800482c70ae40024161856e00120aec2b5000904e61598004826f0ac40024135855e0012099c27f000104c613e8000825f09e4000412384ea0002086c27300010386138800081bb09b400440db84d6002206bc173000903460b88004819f05bc00240cd82da0012065c16b000902e60b48004816f059c00240b582ca0012059c163000902c60b08004815f04e400040ad826a0002055c131000102a605c8004814f02dc0024095816a001203fc0b3000901f6058800480f702bc0024079815a001203bc0ab000901ce054800480e3029c002406f80fe0002036c07d000101ae03d800080d301dc000406780e60012032c0710009018e037800480c301b4002404f80d60012024c0690009011e033800480630194002402f80c60012016c061000900ae0188000805300b4000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x10441ce872d16850e7634e8b5087330e6420582f514ae0fc21ccc68d15050bbe17783f707d20f3c52a42ef8d1a2a02172c3a10cf60bbc1ce82e507321a7a31cc0451115174e2e982ad0a7218e2111c223111d172e15a809d0b9504ee15b818302aa04ea2a6c0010d2a19e22a3c2b50a9a151a162c2c510e11f2640087ea8f8f0adc1ff814102751f1632288908c4f0ad431347c3856618e2040c2b5014202023e0c2b50b9516ee23185ba8b87223c0a785c28f7f0ad40438335010116a62d4888a8f7b0ad42a3453190ba218443184c9111d13f615a84fc8013002429847bb86e223e41b947b980e6029c1b747b786ea23241b7457d911615f448e84788f6705840b4842a82eb0aec2318151038a051c0ba47b1833a235c0cf45578aae0422324c649112102ee15c80ba8c4b189444746218c42223a311c623111d187e30f888e8f5b000433c46db8db6224a282c2c50a0903a6074888a8af715ec44547ab8afa222a325c64b1121191e323889086c7057c1b1428380020a0a260c4c111251e8637188928dc31b8444946dd8dba224a1fcc2b702750af615e83f88f3f0ad404040e381c6222a076c0ed11150396072888a81cf039c44540eb81d6222a019c2b3006506f60de888c8587001416145bd857605d20dcc1b9111901d6001807484df0adc2de42218442223a10fc21f111d001e003826e844b0894447430b8616224a3cdc2c510e10c4e189889286130c244494797905e225a3c5c829112d193632688908f1320c444b4785905a225a3c1c82b112d1e0615a85468a13192444843d98c8a22421d1c0090a110bd61ec83a3146a28b45158781074628d41638a2b145a28dc2d28a19143a28244f882f48f03045c44543a387461e043c183a313e20bd450589f3074219ec177839d05ca1a7c1cc8989116e262a3c1c3a3140a28244f882f48f03280c50489f105e91dfe3a687388efb0b5c16e82aa8ef3225c42f85fb0bfd1dd6273815b0a491dce06480c705551d96446814f038a07023abc26100ae04021adc331098a0d6a3a5c8930ede1b823a3c40505551a7e34f899c8a3f147c67a47438a3e33ca1d1c3a314450bbe17789c88cf719ec4eb462d911e028c130821c86cb07e446e81fc863f2f2418f8bca836f0ad419d81b684f32c043168b0284ef0a5413b827906c918ce58086331605166e13483ef0b36040a39ac7510e711cbe18382ae8e5b2cfc1348b3c8e4b2c3c5888b0116062bd44758aec8e072f243778bca8c3b187444746ff9116039446780e28df7056c22b46f98ffa1fa237bc331077a0d62373c3c107aa13ec39c4673892e19cc15841bf837e2232372c269111a12ec02e83188dbf055c44646cd907e20e445146b5912e144c451883910591ace14984d7084d1abe14784610855132e447856b0995176625b817b0925174e2e985d9055909a6134888c8d4300dc0cd430f861e224a2f3c5db0bba0ab2292c4bb0bcd0f0e159852485fb117c28042ed8ff61afa175c70d0e120ab2085c1051192042a174c37d06f22282171cbc9065e2f2a164c73b126e1cda005c2e30d420b2417482f314ba0bb400589f105d627e41e182c71419002e1e182c705fa2844512800b147d1a863468a8685c72a6454b86a105c62a22350c2f314b20fcc20683db8d1a2a12179c3db0d420e8c51282f305fa284a350ca3b0746288450c8a39145a235451543a385e6283c4f882f5859627d2179c2cb05d627ea165c3a30d421abc17982f50d3e0b2a357c2ef13951a8633d89d88d3f266402f899a8d3b2d2c0038b4c8d372e140028b868d2f314c1f78c508d23331c4018cc8877334441628d1285ff34640048d1a85fb0bac4ff82ff0cf60bf44ee42eb87721a4417782ea8d2319ec4ed468d94f622442ef8a7c8d172de41548b76843b0874447468787f613ba342c151038a06fa341c88d039201442614681912e144427d88288cf7274c05289d48cef28ac51685b10b560ac20ddcbc317ae2f645e48bcb177a240c5d941b781120202059c88d036e02cc0dd4675912e210c2f8882e8ce71a0c35f46718c5618a424b464380020b3414482828c73149c29246278e2215442a34619911e088c307c09b055d17fe44b8829127220ba1a0c33d0681089e113888e8bdb225c42e8795105104e61b5813906e10d2640983030692224a2f3c2a5089d178602c83088b9f076c0ee82aa8b03160444545cb83ba020202fc05f1119172624c8403084d171e2308463055d171637b86ff0561170e11682248447087411180b50b8308bc15745bf81220392200c4010fcd16ee0a385008b73118c0a3842a8b6f118c0a3842c8b6b0a7423085b388b2238422945af8ec21db445145ad8e3e1cda2d4c5510af513ee38f84fa8b4f1c7439c459f8e3e1ce22b9c4af0ae51676448866b0bf6192a2c8c65f0c8d163626b83508b17237c0de45878c72228a186c30d1125161655a8aca8b072c041198b028aff16842d1853e8aeb1dbc3a04573854a0c52289c8550a2515262a484fc8ae31d4439d456f911a070447084c28adb142c35c45638ba217042de42bf99b60afc66e455d8ea214321c0cc17070230622adc2610215155e46381048aab2fb45ff454598be0af4630454199f615022a1c64b11210b061608d048a830b04681453f90ae2144451453d8d921ae2298c8570cde21da291c35511e6) (ReplayFast.packedGroup 6 0xdfc29141cd955e0734558438d982e0e3460c4985855e226401e893e91ef114c47b84569307321464d46a38d4611d2045c08b0b8d2606401897292ff13a43c2497d95ae2b7a4bdc14b03e925e63d1896c92ef2c0431d8b0292eb04ac1574973829610b2139c62304e618724b8c8010fd125be151844e92db19f43d6496b897a22324b4c2db05aa0aaa499c8930dba24cc23a45378a6e1b724abcc9308ca21cc64f8cb112ad259e5b3829516d1259662083d51885255622f8954899721842b584cb04e6188a48cc9190d79258e15185b292c312e4450495f981e30924aecc251871256e02d88b08d1f224c24b82b10d1e1e824acccd1097a334a4abc8090d2e0b0440a83db0a8210324aac45d114118ae31582b092a72b7c57a4951900224be35c892f0d75253e22e84a908ad25362a7878084971adc12586be8acf159c3c0462d911e139c0ad862c91e7130447940c38186031415547f3901e1fcc3f748c7918e06fa143c4e90f1509fe13f88a3050a0a1c3f5494b901e25263fa87ee927f067446c81a292730a441bd83588c6b18142e889110a2d18be24b86350c5d24de1ec89210c9524d629483c29263094c325491f911e08b40a78224923b05fc155491387c203041da45d18baa174415649118a560f0a487c3ff07fa0aaa486c0370b7d1e9e3d38896921304fc0ab83f8910f0cfc061888691ff05dc1fc48f382b6139c3ba86e10dba0aa425e844e8443223c117809b044123be33f87ac91db195c46fc5d70c9d136626c878489d713ac3c548db839e075426248d58556173c09d48d390861e0a465c2690c95089e0e480410f6108964478225119a089a2c5c88d0b16130a464c4d90f051d1e2eb87fd0fe10b3e16780c50071100e20187468b7f222c12785be918f097413188a09187229444c808d0a4522de01e85c69167052c25282930d66242c21248b1806e03140bc8032915f0a8c14148ad828e0682455c28b050522a613483d8914f19a4328864a914b07140e484c4913f05f41ec425b84b6192a0aac15507f12276252814b11370664471819a913307140e482ae912b02441a848898bae20043f44887814202143e0488584a6167237cc5d70df1220e44b88410f1a1e0a01cc039030a00ca440c2df05c20aaa43fc917111601143a9809101c918be285862f092d21f61c08c2490f7117c26e845881db222c07688c101cd21b604680e8882331cc6238410903f3074618480597e630323f6cbf3180d1f8e5e78be4873b0e745dc47d997462ee234ecba3177d1a6e34e869a8fa72c1c58e47d1960e2c8a3e7c68915e11f3656d8af08f972b6c57b45638ac62b2a1e5c3cb154d1e4e5468aa68e5b0f2c55046e3951a2a82345c68b100a2fd2345c40f0fda2f9a207c3e90fc62f421f4c39d0e5a2eea1cec68b073a0fa42078b6e8d171a2c5d2439d8dc60e743ec8b348dc71a443e98b1e8d231a343e88b088d1b1a243e78af28d131a243e68adc8d13158c3e58acc8cf3000444986950dc61a8c33c456387ea1a3455b43f587960fd455143cb87c60f2c5474549856a15842a4451f856e1e4c301856288d721b434442cb8596207a177c2cb143a0bbc3488a3287c70b2c1f1846b143d0afe15f851e90370afc40d48099012206a43ccca5196d21de6518cb690eb329465a4873994632d2438cc7b191d21be63d8c8c90d730f420d4869982a30aa433cc131855219660a8c2890c7304c614485d97da3002427cbc517b521365e38bda90972f145ee4847978e2f72418c40b175d0c6e594831a905f2cac18d482d95fe2c4a415cafd162520a657f8b14904b2b4c573400b80162b0a410c00b1581207e50e83e28597207c16589f6903f27cc50542ff9a120bfa206cd0705fd0fce6848d0c87b7341c68642f385e62aaa1ccc2f31551002e179800b15590bd61cc8a9085e7207c1ed840d07e60bd41798a5a903f0e6454a481d87322a4a17fcd0b05fd0b0667e82c08a3f33b428f481b99d6147a3a1cce90e8520566738742857f331415f480999860afa34fccc10d3d1a5e65f869e8cf732ec33d441b989e106a20bcc4d082d151662585450d2e31622a2c54518cd20165f187ed979a1f8e5db872d8d162e82205cb7508150fde5b983f687e32dc41f8469b96da0fa2345c40f0e5a1a6c5b5868b16f51a6e34d8b888e5b2e4c5ca431b96760c6a1e7cb39079d0e8659b83a08d3b2ccc1ce440f8fb2103c34e8b310e5a2d0234ec69d169d1f6658d87d3960a1f4657787cf95b21f3656487cb95661a3654f83f587962a2a1f1ca3105dd0f2e348868d07ea0f8c5298a2f07951a363468a7e8d23286c235c9f3140d0b964c582e48773262417242ff88d60bfc1dc8d1685ff0bfc68f446b88d61a441dc8d148d230bfc68e42bf857e33643488cce857f0afc671469f8d3e335c3488ccc8d3f0afc670467b8cf633543488cca8cf70afc66f441b88361a5c62e441b8a8a31aa20bc4170d2e316a20bc54518d11046208869718ad10462a28c648817102c208868b1705104634d8b9088172e4c5ce43f787ee102c3458b8088171a6c5c743f797262e6a1f8c3f107ee1a2c5bf43f78d362e321f8cb9317310fa61f483f10d162df21f8c69b17150fa65c98b9686370c6c1f4872d16910fa634e8b56879f106c1e7872d168d0f3e34e8b548743105c1d0872d16890e8634e8b52873b))) (q (ReplayFast.packedGroup 6 0x2a0e32f892a922b222c24289150b012a06516811d145529fe448825312571424495864692bb303c4ae8416865b2f241968bca94fb2f2c5e4832912071c0c449481f9792240c5e5432d8dde0cb44494411903e104253dc3eb00ba0422492cc87124929e644886670caa192a3ccc5db0f321f9a45cc8030fdd16ae0d188b90341045e08b85ab111504b62f78569129903ae075888a82532554094812d0b8d29de0b382ae80fb07d403e81fa943f223c575827915ea2c2a4efc88b140a287a0ddc1bb13bd29d63a987491116289c046803701d6029c53a85228d0b1a144464a75826201bc15541a5807a07240d24a7385ee1eb22e0c22d0b810576227815d08ad243644583c11116031448647138e261c5c15646e58e2e15a43c0463d8dbe1b92319cb01160618cc31e88a28d0f135c14886868e4b2c443928aeb15e929c638a876b0e6d23d6449830f11ea0c324f1c70b13c529be20388ae94db26544bb82b094d71c2c3a687388c7f2c0431f8b0294d3018403280e294cf027c3cf4a65817a02fc1554a6389c63222530c2a50f6d297e25b831894bb196c403879a94b712c42274a598962115a52bc2911181233e08088cf020529563a9874906a9294e1b888f506dd23061ac88c106a5294614882ae949f1d4c39c47d580a6155a001c7d500060aba526c157089d23be42188328f231e444774a4b911a06f445d81be9493093c0fa4a478ea21ce2522c8010fe1095e12b81f494872244134826113e624da520c7530e920d4206dc0db05d128fe12682e8947b098418c4a3b80c601240cf465d8c9609a40e040e79116197401e80e69473195c32e819c946f028c0814a358a8609a42614073820a01cc0804a3394520c1c09c82ae9463224c3818bd2945f217c3c54a29821e02640834a2781ca01ec0734a2587d6288e051836a822b1d4439d411382260454450416b82d60aba3dfc0a10f7d2746649887310120b0464f8cb10d2e20542a089d09443025403d81f28a2b225c42f85148e7b0f041ea873c943f26f41f149658baa14e4488434f92ca0d3a4c7c09113f2135c4b2c90506a125663b7873692af22340a881c5037921ae14a87ac85eb256454e888d1512073417a8aa515710ee61dc8956903b25944354411931e2594208467b877219ea2a2c9650a891a6e4ac881c8d23259c34d43f192ce0fc2172c95905ca1a4459143f792ce0fda418c96710610e664ac8398943b256417a43cb85ca25641e542f392b20bca345c2e512ce25643458c0687d325644b382e507d10e76172895912ce0e723e7c95905ca1f3a346c95905ca1a32207c2e512b2259c2078be48e5b0b944ac872c94370b944ac86911639158e4ac82e50ac50fd64ac82e507e90f8e4ac82e507c50b1e4ac82e5058d1a264ac82e50d122bda412c00b104920261dc8808857f0ee415f481b8772206a34fc3b90d3d1a5e1dc869690e3263c438486f931e21ba20bc965082d106e4b28c3f08351d764c78c7689c7263c63c44ad8eba1e6a1f3c88b01820eec074426589c612b41f3826509ee0e8a50bc15907f1120e24188030fd5285638f873694270aac1a082a306d5284615785c7052210a2507c19b009e0682320c583161d18fe320863f056128362488cb881d703ac45a80e894171a544b64a098e1e1c441564a078962055c18c4a018182041a472c1b911ca070244ec043049e22724ffc331098a148a4fec7e50c8d27ee580824716050e2e2fd84fe870b0e141c588a0859b0b3416882aa93f3024426b834e93ef225c2fd88610f1527d614384e713e717ec44749ef8782148a4f6ca2d0b4a28aa177cbef07020bba4f5c88f09ce056c10f4921912217ec448859d0cd6248432249e985ca256454e856293cf093c07249e58ed21d024f1c7490e7122fe44580e7117e03aa4f0c15b037d25ee26b897a93bf2ed44498bd717b2277618f8bbd13b72e7c5d349d9931e259463e8bb511262ea45de8bd917d62fec6078c251872105c63c8c89124a321463b8545186a30846058bf717d2266e5e98bd5063e2e7c3ec4925877232844cd887910361a5c30fc2c1102a15044e8461d8c3e249430e49d78bce1f9a4eac3dd06620daa410c7fb0fdd002e4ac88210016073454d400b8732002a4c7cc6d0f4e31ba4acca4f029a29421dcc95911190b96172898f111614d41dc4965988631044b289d38ebe222a4e8cd0f05fd273e2b28780939b0a944e5c4af089d272601b84990faf052c0cd47d58fae1f5415844bd897a12c43f543cd879a0f4c45048ad838a22b24e3c75307821ce24e2c98712720aba4e1c85f0f2a20ca4e0c4bd09621fba4dfc29d06f61eda4deca2d022e28aa4ddc3c10769016602c89b493731e3441949b7912e1c544d949b5806e00ca4d9c89710c21e124d8c86109d20dd24d7c5a10b46228a4d6c4b1092526063fd898093571af435f85351006066a3dec5650f7926a63f2878a934f200c35c49a58516268a13dc6b904f61ada4d1c2a10505268601d8032933f171c22a499d889e115c14e80d181a20aba48cc9190d7d0c9619282ae933732c4232497b812225ea4cccc9b1959076655781d91561265e0a8846308a9265658086371605264e268850485df2fdc165cc0b18410b1e16582c705dd26464c385c712c5263e1dc804505c926365d38bbc93171f943c1498981d201240724987811a) (q (ReplayFast.packedGroup 6 0x27424eccb6515b22762320c64113e227a21dccb6507711f8e56c87e285cb27c432082e490bb2b6442e455595b215521e5c9f107951a2e56c89f10c822b6c345439d93e219041ce47cf93e219043e7468d93e21904346472d93e21cb250dc9f10c82286a2b1c9f10c82158a1fac9f107e90b1e4f882c68b0b19042c246898c8227c434448258c822092005c64100162b4c57442c196ca0b022a0cb650a812e2656c8be895a319045684acf8c822b3a21ccad917d5013e2158439009d18ae26d8782887310e4110404b8492071c0d04033809600ca314c6290c552e1e04b8102970b05041fc440f80762c8a1f4c64115b227c41f487e316ce103a30fcb651036187a5c1c58315d517165868ad70f990ae615c85c4970300b418a45778aee1ada3fec7fd0bae1fa2441c8970e16220a52dc4e714b52dfe4b584b10fcd2df63b7873a96f719044f8872d039a16125bcc4dd09c22afa3e8c7d107412dc60218b7096ef1e543bc4b7590061fa25b9c89710862a625b8c141094a066a5b7c7fb0f1a1fa2476c78512862bc2031c66b0bd623b2017c02f00c615ba5b5cb6b16db225c3858aa09613052c5844b6b912e1c2c3c284db029607d25b4c4e713e6225a5b3cbb3103e2ed25b2ccf709d233e25b1cafb0e492d86134864a91b7225c3ca879683a3236c0e882e896bf225c26d88c9128e1e125aec485122e11e2121c24704860aba563c17d11192b160a081548c832b140ef8ac68bfb223c5768af90c81077e44885fd03be223a46ec42f11ba10aa5adc12102052d66144877296af09a4284491d94c6327a0c0c18112391f4e3e98690969f1fb420848cd86e623341ba43d187a22d3a5aac147033d277e4f88a19137a0fd209dc14302750f8e4f883e313bd11a65708af508d12d4e3ae8bc092e712644b949ed82962b2a2fac5f30bea0ab21f1c3e3058e27b450c4b518a2e2242137c5db04dd2d3e149898e969b139c4bf8511111d2d2e05280a309fa223a5a4c2af052213ba5a3c88b0222086a511c4e714452946032821a8587294426282c3055d289615284e714492d161bf80990f750b0e2e382c296870aa423a4b4187de1b7259fc0a312092cf61d08b0b16412cee19982aa9673033c1574905920a0daa59bc5bb16652416482836c966b0254157492992521e2a599c4c5137e0dc404c82ae96630d4403f835882b305643e343a195b60e82348cadb0d210f3e56d83ce905f2b6c417431b95b60c6a1f4cadb07d10e7656d839c881f2b6c2074b2f89ae052c212890b084d24a64948788965b1d443a04b2b89ce026c1b74b298f2a204c3f74b238192015c0194b1f8ea21ce210dc88b007a03b210cc21b04320c6222dc15b08b501e61ba807906d52c76274879683772f0c0dd4b1b86620cdc39c44c7912e1c2c2634b158cb2193a589c14908c610b24becb0f0e4a09e44be4b1180ba042a584c4d703e91ea640187a90f4e109a2f4caaf0bd22ac2379cbc90de62f2a234c5831615000e234800285c72f245e582e30649119e329866111450ac600282b08007119c00149cb939612bc583c0b708b12c16257845a94b7056c52d4aff8e921ce257ec2530c992bde5e485c517952bce44984bb00ba0c224e1c8030fd117c62f889c295e30cdc3c54aef89b61e5a573c0a307c20daa56ec8970f1a075a56dcb2f04a62cb2179c2f3153a2a9256ccbe1066e2f7a56ac4db0f2d2b360ed8409142d2b2e048824f03ea2b2647481f290ff1aec43f86be949f0f04527446f91160aac061846e80b3060402c4ac391160f4402186fe9583224c02e83e506112afe0e581c711412af62a8878092471fbc49187e6956f0f841834ab58a4a12ec152890b08a12ace01780630371237e33588de955b179c335864e91d70c0c18c453b8a7614e418448c5995a1a7a0fec1fb118a07f20ebc70b11d507460e881d709892aae26d887092cf2c041218b0286af0d5c462835891d72104438482d8cd60f62414c82d10522c045818af915da23ac5754933866e0cc439b48c78e921c2c3a0426b8f5609ac2bd4871912e1e0c496878890df14e449946fd97921bf45e5481d911a0df41bc88a5118d1cbe1a083e102721cba027c42b0342066c02785c689c72074271441b8836138a1f8c41b10dd0e861d083f087330e6455e42f385e62afa271c4e310e115162718c8a8817151460e8c3687ef0fdc4b3840b17612aa61fb8bac8ebb0fdc5d545458a8a1d7220bcc3b082d279e3d1886a934b0b5419c89a4912b135c44a40e78cb2039a1c5c38b1121016605f80588a5b14a4445852d13cd281e0c18a068997132c44748a7914e2242484c5f50aa61e023e0c17712110b4e19a85fb05a6028444742d38bf6223c04487c080730b4c01c4aa787fa0a8c45549a385ae268a4dac05713691c5e38b85668f231c743c848e591ca22322a5c5ef0a9615843c0464387fa0cf41518642926f24dc4484169826e05a4228455f8bea157c2a587808f271a6c3c94aa386620f74152837290db21b44454107812e041a30ec61d111d2a864228784953f21843c24a9b880e10241554a998bee1e0a54bc28305552a5602d83089527052c0f949a3880e268a548cc39082d2a3e17b878a9367225c38288450be226ca546c795112d0ed61f283b49177041c45d81089517207443749b5817e05e44da4a8798422a163ae8c350a89) (ReplayFast.packedGroup 6 0x204c5cb457b8af6222a476c8ed112d2fd61bf84e706620f7404d82a506ed075e0eb88968d0f008400e868697e70fec0bd849913592d763d388c8964b2c9444845538e1a154a569c54f15a52a9e5ae888a934b0ff44d24a07940e22324bcc70f12f117161998aa687430e842e24bf1807a04440e4805100e92fb63a489e4972b044c5ca88a097d7179c3f54be9822628023eac1110fa92f9e23b8104881f094c32342d185a2103a5f1c0890b95286e0bc817705551a4650d8690881f05e42074b87823a2e1a484c5eb0c9d11a658587d08743242423442e585ca0e825f0c76b0fc503b608980ec97b716143e54bd58e921cfa5e9c83d0f112f363b58740978f12ec44985e717321ab425e42cb8596105a210cb470989107620e8421173b068445a819e9713094c49f42f585ea2b3a5a6cbd517112c963358ab8958b09a43264a3188ee22ea4d0c89705ee2a621dcca63077125b63d38a9892130e745854907911a2a740e683e880cf019c1ba46658ffe199425648dd8b6a2612166c2cd1341208614e87b683cb218c60781e4903f171c21747b9945a048451547a98f1a2082217c42f11b210a2322c6690c9517be2f385eb1059117e0bb8ac4887f04440e480748857159448443e792da179a1cec27915d90db633b839c860f0984080423f8146098446742218cd619120e3c1c7173907b62a28c9e83370aa448241739512223454e81cd17c104965c4881f1461046601b888a800f001c447888d024a23a40518118824b2234003862c823309844f5408b977a158201dc2530cb9001e44b86af029617bc22f8b4d0076278c44684a9097212f4401842b087e10dc0038897112217ec4b5814b0076223425d88930f52136c3c28855097a1fd43ff875b14f224ba003c88b049e0304045817702f206cc4718341033200f40b985c707ae1ee4450823f000d00ee44888970d5e052c2f7896b158e1774446819b095212ec25c889304421e542da8be30076222c0608ba11116093c5a6814b08be0f840898be508c605d421481ed047a0f9c450403b9122223444b85fb0bba25ac357814b0bde12ec449822105ee2f8c0cd87950b6a1f6c25c84a9158e2d3422f875b11ba0db42a88abd0a8e241c01d80a50a5e0aec1d688bb08ee049418382af02322c925a6c14b0946134c2134b258236228222fc4cf08be10a22f7c96b0f4e22e42f7408b9116093c0a581a10096022c55f403b894a00ea555c5c50b062c2a46ec14b0bba066c3d185e70bf60f840a58abd014a0dac21b84d70851066e4fa87a303351abe4b5878d104110d63a4873887770f845ed438586620ba41ba412b825604a2045c1290776022a1b6c7a30a221ef417b422195562f320f2cc2515162a4453189d0833710d45a684db085105ce21b843508c605aa027cb25079d00ee44b864307c200ec2fd804f07b222341348177178d013e32183e100761e9c53f88dd02e6052c507888d0972012c027403b82962b1c44684a911c212e4113804b009e18b40ef803a809f052c21f88970bf617bc35785b911ba109c157843709a602641c2836c8077052c21f8bd30d5e1e9c2dc842700760abc0f282208077223c0a5843f0336013c01d85ce97a7052c44b87830c56210421984248d5f1abc23087a70c56109255cc5eb0cb2192a033c07900ce29da4a0cab9159d21c63f589410fcd17be3d3843310e2136c212443f887e10d446e45538aa617ba2b0cbd317110d36130834c8a8f15842a34be5930a11dc5cd4be38e921ce25f0c6e30b090d6e048835a97bf011402186b697bb2fdc60545ef8bde273a5edc09f06d514be3ad852e843f23a410f4a678bf60f6246bc77314cd07e60fb88d703f12f462c28ae0979f22643d847a98fce1ea43f54bcd90421fbc4018426978f06d40bc8ba505552f162c287cc96ef0cc4262860e8e872ddc44b45418e8615025dfcba917792eee605819397a62e245fb417182e2064c0d0499b93362e225dcc53f10652ede339800514d917165708aeb143e2bd42e24bb198162a1a307c37506e20a643074b2196420e820b5c37500f205aa498c6970c3d0c5e449822f0b820c5c14c8310824b0494445458181461d5a092c2690356097c49888a10346049429a8580975f072403087b0975b0a7c1414bab90061fba5d2c0c7013e0402297c4970a5d022e45f888b007a022c0754ba397f2302c1c08c2097431dbc3f14b9d849a06725cdc099117500e602b80bf00712e66156853907852e5e3ca8a458bae29125cac25f020917c642285f09727028c46747e38e921d021cec39d07d21f8c5c8c31f173d0f1e1e38504971f1f643f14a99912e211454c447b88f624ba5c6c2f70bfd2e2e44885d70bee191a428c8510f110fe60a183f895d320dc3c248df8bf6237a2fcc5f915d12d9644885d70c8d088e09c822295d315a455e4acd8bce2b32462c87314c6231256dc69f0c3d0e261c682af182e0e2460c4acd8ff61fc24cdcbb511262ea45de899a925f16bc3a048c5993e32146588c9b118a187a3dec5510f79245634a87ac827f04fc56646739602090c581452f925e14bc33948418296210201ac9150b0214d40cd4033806a00ca2bdc5290af5246e04c88988f43224c23a891b0f412b6629c893495a717bc3de49f18702104240ac8150a81210626d8841084d27a61298646924b2d9449249d196ca)))) (q (q (ReplayFast.packedGroup 6 0xf943078255018228a44478b1102261e543bc42259116197c1fd82251256223c1a6813b0ee5044e088805d096e0fec15285c7132e21ec22c831508ee13841918112858b225c24982ff06d2222c32f85330eb615f416282ff09260da4445865f0a6615f424a8526858b208c4a3865f0bae200416287f1101a15fa293c8970bae1e544008bd30f121fc441b880d102226ba24ac8970c0a197c38785d10a12162431a449386d2222c32f85d70c8d0da617f83690f4e1de4447888712b6100a1b4c2ff18ae223c09d800d044a221c4ad82aa85ff0fec3ba836884ab125427a825505fd0da644b8921111d0d760a58a48864b0cbc192430d80ba2b140824137861a04dc184433d8cbe191a18ec2a90d9e0c2218bc26918a10b3e0ad888e851319ac4844257813e0872112c33d175906c604c8102827b1554431413584ce0e8a090c14f055d038633087588107094c12b400d912e003416c89e28103225c2fb84c6801b00341fd4039912e17dc4228c42801b225c006870b15fd003601c83dd001a183c02e834d04c22e9405181031116197c040813b16b1020606484b700ba04d44458261052a1d6c29987ab18be2e1c09080e1055e04f43b9400d8bae00e43ba8c57059e077c25b853b11e204ec147828918c2222c62d891f001a015402d82af0b820aac1a08083044a02040d883b3092500361ae88970a7600e4167813b051231844458c5b051e1814301877518ae0f7414a87950b86003419f8317122a174a18bc89703be247c445865f052a12dc18e83090c320da418b85270b4a2e4c28b45c38f2a0a5415582b30a2e149c34a89e68a4f12dc18482a90f590d7629d8039112e0b3c09d828918c2222c32f8c590c062824293857d0b121f0a18bc0a1123e0c7418483170b860abc1ae8083017514ee01c8775112e0b3c14a8a0b052a2b0444b82cf0c062824159870f007204ec1ee84b7110e0aac070853b0c692b06560888a9417282c6348039112e0b3c09d83dd096e221c6314c699582222a631cc69055203844bc8c6298d30c2402f805b0556000431a4c6385560acc28b42cf8bae00e409d86470cbe222c4438c6305120b3a631c0390eea318c3238653052a200444b8c43107a1e5463485fe8277076c09d4c698e921f8c3b186bf0fe20a1429f4c678556173c09d4c638e16225a630c887059f0b3c1554c57912e1e543bc40398bae225c4478c6118c600e43ca877898a7197c3234039896e0fac02e8135112e17ec14a82a50072017425b83eb026a225c2fd899718a611dc0608a431621314e445865f0c8d00e63bf888b132e315c23b840d030a314c01c82ab0c7a0f62632c1570681318e44b888f0bf60882630c70b112d317e0ea891898bb09844474a9f912e17ec54f41d383a60aba62dc26918b11d663ac8c5a9543225c2fb8aa094172594505851684af2b2412b4c5b907a1e6a560c75b1581033606681f2989f313c0f94c598cbe192262bc29501c20a24629c74918a5315613084ec988f187c34f8999992611944cc4185830a311a629c309062a1bbc48c4c5182be0c62627c24504820aba626c14f0451312e2e0822891ab07344a0460f80ba0984307413d827a2352326c6670c9929660a88a58838705440e14c4986120c5437786be9727149c2be45f58cae17d4323416181662f9a09ac13502c20c5247bc15108c623da307c3eb1725170e2e1861902c6183a18ec055063a23d2623c18305552b0629988010d6d0b3e02d82ce83ab01741f28ac10dde0c520e7c1cf03aa0aba622c5f70cae191a505c79d1415310e3c289470f05041e08781069883030413080a307c228ca425c6590c8d1bce5d98893109e212c5e48bcb0de62f04378875d14da2c2e58583ce856318dc15882428aef1d6c2bb4c3f8f4e1f9a592c2c707c628645928a04987b1e8c5f54c098eba30222dec23d0b7930ee2f388708c4b199c3124c398ad6188a46dc8970bf6217c46d49df911628144ef4c378036006400e8984986b2f5c21c4c338fa609e453949f18d1627c2618ca730f9e09e43e94bad85aa2eb2617c89317661c0c5c74c2b8eb614a435b4c29974a0aaa60fc893176a0c7c04547d7849e1f5a60ec11301d1134e24c814b09ae10c21e3c09f0f750bfe26983c685830b0417f4c1b8cb2193a60ac09902110e763e8839d05c9304e610841697472e8c20b4995932a19da1dac0c107692aae5548bc082ff1dcc1da413f82fe04fa4f4c9e903e9103605e8aaa87b70f6c206422384c2028c1f08222943f287c5904c0d858e1b8a604cbc1180f2f5c567463f8ac22d3437987d90c7e1f4a602cc87193632cc34b82bf05820bfc2a0867b08ca32b2600cb9f164d2aae04f81088f972b5c56f87cb15552ffe349897890df224c4b587e70f461e9417b888d178e21ba5fec0510b8d2a5e4da8a9697f7028c45d47578ee61d5a593c69d0ac22d343818bb50fb125d64ba812894e72b5c34687d317061a42498c097119d000e65380031951237e2a28c9f08ca32c443c893090bb197c46f482f83d2081453943f7905e0fda18dc31b07ed20c6417883087e70c6c41842c185820fca1edc2c107b510e621c885c95a310e45fe4acf88722fea1ccc39915a10bce1798ad0879f2c9c1e74abb95762b3a01ac03511150d6e1e0835a905b20b44484bd397a6225a110c22111212ae655c8890972f) (q (ReplayFast.packedGroup 6 0x264c4ba4a1389ce07240e288a513fe1cac44c8ca312720a74466871516b91cae4c38b550aae222a218c88d0b021dbc46388968773135c3d8893918e62262141c2eb174102ae63e83b880ff2244273888d099222e400b8001002a077c1bb85db0bba179c04984fb0f0202945098a450e2e1cac03f8c9d0b8e077c5778af1086210bc05582ab050622043d44caf814a284a655cc9d17f6028c6554a2f8e2a28ba264c96b1026139c2644377911a32d400a81df111a32bc3858883174232740518cab09d618ac1bb842f014e171a65acbfb0ede231c657c4d706a132ae3ca84e7148a161405385c681cb01140724ca98a722f1c4794ca793fe148c4cb81750b7612e411a84a305d1063e17082df0b9e063a652c2530cb2262264ec26119392d7e4c389c5055e2d7c5ae8ca389ce16d20c7c2e105be223465180130fa103de445808d031e03ac0df80f70b15044e27d811299470ec444080a1036d288e26288cc8d270aa43498a2281a310b406881a097731b345dc4b358b6a08a44cb8b34815f04cc01580ae86270c4c0238308993b028c55b46b382961aca64cc78d16e51ace25286b2992f1d6444b45f59122175c2fa49238b9e248a59cc1bf00622ce2188c893062222f41894c439886225a64ac2930b19172626b828b0b912b6e6568ce515b53246145846e86a702241a941dd811207740fa4c8f877e0edc55f4c8d877e0edc4aa46ad852210ba135c6ad092e1a9c135422d845a05d2564c14b09ae2b245844c7b845e31ea269c3fb055e171c14884d2991717dc421879681a3283c0684c8985b2224a641c055098504a644885e707b209a43414127825204ac09385c69903086c43685c694cf17ec629493594ce224229ec3e500ba01ca294c9350a5214f20c8c1570555063e0c8818f01c914161fd89550a0113d627a8504989f05ec1fd84990a022e742308c4e821f043c4364c7f8782021c1a841f7811e07da63dc08f03e5245e48b86ba98f3179c49a4c77851610a25f0c70117c104862c581bf00aa0482493c2a908a111e63ca8478806306fc018831885931dbc16445098a12249c1ec4199849e052c3eb88e3033125164a287ea862f0c5c63ac8e3037131ce0478c7186fe0d524b8c971112d23ee44984bb00ba23ec5794b0787de0f7439b47fd8f1a1ff24e5c8970e2a25c654f894313ed248e3bc888e8f571e9c3ca89ca8657224c1ee832a8afb175c4b8434981460d2223cc81312450f262be84790f56024c1e4835093e70fbc1f0873a939f09a4130889113e60f624e5cb07089d239613382e8817302e40f980cf016a2392249cc930a8a327c2494995986226543e947cb8c02273a276c4ed037e00c44ce42ff85fe0aba277c2a513950a3e157828f09dd0e861d087ca98df26bc5904c6d87de1da41b84c6b93f6074a52cc2af0b8e2962281c7690a05308e6118a8491df17dc4774c4d845a3132024c049005a040a05cc0b101722392634c0450d7518d638582910c6927a653282ab00ae042a136c88d055e226405a8a4a829b053413689e898cf22340bd84b1137e1a0c631c88d11320abc0a88a4a8453056c130822898c322640df4c5f80be1b6a62bc95918a3176c2ee84fa8a9b128415684fb0a991dfe385877e989f222c0e2889908ee311e04680ea926321844478261126129260bd8a48982b179c4254bd3821e30525e6c08701d527260e281c911320a744e44bad8ec21cea5cdc26904b52e4e44885f70cb228d25c3c8910ca2199c3254b83911e19ac30e4b599116093c01e86fe8b93052c2e448fb91f60c2a1e9c3d30afd25164a287e896ab01fc038837094ab045439d888b011a2952591c69b111a2a7455288d492fb2b7c2fe8afb12f92bfe00f8019013213141b84559911615643a684848d33224c3b486990db52b1612981df0c8d2b0e19982a30f6d2b061bf8099021e02ea549c499029622640bd8b9c949312644564a4589ce0dda517c3411445282e40188010341279e44982a507ba2bcc04f896880f30f741528078899f133c62749d3933a292a4e4c16b0b6526be1f1869b154a2504570868907420b92203c2a3080e296a30fccb10d2e187a48fc5e71255245644b870b0f050ed61e083b492131ab43d5469183922e721cec68d07390d760878b9a860f2bb4348409d813a0c1a042c5cf0fa202141ae48df85562204591487b943226f4396482387f6171c4b947d18806319a318c6310c5d1f0e5cf8c2e87930f244e947ad912e13ec3c141d98bd6227a0e9caaf156222340ec81d28b2b02942ca81008f13196426b808f04a62a4a3bcc8970bf628ba3acc5fb0f1507e60ef85f703f11b3e19b83310e7117b644b87150bd9155e3a8871517990c3602e830d0aae27ca31ac33706f623022e9c4c51181174612789c88b87072402a858a8b4b13144528b548b0b243c2d9457f8946264a29dc80309322ca208fc5c712aa014412f811f0209149e4458091049e2b0a24aca05111628644de8a728927324c6438c9b1966311a1b4cc9311bd0b961f1869b154a250437185850f962b5c34682e517061f421a6cc93190e326c659881b07b62054191c9990d3d003600682d913c6225a18ac32505360c2a17fc5c705361162162c14908c610a212ac3eb0655089617b8a448227145c275400d801a225c3858434801b175c162805d001a089444b82c51486) (ReplayFast.packedGroup 6 0x17742ed8595138a23043a9829517be1f5a2cac4db0f5916062eb888d00320074549457f828e07145ce4563912e282454c450982f626b2195cc89065507de26b81f6858b2c4c47882c4890b191c325888d04d201740be831888bf160c4bb888e873b21bc448439987322abc1798a1d1512239c55842e5912e0dd446684e90eb2223a111c223111d0486090888c83b319ac0ec4271873a0b920a6c271029911262fd8aac886724644d544318bce2e62202c563135d10060c288de87a7158c63743c3923e22421dccc5311210e960d38c78854f0a9c318437798aa22321acc5c31119095612a889286933114448433d867a224218ec70117d90b4e62c88908563212c448428d912e1e5c49e8782850714244484229811a2b020d4c25907a5063e38f87ca82df09a42ca40e19016038209dc405027505a61f7831c82ab24ac448413385b6256a097c63b0561016616e8058822f20fc33240dd8e0e17e203fc01d0032074a01ac8910bee1964323402b851a0dec1ab40298e3e2532013c4e7111a063c03f8027076232741d28bfb04c2028c080805d112e224402f8581075200ac04a8029006a009c44683b1074a0984051810100ba017c1d483490d320dac224403582b6171c48782b5006a25ac228829d0b8100d63d3889308021fbc2ed85dd0bce13ec34986a3105d00a664e8bfb04c2028c080805d112600a402f8581006a0d2434c81390b8100d606e809508be0174449805f0146328c0ad85c7055e22644a789630b66115415d8239028e0aac154896b097206d43cf84750db6024c24b873118da045c0b788a109462e7401a402b814608a2014c0a308f2175c2be87c90f4e25ac2738b34804f225c448818f004e1e54086812b025e0b5416d8029055600ac03f8158825f224c3b7881316521f9c3cc87ff0bba13ec33c8b2d0aea145c4458745119203dc4f6412b8ee22044004410d901a2522014c07f076200a207bc8a7177100d62428253006900ae0c780270f2a01fc44683b102ee2b1c3f38813112625a4014c0a1036d009e01388910bbe2234273815b004e0ec403f802b112e2244014888d09ce056c01383b107520ebc03f802b112e224455a88930ede231c1d2839b0f4e1e8c3d2817701ee1e8c15a87bf05ee222c29c8c7881ef0aac09789630266118c25c8155145e145c59686471116094c5af857f02563202014cb7f026605dc15580a105a622a4110821c804f225c013802900fe22341d880f700021c740ad84e7156a056444982ab0ede1efc14140f7911a056c27380f70e921c2c2ba8ab5112503de446815b09ce0ddc1d8888d00fe2244013805f005203dc1d4839b074a2d440d484fb0ede0a0c44683b100fe2244013805f005203dc5a8810d0bae17d4207897a821b01fc1d8888d004e224402f802901ee2d4403f83b10f7e009c014888d02b6139c1d2839b075205645098987121e0aac651894f025e04344b1844f08c6107425c898502d20d621bbcab511250a0e596888a835322340ad87a50bb62dfc4548a13037d04ce0978133089d05a612c8a3e81ef056c27381a9034e07a463c888b156a0564449876f0f7e0aac487812f02aa113a013c07f076222441d2816901ee009c44b82830ede000438e8b2d11161efc0ac82aa85070a0c2ee8ad90a7218e41e14283875e01fc446889107520e6c1d2816901ee009c44b82830ede231c5a883b9097212a45098b7f0ade176c2f3825d1196056427d82b504a60aac464857f021a0dda1dcc88d07520e9444b8b51073605a43b788c702b6284c0de437785d20d62141c88d1122056c3d1828312ca175c4008b51097a22a418c42838f1a22343d387750f4a1e8c448876f118e139c0ac87170b1615bc0aa8b5105ee13ec46582b5165a094c155888b186e26420aac1a7195103de1d483a5111a22440b4876f0736225c46380f70f4e1e343d187a50eea05540d3853911e61c5c5e3858a82ab05a43b788c716a210c207bc07f111a0ec444883a9074a063c0b4876f0506225c463815b09ce0e6c2be80f7111a0ec444883a9074a05a4141889709ce0e6c0aa876f118e139c44683770866284a1bbc88d114a056c2738377053a226404d83710aae16fa1bbc4e7121611420aac58b08660dda07bc3b90392071445280f70ede231c0d58a130bf62da42da861881ef2674227809b025e0dc42ab888b01ee1efc0aa43b9911a162c4b588b907711c5e65184e702b6253c44c81c90e56329a0aac155055510ce220843305a616120b4c88d02b6139c44982a509760c2c0de816917ea2262141c3a507360ea416d88930ede0a0c46388968507224c3b782b31122225c218860309f60a0a218c897111a284c1bbc56f04d2232c49b8b8885072cb4486407f831e22341d2839b07520ec40ef807f056600ac01382db005216041bb888d1122224c40987990506225c26b879508f224e463988b9179d0dde1bb8893111a160421881df1426225a1bbc56f04d2232c49b8253127d01fe44b818f0b9e04bc09982d5112604341d2839b07520ec44ba807f111a224c00b8001002a077c65584e711220ddc51785e701261c5c657878092eb173c0c7888d025e04cc16a889309921ea40868017002a0e941d483b10fce1fac3ca8803194616e4273815b12c6113c65584b911260e941cd83af076228bc562876f0aea2cb453a888b1902))) (q (ReplayFast.packedGroup 6 0x24ee63e88651516257405548eb8ea224ea1eac65717150c5e19d8be2860f222c1ea80e8813b0f9404e4303860625ac44681b911c623aa079c88d04d2057c18b40f198660c1a04ec05d013902de07980f1016e11da5e5c57f08ed2f1e1bd8a56978317242e882aa976f1aec35c82951481156e028855a80570cc40154b998bae0d225c8c88d0976056c312826100ba31d25c4cc0305dd2e1644580c317992d3644b82f7098d1c1e383888a950707344464125983e04942b047d9911a2afc0bd8a4a8f7b15845a68b670fb117a603f85e9176d1896446805d097628f2300c4bb064d0036006888c8b1b22442eb8a8289eb18043de439381121632153c88f054e1894285438f87260e3c55f44d589aa09441df84f496ef1aac36e48d7802a004c46b4b7582f6008c00f801b0962318a541ca831121251e44b8081128e2db25b4c2df0b89054e0a9846308a52d7e0ac82aa95372a6c4e6451190c214443c547f1901a1fd43f8463787c203041ae4375898a0abc14e8374846718dc119888e96b725ac258887096ab225c3828aa085a30b44155431998ea0c625a8cbb5112618bc4278b910eb9187e531861e967313ec28a432791260f741934b35822200f40774b2d852a1ada592c8611871095e274886104ad2ba642a8ae896271e343f44b0f91260f9450b4afb866e0dec46642d791260a7c16b830895f325f402741198cb2046252fc17b14bd1e6e0f481a70f3528a6230846308ee0f840858a2917f929ae0138a6a942b1dbc50a4a3f8ea2167a476c3ef0ede233a178c29505e1213651f888c908f23b448246e98bce1f9a331c6550cc6228a22cc16b08b11b8e1f787368c5f211c4268b671781161e1f186e2854f1bac37482a70b0e18ba51ec88d02b628f22e9c023003a174a579caa512811e7e043879e91db13a419b88ec933b00c44ce81be95b328642ae8a0495ab2be45874ac5862605aa05dc11b072202ea560c7b9176d2ac64498bb30e06022a557c6670c9d288e1988a22955b179c37844ad8cc612b253ac5fb0f2d296e40987ee94b31fec3f846698ca219a2522c4e90f2d28fe0a781c5114128be2d6854c819f0f5c15e4041808207240ce40cb8196033c0d049b9906a26e250bc89305422bca029c0530615284e446805d136322340ab84bb063107ee3b4857080fb01f459c81fa8ff31e9c23e8b748f37179c4d847558ff2198c3aa883b0f3527c64498bb505c6213a4f0c05f12d60c6249dc73b12761ce24ebc7fb12892046408889691d725ac47549b190261f9a4d7c3dd16ed26b62748ad490d7129443549ab98ae1bc2435c8ad114a1314020893e8f3b1e7434a886a933f01445ad486f900221ba4c9c4fb148d00b644681c9127e00b42b749918bba2b62146c6cd0519159e38d856692f71e9417b850f0acd25de26d828c92eb31f4531495b911a0724641494d866224e24a4c4db12fd16a62d482f68cd319a4327493d84d21f12495c143142d0da65488a8508360da2491cb1d166523d64b5881311e9164644885d70b21247e0468c708c7f158431f8bca82e72c940b9461f993e21d430f491787222afa488ca9d07322c8c5728b630bfa2b84490817289db22340ad84b1080e026c0c284ec91e316ec3e588e78042160246fc0c10e6d23262da82ae8993223415184c8917f055c22a48a1911a06fc45e81c090df175c4a240b7816e06e2281c503112520463c6881090d30a741bd836e90971dbc596482f878227fa40cc70117a900ce17080329023210c146480b878216023e5c5bb0cc91f2626d8a9e8f7f0bdc44b47ad87f612c44cb85b514b211dc3c0c05102151dee0d282ae8ecb13a426c475989b20a744d844b585c226d2253c4a7096a2282398c77d0bb11bb644983eb054a2bca29bc8930dda14da395cac712d60d62392c88d02f2098402b87648e2f0fec4cf4707818222fa378c79510261f9a10fc33118e5087610f821c8d7b07a40d386ad8f2a204c4eb46a383be1e2a31fc5610c7e1bc45e44699950a0e04610469384d20a0a33cc1df0bee17d22eac5d5122119d644b878d0ce9199615785c70d5918ee563893f114a2232178c53505e21af231cc76d022918c617b857c8c3317dc32c88ca8bf31e8c17b853907490fe648783f88013206400445df8ede231a2e1c05f12ad16fe24c85ba8b03222c23b8c47055d06ee27b81ba8807153c55340098ef600221d1c88d096227821d0c9170d7d0d9e0ad8030866713ac0f0c4fb112d06ee1ef83a2810b02140ef85f50bee225a042c88d0b7e0cdc4d48897010a17b443083670bbe223a042c5bf066e26a427487e511920cd419883330b02175c54e8399001622340e68a89143a2a944a08ae510522b1c2e180370086100c1558b9f02ae2e145238a0507c605cc5708afb0e4a20c404285c3111a16fc1988337112e26a419a8333006e0aac0ab8403158e2e143f284e918ae224c4918ab4810b28644de868907420f3c3ae8085124616d2042c9bd06620cdc5238a0509320cd419982ab08062e146018ce5185a15fc1c08bef039a2a241578229162e2c845d381bb17862b3c4238c0f0aaa21a46128a9109c6078456b808514e6248c3398aeb164e324c55a82ef08ca21cc4498bb3150a124c38189f08beb093c4bd45df87f6296a2e1c5d7158e12643eb45bf8bae223456384990afe160426287e50fbe) (q (ReplayFast.packedGroup 6 0x2bac5028c310f9e2ea40928b89150a32dc249469d973e300434e8ad0969f2fbc1c08b4e90931d3c42448ef8f1a13ec4774b9b911605845cd8580997b22a465787e69933149c5cf47138e26326265dc22b0c9d182e30586e4996f10443f685270f8532d65e88a9d0e590ed616c83b491df1fcc2ba87450e66144c4774b9b97362d1a657c05f12d60c62300c601112532ae27d87388b47225c3ca83bf0d7a158a2d0c8970b4616843cb4ca986b2288a653c8970bee305432c864a9933152c1564c898f7a2fda552caa518712bb60be82828e4f2bb4393888e95f32be413c8b0a95f32f4457c4c758be6176c60d4c1580f617dc44b409d8ee60274155411d986204722ecc2d90bb12fd614a829307412de62b08ad096cf175c40087ea969b029c2914a0991ee0bfa49ccaab13b91fde5d383968e4f2f4463a470997a22f6a2f8c17d0c8d04763598c0081670cc449c83e10d0602cc08e82ae8b2f139c5fa459382b612ec18c455995020b8a1dbc17d02f61bc21cdc70b0be10e5e57d8b6686432c5c2c141b1912e282401c416f94762e1208ecb850361020640787f70fd501ee03d874d00be0edc040833707361ce41f783ad02de0c845a6408180f602042cb859306420e5a040cc8b00f61d34134865900be27cc44b894716da020446384e90e4e1e9c08e89c90add0efe4098798876f08ac158439b866e1d021cbc74d0e821c2460a411d84d20264467859b023a156203dc07b066e0cc4523407b80f632641cd8397112e234c376439780f632641df83b7072e32245bc4c99912e01ec3af85a7147e179c1584b79838a07245bc8b32991309a402f8c890add24ae362873a80f7135c3a8865900f624ac49c88989257322c134805f0add162644b87871255071e0e3825905d101ee1bf8355012609a402f891f00e201ec553858913e6040a645c17d0561322656382b091f7224c15283eb11f5320e0b78ab88ab7007400d84770182156a640c88d007a007400d8019130a226c0bd817d10061fa263cc75109f615d2469c71511a5122e3d38ac709161f9a23ec7a708fa200c3f44acf90061faa419c70b1065277660389dd159d31d657a85838b062cf230fcc931552303c1c08865184a2a2c548861e89db2b5c629421d89da0872638c4990afd31be258871696fb1e1462184e90f592cee1e0875316f92afe1d68c2c8bc3224c25785e09463176c3f444038cb2100a03ac1c900aa01d24f2cba715c924360bd81a492070f8451841b7813e06da469c75113c9221e5d4869c81af0cd459d40cd81ae0332310c8d3112d116e258845a893b222c486888681e7188c0798620844f05ec24e822685c70b8c4814719912e1c644fb4655986a25d421c46458caa19121c8cabf191e0e441aa4b3f854a139c1f58b3e96cf301c567897596ce2ef247ec97513a10c3e18788fd061531b61f287d498b31c845f74b8180c22e02443c887055531564b5888d04c2056c0288318961f270c3e540178c0a0ee200ac893002e00544b48b0e8f0304443c049eb911e028c31688e913d52aee0ef826907b10f8e1f18abb153a161a147c5b7051d0c6618c888c83a71f4c0e98bc498a72f6c59e8ae3189f160c5e748958782225261cc1cd12810a661ee801d0532288a5fec7630e8a1d023cbc6cd0a7e1e5a0a1c1cd1789020e44a84d70516020c0a180c2946f098451b4acb89ae2b2a5f1c1c9038a26ba410c33113890e1e449877d0dd90e0e44c882111320e0c1c38abe83a322340e88a4a8bc30a941f585e097b3013c5a845e191261df42f082aa97af161c5e24bcf95d62f125e1c5330ea21ae25ccc3ef07c21cda5c2c33113fe24e403d82ae95f3223c576858315ea2c2a163c2c715762a746064a8395062f42412c82515f12c863e68ae110522fb461c4b0d989e222a1e5cc1f07952b3e5ec8ace95a32f64568443997b210e2554cbd715a118be554862e95f72aa45e1475d8eba18ba572c75d17850f3e58683ce95c72c34590439987322b8a005c39900150bce1798ae295c30bcc57247cd85e6002a320c6410f991e4e3208ae087c70f8c3c9469b87c61a6a163c2c70f251f1e3e3888c89db0284276463b8bae18ea288c8e111260c9c0ab8968880b00545c243f98a22225a009c01307f109c62028270938712644e14a5f94be2232574cae9112d297638a8afa9257322c44b41db83b624aa087c10f111521264248a5c96f7326444b4b75979e225a31fc1770c7d0f561ea8890862f031c18b49299732224246bc929112d0cfe19f88d689eb1c4427a46a396ea2232019c0c900650e963d386a283d307a41d242eb8e920bac2ba4b23962e0f8c34d82f316462f8c18d804f16f62ff2623ca19137a1a22488cb17153a0e641f18b2317c60c6c0278bfd16f62a741cc8b2317c62c5c4888c3896f72a744468a19137a2dea614c7450e7505ce54e839905ea2f8c58b831b009e30a40b98bfc988b0f8411f412d8e3604b257cc82915f130e6027831a95f32be418d4c3390021fa2614cae50bf9307e163869a97fb2b945708b628df31e3437c4bfb8f46179a5fac15b15692fb64478aeb04f22b525f1c00b15ca20a25eac50f13ed2f3e3ca8778979b28644de83ca9717269406147c787c21a0c028817702f230a2346c2530c8d18fe0ab87c681e31a34078412597662ef4449863f024a2e7a4aec04308dd) (ReplayFast.packedGroup 6 0x58629c82f70fcd042e05585990e6d02ae0f8886f015617dc085807b0cb232ec63a84fa821707c4055805f1116042c16880b68217222c0f880ab0e3a1c7c2f386f11126183c447827914322a2416381cd13be2f445758af5137a28143858a9d0f9e11a46168b6f18fa0e046018bb517de307c5708b6316162aac3e6882907ee2d442aa8863151632e458b8c3119ca276205bcc45111e0e6c19b87950fce25ac4a2880310be17dc5778bc716de0f4c1f080c117a622645d288cf0216058423b80b71436051c145842485a3176c2ee84fa84f71c7438f85e70d2508fe32182d0846326b45994217968e1abc63141f1847e0f842fb80ab0e3a1c7c2f383771116017c1e988cf014a0304085870b081e2d1c622888f07820cdc5a2873316de11ec3d3882705ee085c0f884a51006269c25e827b046210fa0f8c5c711160f0406088f103e2140223dc3e10dd232bc0a88b8509b6248a21fc62901e50f4e13483d8847f17dc055871d0e3e179c1bb823f0cae2d921bbc07b183508fe50c8c1f15120b1c57081cd01561c2c1c0871d0e3e179c5f78c2d1972300c4458a0513be26f45e88b6319ca2dbc63e8465162e2c8c0278a9d07a618bc2aa8863151627445318a91184a303c64c87f6815717dc055807b0cb2150a055c23f01562d6c445423f81561e5411f86f11126329c445860f0ef2223a11fcca7111617742ed80ab0f2a017c11f80ab0f2a1de211fc88f0c1e08fc44983ef14b628bc358873e81571a2405585f700f619642a142e78f1a2dca119cb8708f502ae44585f704660b9c1f08331168a10fc055888b01820f842fb8376815708cc445805f0bee0b9c0558331087e0f845a288990ade097c13382690182096c5f289570afe12a40cb82e9012227ba271c57f10061fe425e8996887f0a444df89490ba50dde0be817900be227c2078269168e0404157809f02a2286c4878caf051621c424185b885cf1b8c616823307022fbc2328a19183e2a241638ae1111626f4502879316c61f34414805f1972300c11f888f15d609e457a8b0b07ee2c5c50f8ba90c5e2bec32a839710c6303c6128a9109c633945bd88fc8467222c4f188f700be06cc36240ab815617dc03d86590a8508ae0be83d8842b2c0c1198b00841b008c01082e28417082c1068af68427084c10a8af6815f006400d82e2815708ac4458b5b11ba017c445822b188a223c1f080c10bee0ddc055817902ee0d040d981a9078226ec21f805f111603042fb80af09d227d426c87a70eb2286c576828b04d228a421740af80be222c0be817702f20d041f080c111ca02bc04f8ba515761e7a055ca0511161a6c5e688d51512277c0e6805f04563114575888f04f22b8456a89bd14321e4c57a8af919720ddc055888b0456030402f83e117a617dc422897f12da16d444c893b0d8902ae1f0888b01820cc44dd838117de017c6228aeb140a1a6c5e688d515c22b543e6882907ee26f450c8a890f262bd40e68bd3111e300c63e8a9d0f9e11a4317855510c60b9c5cf8ba70fee303c61283f1162e30c46008b89082e33940554b5b8f2a017c6228779111d23e64b58baa871709a41c548e581821d6450d8963158628a422e825f11c906ce06085f7108a25b44bf85b50eb2286c4b18a29036606bc4b7475987c2030404f8ba5120606cc4cb443f86f61d644a642e7894a010c173857f087e0b0c47c8b3293c315fc4cb896b159d23de44e888a8d8b017c06083e117a617dc422897f12da16d444c856f04d2096c47b874900be2f4c44c88c704b61b1449f8be5008a269c2bf48f797ca23dc449493b9116129402187b0845708ac2cc8736845708ac344c5f70cae2d92115c88b045627844f1838117de281434d888b179a235457089bd14322a243c98b6313be073467287cd105230b46018cb906ee2a743448af907ee2c5c49d49e18de22dd44f0422b9116017c11585db13c62d6c5ba888f047e183c1f788930e7a28bc14a898e96b70ddc4458a050d362f3446a8ae1137a2864544879316c61f3441489df039a2a743448af907ee278c1c08bef19ca30b46018cb9162e24ee0e68a89140a222c1e9862f0aaa24ec3fb889d173d2786449860f111d23762fb865716c90dde1bb817b112e0ddc0be8b6e82bb1e141fd84e902b91b5e4c38716876b1c0c6034377876a056c36b805f06ed1b5e44b85f716f61c7438f8c3b0bce24f44f043b5876a223c44b85f70cd62dec38e871f0bce1f12249c3fb130e23721dac88f09261b5c44588970b121b64198888b076a1ea236bc493111e222c36b85899396225c2c482a507d6210c2fb8b7b0f1a1c7438f8b1d0bce24145b7809f00b20e1c0ab8a9a8daf124c44b86d70b5a1b6444b8b7b0f1a1c742f38a58832310340c84811912e17dc40844938926223c4e5833111160f041f08897018217dc02f8b7b0cea1c7438f84e90bce26fc5ad8b9a8887110c5994b9b92ae2e6a2c4c89710be16225d4cba70a4e2e7a249cbb3140a1a6c4458bcd11aa2b845f68b17009e26f450c8897111e073465a8a1f15562c8c31789cb180630b4449884311b62b745f783810aaa2a744318703180e303c6128a9108360e046018bb3140a1a6c4458bcd11aa2b845f6804f15562fbc6038c0f184a2a4464981cd112e17dc672846510e60494544865716c904961c08bef1806222c4de8a19111e))))) (q (q (q (ReplayFast.packedGroup 6 0x209c5c1862304e60d8c2e6846b0d6619c41d082770f41042e2328c7d1766224c65c810a82e7223c449806300820e045448a1d14320b1c5708bed0f1a119463e87a30f4a1e9c0e68659176617dc65c8c03162e05cc55c86470786013c54e82690bba05f43ed854f181a2f4450f862f155633940f28bef076a15546078863184a0fc44e88a63152230b419883e109f62d2c2a484fd168a1eec30b88a506f613642b780510b8e0abc21782bb092e2fd20f2c6590bee2ae41e186270e22185c5504041911e018c449807b0bee07a4020866b162a176c63c404183ce0e046018bef1766224c0208703111e09e45758a89143a1f344158b9f05ea2b845f68831109e15544318a9d039a018c50c8c0d17a22bd45858b53180e303c6128bb318062c5c50f8ba7177a158417781ee8083223c03180410cd62ae2085c62f15560ed42aa81e48083224c03181e70702300c5f78a89143a28641638ae117da2c5c0278b21039a2a746068bd1143e18bc2aa886317662aac1da8c0f184a085c2fb810b191601020f7c417083617dc0f78c510561010614984a507c20cc44358041115a08c437b42178bee30b41588a910bb6177420d84fb03df119465c8ce516e623f20f3c88f0bee2114419885b10aa224c031894b1126223c08b85f70e1608ca085c1ef03ce0cfc31f823e80c7223c0858063140a1a6c54483e315c22fb40e6821707022fbc447810b1766224c6018b171642013c54e858717a2287c3178aab076a15546078863184a23dc5cf8703174e2ef42b082ef19ca105c20d84650bee32e44e88a63044231f42ee85db0bee0c2442488a711dd0c2662b8220857f1c4421542178216223c0d9c5f707a60882085c88f04f22bac502869b0f9a20ac4458c931766224c65c8c0314322f344de8c3915c22fb40858b9f0e0620c442781b317de0e042aa886307aa2a2410b81cd02fa1e4c58b8b6f009e287c63e8b53174e0ed42328bbd181e158461282ef07e2105c4398a63193e32c434b82bf0582150433d8999190a102c3f687c3153a30c210bc1b30702300c5d9888f04f22bac502869b0f9a20ac4458bcd143230e45708bed02162e7c41888930e06213c5f7855510c626f4544879315ea2c2c5a98c07181e309458b8a1f174e2ef42b082ef082e106c0e68c9319721194439821718fa298c64f8cb10d2e0afc16085410cf62664642840b0fda1f0c54e8c3085f717dc421878d0d5e2c743428374842f222c17d80c107c20d7419885f710861e3458e89bf049e085a17dc1b30702300c5d9888f04f22bac502869b0f9a20ac4458bcd143230e45708bed02162e7c41888930e06213c5f7855510c626f4544879315ea2c2c5a98c07181e30946168a9108360734649846510e60e045f788930e062e7c5d98aeb111e32e46018b17143e2e9c5de856105de2a142a28c9f180a10443f687c3153a30c20d9c88b05f6278c385818f81820f841ae88450bee25fc4b681b30b6a01440c742fb87aa223c44589e301820f841ae8845112601ec2fb870b12fe25b42da81b50b8e0abc2d982bb0afe265c154880312d625e45f584750a96125a0dac0c10bee30dc3c0825304d2192a0c7c1b5132e0aba085c3d5113a222a055c6510c9901ee2fb80ab00f6196432540db86620f84599408b8116187a055c0ab0bae0d22055c0db0f2a042c44580ab00be17dc0c7843f11260f7417d817d02ee1a343f3896b0956009c47a8309053e286c061808714a232f40a7882e8957076444742fb821610fc449888b031e036c3ca805f0bee0364085818f0156036c2fb888f0f2a217c44583c10662261c5778bc70b3226142bf89c3111e176c2ee84fb16e903661e08331130e0364129807508f6053c0e2865c81b30cc41e08987186e132423d4075916a096412683dd06620d6425f84ab05d227bc46680d905f601d2264c14f038a15fc47c81bc88f70a64157443f81b61e54055853910261e64594810d0ffe03de00487950bee13ec2ba874501ed063e06d85f7128d036e06d85d70691036e085888b015617dc21f8331031e165c44985390b8602ac0c78597112614e4273888b087e042c1e08331130e017c2fb817d01b61e9c17b8ca3056a22642b7826904b630dc4c2893f0b8e05d401b896303fe2d7a06dc17d031e10fc085888b049e139c44583c10662261c02f8c3701b6171c043847b0992261414e8ca30b0a106420986a08b871a342e186690f4e0bdc15a8a1b0516009c457466982b632f22e1c3c10662261c2e187a7194627844c245d391160f04321895c831f02ac2fb888f044202ac447888b021610fc1e0833100be17dc2ed817d0bba16642dc82f701b6024c0c744719116190c02184711435170e1e08331130e30dc2e387e9100615fc4c289c5105e0a744d680870b0a16cc01b84191135036e61b83c1066227fc29181c5028e15fc4ab81750ade05c425184b901b516e62ca847a8b33094c2ce447b986e261c5e389c51132051c23d89568aa70a7423084508993170c0e2814708f7282c4e0443f821602ac02f870b08f617dc055805f021610fc110447b911e009c5d08600887f1c2c1e9888f004e2e8430043d38bba1c2c2a989a086ef0ff426441f18bee19a20b0c7631851042e055805f0bee042c38e871f0bce05842fb80ab02161c7438f85e70441058644788a902b632bc0b085931125) (q (ReplayFast.packedGroup 6 0x258a023c5c7024e255402380ce806b2a2450e87cd140a0f8c5708829111607344498035173e02dc1c080410bee300c61682c918ae256459d8bef16de1a3419b89870186139c0ad855319461e9c5bf40c3808607642fe8b171062013c54e85870e4e3394085404389c6261201ac0350bae0d2201ac5f702e603fc06180350085030e02085f7006a030a021c3bd1116010c34680c1144d030e445868d018a238c3218b710186063a062c88b0d1a010c0f280c5033a05dc2e941e59116010c238893e831f226447184e702b6063c2a9419d894a06720dfc7e10db506be273836f014216120c7c33109ce22640d68ca310d20ffc05082cd121d05fe2a98c6081ff01ec02080b70bb61774273815b11261dbc27d874116ee1aac3a5896b01fe23ca0b9c17f016e224c62b817282ff227444541738bee0ac205bc0b70bee195c5b240b782e6010405b86590bee191c19880a307c21eec45284e715ce09840ad817d0ade06fc02884b90952110421b80db028e05d411a82e909a2128c357842c82e702dc2fb81730e3a1c7c2f382b082e7291c05b410784c2222c3c080a3055e28cc0b98229046e08ec1f683cc816f222c02084e7016e0cc41168c40816f149c0838b6f0702300c05b8bef1432307c3e68a89058e2b8441481cd13be2f445b18b9f106228144458041185a2a7458b8c47009e160c672810a820f222c02080a304c2139c0be817f06620f842ad80c115ce310408387bb0d0a0bec1be84b9095211042dd84a317d105fe44985270e062e7c05b8bb30702300c5f78a19183e1f3454482c715c220a40e689df17a22d8c418884f0aaa218c4458a05153a311c57c8b53180e303c6128c2d008232e41908ba7177a15841778ce506d105ce44587810b0102de385888b008202dc4f140ff9216249a05bc0c104c228a405183e11402139c0ad896d031e328c4a784551796240c25c84a302ea08e45f4404187aa0102059c3ff117d01e603c84c2811725a40bf4079991e02ca020c0790082223c05b83dd0bee322c04587a3134a017432c85f70c960f0c31e80290ee6320a045c3310bee322c15885db0bba022c27d8286816f01e42fb82b10bb617744c9408b897601741f58b45137e22645c94079911e01e43ca85f7021a022c09582210b3a2e1c2ed85dd0cb613ec5dc87450ec61d02045c88f00f2222c020808b00ba2dd416880b68117223c03c8795021a03fc58b808b00c62dd2045c88f00f20e6c1c08c0317de2a2450e8a0507c62b845f6804f164207343ca888b00822a742c38bd1143e18bc2aa8863176a2aac4ee8c0f184a30b4548841b054a12ec2fb885f15e22bbc5e38aeb1432017447d83eb137a2d145cf8c3113360bbc542854502e610443f68b8f015e084c1058c630c5205f407989d701162c3a0b9ccb919ca249207fc7950bee04ac110859d170e05842ed85dd0cb613ec5dc408b814a11141b54079911e01e4335808b111605cc1e08331008204cc25d85f7134a261c07f85f7008201e4447888b01160cc41ee82a5044216742ed85dd02fa094c27d8c37050e0b942628151156901e60b9838118062a2450e8a0507c62c5c590807915c22fb40278b5117de1554431808b176a222c0e68041111e277c37688fb17a22e7c50f8b53174e27745de8c0f184a3394060805d07ba32e46018465035e13a427084dd0cea31f41f889d114c6105c17783af0ac206a453e832d172905ce44781b30116222c020805d07ba03045e981e4811701e45da8a89143a28141f18ae117da2c5c02788fb173e2d4c5908b51185a073444785f71972300c2328173044216742ed85dd153a194432d89e302c213ec2c38bef05ce1cdc5e8855518fa1dc450f8ce50d6a2e9c37e808a82e701e45da8a89143a28141f18ae117da2c5c02788fb173e2d4c020888b137a2c845a88c2d039a223c6018a19196a287c5d3865513c62fbc1c089dd10c6303c6128a910836119465c8ce50b1223f208ec3370f0503fe3d381e7132e076412d82b5130a0aac23088be80f301040b989a5111604cc25d888f0bee0174060811d0cd601e43d381e7132e076412d82b508420aac55180ff136101e64478041111605cc03c811d0cd601741e083310bee08842ed85dd02fa096c2dc411d911e0104445817300f22fbc67289bd070211945448a1d140a0f8c5708bed162e013c59081cd15d632e46018a19035e32d42748a1f0cea18bc5d48c7d0aaa0e5c4318c0f184a0fc44e88a63082e0bbc0f787a7153a04720f7c5f7163a0a1c38f871d0bce1834323407983de0afc0f3807883df0cc41ee8b4503c905ce1c084651512287450283e315c22fb458b804f1642073444785f71972300c616830902e6277c5f78bd1143e18bc5d48555072e218c6078c251522106c67289d114c631f45bd8c5116dd079e3d185ee80f30cc40998845054a12ec2fb8b1d15322ad41dd80790e1e05440ab89690b0a243c2f382ff152e108c3468c80835f01741ee80c117a60cc409982a509762ad41dd815102ae25a42c2890f05fe2e0454b84231452272420f81af033d079642282a5097617dc38584c712da25fc0c787ab036a0bfa0b9c70b08690106447804111262dd4031c7950de21e6c2ed84fa80830104447858d00c5010603186591126223c2fb80410f4e1e943c687a302e619ac58a84490fc21f6c27a8ad30aca) (ReplayFast.packedGroup 6 0x179a023c5f70cb2150c13482b1001205ec258804713fa177427d82870d06036a014c89707aa222c44b85f70cb2150c60a81e90052223c05188970bee222c3a880c30a9e0ac406288970bee02dc44580290186153c25084b3111e19642a18c150942222c4498751163617dc15886590a86011c40981170b2a179c27d854d066601343ce86eb0d4a24bc13a83c8818b169c2f340c3911600a444786590ea215ec2788aa7163614d40048499112e17dc32c854304d20ac40bd858f014627cc4cf85a506e213a402384fb135100a644580290a9e222c44b85f70562177444b85f71116145402384fa8053002444b888b0cb217dc2a180b70ea215ec2788aa7163627cc29a80c509ce002444b85f702f619642a18c150cda12643a880c30b3a224c4f98b1b10be09a4063802916961c7c309899f1886169441f883906e60a9c5a140c7912e17dc28a804709f503161348aff18cd030e4098892816f002425b888b0cb205ec44b85f70a8609a44ad88970bee19642a182690562011c3ca85dd09f62dd43c5888f09d221344d7899280f3300c03c409b87de295203cc87d00f2303a03dcc030702218a03ccaa912ea2b4203ac021003e006444580c11015018e51685b11455012605183e10ead00260048896808f17cc2ed82b08087031c0db40419766224c55583b4806b026c1bf8a52801317dc01a8659001205f43234009808200d430c8047001221340214047806a17dc15880350bb617744c9404387ba12ec1528ca8806b01243ca888b0012011c3f3896b0082018c09983c1066217dc307868d006a009c49e804310de261c03c817700ea11ec0a7830280f330dc426847a80eb222c1e083dd007a0c4c14f846e80c70024020888b0c1e0124095804703e21e542fb87e902c21ffc3fa8796809300242cb8040808f222c02380490bba176c2eb817d0f2a0f0419880090082183c2fb84fb02560ccc0868be317fa251c62184db0d9a253406c89870ca222f44658120809300242cb8040808f17742ed80090082222c30785f709f6058439b87390ee21d3c2cb8795021a229c5dc40438f2a1f9c40685f7108a20cc38581f10fc61fa43b187ff0a7d00d602080490086186400486590bee17c401a8795008e018c2754049806a1e5444480350de217dc0208009006a1e5402189ab111601241e0833102fa01d40208269111600d402189ab0782012419880090bee05f412d853b130e15fc61b847a80eb213402389ad123e11ec03a8c36808f21344d589af00aa028c03d4043806a1e5400480410bee183c021805d07d60984051888b0cb20f54323817d109a02dc03d84df09ca26b403c8305008e288a05bc0410012183c44586590bee191c2ee85db132501ee4ea8be3060a130a024c5a30069010e2fb860f1116196432385db0bba06c201ac0090b2e0102004c893006a11e42fb80c31916010c0618659112600d4409879500f617dc59480490012252c3ff85a108062ab434a84750d4e2422024c0410bee00d43ca889310261e6435e807b018619640218b290146264c1f0833104c2011c1998893009a2bfc09c82af057609aa023c53b0392012455b899f033e031c064814108060aac0008aac8087224c01a8b2910061af4409879901861e54020807b0bee15fc02380b70782252c3ff80c509b620e44108c3701aa327400488a70d9a142c02140c58bee1e544498331100615fc5228c791881030e01a8893076e17dc02080351126204c3ca87990d7a0ccc44980350bee01ec02087951026222c05b83310d7a1e644a58b290ffe14ec2bf80f7188102de44988130f2a1bc43cd806314b6176c19980a3009a1a9c39c404d898211d41f7819a808f00d42d1889280871d9c2604035806a175c1a44035912602dc01a851b0082139c0218019003e036a021c041006a02dc30c85f70cb217c403d81e91126139c0ad817f12d6010c05b803500f607a444985db18f1010e3f387a518f100d644980b7111600d419883c10086177c4c340438082011c5b7804d0bee222c34680350782010c0bc8177018625ac24584830b760abc01e846f004e1712061c88b008e17dc3468041009a010c0bb8179006a0f04273815b01861e9c4b78457116e11ba061c8931116011c2fb868d008201340218177006a1f9c1bb849c809b139c0ad8553194625ac3d387e6808f222c01a8331008201ec2ed85dd008e026c1bf8b2b0f760aa41f781bf07820cc42b18986808f01040ad84e702fa00d444980b700f60134020815b09ce222c0be80350bba176c19885f704d2011c4b581ab0186236445c87a705ee328c465825b056a30dc4c2893f0b8e05d408c896303fe23fc15540c391162e742bf80c306f6328c14887a70832158c46040c39116261412988ca808f098c12e826902fa17742ed888b07820cc4273815b0bee154c44c858b0186128c24f881d008e115420a841311821e9c2b140c3911615fc12d8984809b05fc4b580c311721e9c062817d02b6139c0bf896b1126030c45c87a7194622642b784a3095212e444583c1066200b4026824d05d2011c0d782a90ede06fa062c5c708a60aa43b781be8187056c273817f095212e44b5888b112615fc061801d053a031416140c3911615fc1e08899055e26142b78b9d007a00bc0268259049a071c0a08405008e030c15540c594461bbc5a040c3921e))) (q (ReplayFast.packedGroup 6 0x1d638a876904ba096c38a834302ee05e403a85c7047601d42e388f1085e062c0c68c9084b7171c11d825a84bb01d439b425b8cca008c631423b8f92136444784e90df508e66458a34838722640e182ae846f224c00487690c8e192c2ed85dd158e09a42b7805f00a20abc63182bb12d61b742818713092d08d63d389f684670f5444b420b837e082a118c1cd15e504ae0e6812a8453056c0dc420b858232c4105421790e624740df8cb107b6082e34b81b683ff308420541ef8a8a21d20f3c54519410796531887483b7304461341cb981e219a0e3c7cd1051002e0058828837f339440441bb99ca206a0dbcce51029049e093889282bb310c0ae408391a2020a07cc8a101f103f62c580fc823b1df42be402989ca00a2024c11d111900460088048836b126456741b38b26223200bc0230531004e00b8890801f003c00940c9819222420d8c70d157906be3228890833b126c26a419b87fe076a020c939008106461e083310dad063e099803d06b205fe1e08ac702ee1a3423741738f4e243c4bb833b18fd053e44b80090e0a053a0b0c47d0849053e0048b5512da13a40a1c4bb1411050624c88810a1104ee44987770a6e19943e582bb100622e4347855f187904e61458a1a826b051c392846318ee0aaa095c3cb1281049e4ab830b05720c92092c811001104862ee850e823b05dc0ab8a4a81ab2e7c06a4117953a3032083c8930eee1b8207fc66b126d03f60de84c302be09a430e40f9949607044b58c5e819319bc14140b792960a32055c5dd0bb600240be8625111e04b417b8bd4808f0b5416d809c8077016c2c94035852a10a2004c8970bee002432b8b648053098c0dd4009912e002401a80470bee00a4055804709ce225c01d80b7066e26fc38e871f04c2210c004817b02b612c42fb878d0bce28f4351868314960ac449181cb01fa041a05bcb7b007502ae2cb88930ede12c41fd899709ce05ec0ad85df019224cc249898704a6232c4ce403b8012011c0558028806b00d41ea8896806b225c01d87870052002405b803501f2224a01ac0090052225c2fb804700761e1c421811d006903e6409808514b100ee01d8929112d00ee00480290156011a01ac17b18e2033c1fd815b09ce0a9458280350b8e261444c80550075033e1fd84e7053a118422d40c98ea60f0428640b78bee251a055c17b0ba204ec04885c91782035c53285ca808f225c1ea8046809b2e7c4498bb30e063022023c029113a223c0048897005202ac02389e301fd011e67280b70702300c58b81cd1512286416388970bee02ac0648bd1143e28745708b63009e2e7c5f787f7181e3094447827915d61f3441583f30c5e2e9c572865500f630b4548841b022e210c01489bd008e0134649800902f612c43c68121163a047450289bf153a1a8c6188c0105de2a142a28c9f10f20d3420887ed0f860a941f5805d120a248c067824f01f22d1a090c6590ea228fc2d383c2823313145614117973e2c5c0e68a8914320b1c44b85f7015603245e88a1f143a2b845b1804f111e09e457587cd10560fcc3178ba715ca195403d8029137a30b40268c930012300c63e8465151602dc5f7808507021fdc1588c0f140a30945488ce5118a2a141778b27153a30c205bc0ab13c6225a055c0ab066200a41e08047122602dc44b8843005200240bd85f709021e343518b1d01b62ebc5f840b7801200a419883c112260b7c06084b502f6225c2fb8c71010a0ac45868141016d042e157829d08b102ae44788970366002401488970bee013442283e101820d7438580aa808f002444788970bee00a4023866b0f8a03fc2fb88450e16262a07fc5f70cd602143e240f7813e2412023c047113a00a2055c17b18e20fec4bf898b16fa23241348afd186d011e055838118062c5c0e68a8914320b1c44b85f701922f4450f8a1d15c22fb40278b9f17de1fdc6078c2516421d745d38afb0caa01ec0268047185a2a4420d8009091a00a44da848708fe3394649817b08ca02142e28873056203dc421878d163a047454e89bf024a2f2c02e83eb0322149207bc8970bee002401480ab010a0ac450284650702300c58b81cd1512286416380c917a2287c50e8ae117da013c5cf8bef0fee303c6128b210eba2e9c57d865500f601340238c2d1522106c4de8ce51926223c5758c7d118a2a141778b27153a30c2023c3ab074e2d141cf8029001212344da847f112e05ec2588c710b8a011c05b815702821a4438b40b78556021c2028111105d02ae00488970bee1c2c1fd8b6d09d21d24026817b00521ce431b81b518e22322026c897001201342fb888f10be03dc3ca8af100522bbc5e38bf3015605ec2588b6907820b8446180b71495013644b85f7111e01343358009005203dc04287c4809b03dc0048897005205ec63880ff111e0ecc0268b7504f61e0207fc89701ee223c42f85f70f2a2bc405540f7912e0e6c44740ab801200a40bd8c710932223c44b88db0f2a02143f884db178e2f2c2fb80ab09b60f64207866d186e261436684c5013229542cd8761060101361e0804d104103663e9887b028503565d38ab0819f130c48d88ce8193286454e8c0c818f0fb409a40c58bd619ac12d40c398ba27aa05bc157089611341dd82aa809b136c46d4029801200a425883fb132e222c3a888970bee0ac402385a7147e) (q (ReplayFast.packedGroup 6 0x54e61a8655063e276a0a7c4f51719041e56b8a030b0e2f14083888a828f2c2c62783ce82370fec0a58973104628841248251023625520a1c83d125d04fe2a88566826332140984111990a0442031c063158103f663e80fc827708bc0fb4107932a0844083413585ee0fe2075ccb101d504ce58d89f30f7504c66498877193632cc0dd82c1064606da092c9fb0d1504460f381ef0415043e33b8640812f099404b40bb86760e4a04bc19d09321a1c09f85c90296135c18b8181055600cc41185c1012e023c63d82490176141207ec86501f9041e56b87d3158203c207ec3f1182602f2079c91d01e503e63ca84fb0f1503ce6588c85193603aa076c065061d03ae0f28ada8003000444840e7858e2b641f140c98b0e2b6460640c58d362b6460f40bd992631f42328216816f0a444c740ab87fe12ec487896915290276048898881270f841ae408d836e0b02043c893002a027202bc05514d20c2a01cccb90d2d00c65f78a871846305c60c838d0fda0e540e987c2800300240008be1006200240438000806300c401c80c107ca0d7201cc0010012224c3b480310e02237c02b835c806300240008701112e26cc01c888f011a053c01889e2811b0004004831d1125021e380843480eb1294147405780020024449876907c22062018c0c118d900be25d89568003000400488970bee17b2000c2330012015c00087a707f6242c1ff83fd112e1c542fb878311ae02ac41f84e902b600bc25d845114e2155c5fe829b138e04cc018818f055e22640b98147082a2e740be848b03e201d43f4402f8012015c000889707f61e9c2fb8893114e00ba03ac2810a0d00be44b871511ae21645fe80b6800300043ba802e80632e2c2398074805f015c00488970e2a02aa000c0570466225c2fb8001096205ec24c802f007a07240438a39111e232c1b3402f801200042588057112e1c544498959005e056c0c8402f80ae225c0048715015500060048893112e234c046803d0012015c44b8715112615d44ac876b0e7a17dc453802f02fa05e40bb85f102fe000406484730cb61364429827f00620ec445587450552141c40787a0806302446524001912e17dc02b88a7011a072401e80090e2a02ac0ad88930aea25643b5873d02fa05e40bb817f01921a3449e847300020a2c1a880930ace02f41d888ab0e8a0e7415480b703721e9402f84310d52041a017c23300ae225c04680090e2a02ac0ad889312b21dac39e85f7186e094c1268259119600c401784a90972024407583ad05d2148a05ec21b073a2aca046c00900ae225c38a80ab112615d44ac876b0e7a17dc11988a7011a0ecc1d681a90e9e1d1405e84cd09b2139c42c88530a0e142c3fa880f0f421fac1548091158e14c42d985230972171c48b841c817b224c02b889700121c544ac808d075a1dac39e8987024a015c44b80090e2a224c4ac80ab0bee0314076408d89ae002402b88970e2a224c4ac83310012015c44b87150156224c4ac876b0e7a17dc09280bd02fa1a34062808d169a21b205ec075017a039a076c009017a039e0ad86650b8e05d4342820708ad03160bc87cb0b8e23640c68c7702fd02f64b5813a815717dc44788610cd615ac4fb8a9f0c46182430382890bba25ea043c0c503b230da03ac08d169a03aa02bc00900ea1e9c44b871513ee223c5c8800900ea225c38a87a713ee223c0ad8893017a03b403a87a7112600243b488970e2a27dc447815b04c217dc119825d010e25ac25c89c10916200c2bf82af06860a4444b871516ba05cc02b88b103820ebc1d481a90155021e03a889700121c5444987690f4e1cf44fb888f02b6098446b84e91216114418c8057121e021c12b806f06be148a05ec2610392014462a848b038102ae1c78a5680eb02ac0e4807500ba12ec44b85f7017a196411c40bd846601d405584bb112e17dc004871501ce237c07c80bd00ea12ec44b85f7001205f450d8647054214c407940f9986e094c5b0895a81cf01d40558bf10976225c528825307d604440e4805d00121f5445d830d111e0294563886101f902ae03a88970bee039c05582b081cf049403a805d0976225c2fb80090e2a039c06080bd11be0fac5278343021e299450d8157090a03e449880f281f317dc004871502861d9407c40e7912e002438a8a4f01cd03ce004807500ba12ec44b85f70e2a1e14303860f0e5203ca087c4bb05160a8450b853102621364598881e81cf01d444b85f700121c54092810f028613a426c80e701f1043e00f88e681f3017425d89570cc9039e47888d90316063408786ff0b8e021c63b8a1a80eb225c2fb889300ea12c40bd8499026a00f40e48051147228d203ac00911261da444b87150e7a17dc46f80750222039c46980f880eb225c44980ed00e904d600487150ed2049446f873d0bee03b42df849909620024478858109b61f24167815c81f3224c028811103921c543b488df0e7a086c075809301f204d438a8861192e1e8c37283c2826b223c130856e81f305f420740ed91a6002203ac125112600243b487150e7a237c12e85c70bee01d44b584a9097203e40be81b511e2140426884cd0312061c07640f989ae00242fb889300ea23844b587150ed209744788665100622e40118175038a30f415a80f9001208dc30589b681f3223c130813501f20564154820102a5) (ReplayFast.packedGroup 6 0x12642df85c912e601cc04b819d111e021c44588d30009021e19883e100e22d1403f88230cbe0e2c3e3407f88ba135c0258c8d05d214140b781f1175e0af2039c4990d0e05ec0a584d7096207ec2b8875107de030c58d8b450bf6208c44c8051035101c625884f709c2031a031c6030bb6191a030c71f1095011e13080a3002231343974041893e109c216816508da0aba00bc43307421f7c53f400582b2001444b4015852a0e82002c88b111a005c00a8004807705dc0cd40159122224c01d84bb00ba00540e482a501860c3c490807f110a01840be893e802b224c448803b07ca017425d8041112200540be807f0185005644984bb007601741f2814b002a18944474041854a016c19880c300fe17ec3a185dd02fa053c4ab84e9077605ac2c2401591221d6c449807f0bf619ac4428b91027e132c4bc867d0552049c2194005911a224c00b803b0976017400a80050392018c3b982a513ce03b453d4005911a222c4498017112200ec02e8a19039a280c34d8ad703222e7c58b83f3176a31f4179804718060cc419586010186289465c8aeb153a08c44be804f16a22d4c002888d1126005c01d805d07621802002c0051126224401d83e500ba12ec2eb89cf02ce0102002ca89000a06040838ba702a601ec4cd807907e22e8c3a183af0179018e0bb8062808f224c448803b07ca005402e814b09761c14038804702f2286c0bb817d010e273c447853d020208d42e3806900d6135c216818b03e9011e44984bb112200ec02e801500e2011c03989cf04c2177444780dd0bce0bdc38c407391260f9402e84bb0a7a04040e18137013e25a2023c705008e2242038c70511221dcc0bb80478336081c44789f7139e03745fd404183ee14cc4a8403b8e1610d200bc159002e225a00cc43d18ed005e4468893002e015426b888b0076269444880191122224c01d89a5111a005c02a84bb1116197c2eb81c900e2011c42e82d3111e09a41144019829600645638a1b008201fc44781dd04a6192413481b28083224c4d28a1b011205dc563814b00aa12ec1f28773139e04140808065156601ac187844708762c240c585008033224c00c801d1132052c4d280550976018c0398041141622142c5888e8083224c25d80550032007444c858b112612ec02a8019003a22644d2806300e6052c4478885034614d4020407f8cd624d2039c89300aa12ec1f28773054a279c18780650211011e2eb865f112601541f28773061a019427c804714ce223a038c15716ae06e2031c1570379010644989a500aa12ec152833100b60c3c155832f0d722fd43af839280772234449801700aa007400c84bb11161d4444885a7022a23ac0a5889907de291c51f82a5066e179c185832f00c200ec02081ef111e165c273879506d607040508071033d01065f78017015e2ed45cf8a030d362b5c0c882f31116224c448811507de223425d805511d60a94185832f00762a241f1897d1062213c2aa8adf00ca28ac18987510b4e28fc2f38381180630b403f846518fa286451b80630186273c1fa8b1714fe314c0168a0d008101c609c8b2e807720045e14017912e222c038889109ae224c4468073134a005c047814b015608bc09d878903f2173c465803a8157223c2fd866b0b3a1e24123807701522c94551401780e622340388893111602ac11682af0aae005a055c88d00e62244038888f0bf619ac44f821080e7222c0388891112622342ab87510b4e0a94039837f0d9e28fc59585e703de223a039c88b054a1d442d3851d148e28fc2f381ef111e08b452e82ae808301040c6405b912612ec02d82db064d01c603888fb111901c644b888d1126017450c84d717de12ec5da8a030d362b5c0c8888b173e2244100801507ca01cc1348261139e2c5c4478aeb0bae0fcc2fd8a89153a08ac0a581cd00c600144ab818116a201040c4855517ee20140ed832b197201c40a5889704c2223c2fd826709ae119463e877316c20ffc0248a11071a023c3c48c13048a02a40888c8f157e0d52038c21100e2094c2a14073912608041f2888d00ba12ec10580730156059c157421191260f9402e84bb0156318a0b3c151063102ae26b88930976008c14d82910cca0c3c055816706760d4a105c0151126017425d8773040f055c18c42019122225c446889300ba135c25d888b0ea20fac2d388eb148e28fc19b85e7168a273c18c8151088619920fbc89300e60c5415741f18662135c639894d055d07be2fd8220827f17742f38517027d079e345838103fd043e32f85d702a9018e56b8a19058e2b7c5758af5111e280c34d82f312fa222c58583cf00c61902002cad714320b1c56f8af51406043c59e8ae3000a19cc3dc864083b32b5c5ed8146821f0b1c56f8a0311162bd459e8ae3042a043a0e9c1df0b2101c65108071021107063a889c30b4e28fc2f3407180ee01c40f941a9831e28d20c8c2f3038d063e129865f034106365d3895f177a2a442b08bdd0221060650c818083132e7c5d38bbd031102ee1de80ba831306246004181820e06020c4c5610ab203c20c0cad71406222c5c7818104260aec4b3836c830f20dc428418195ae2e3c10680af05c605ce339817282ff301c4ee820d015e19cc59e411190ca2a1c545811082e72a041f4415d94322cfc575810680a70a945a2832500a60b0a0acc4d71165)))) (q (q (ReplayFast.packedGroup 6 0x24445889711a6224c2fb817b0c4a223c32c806280f72234258888b1122225c3a8800500fa272c0bd807f1126023c446807d000a22444e586a307c20cc45a2807a811f169c31c85710e72167c19b86a301170fbc5a287610bf601dc3c680870bce04a44078375163a20d42d786630cce193a03fc88b0ea2225c448807f0b4e223403e85fb02f601741f580051396022c4458751112e224403f85a7000a15c42cf86d5010d022e12a859f0d4622342588129091a122424084c50f82012c39840878f1a2b3203fc88b111a224403e805d07d600144e582d90ae6010c0ce888d09620a9416c81d5066201c43a887fb15ba0bb435c8015052a14d403c806702ae100203ec88d0c59018e0aa889710c227f4031407b808605ec31f8b6909a600cc1554079911a05ec15284af03a21f6426e87b680ef20ec40384ac80c7225c64b8063024101ce4a1878480cf0ce44d1401582da0de4194801506ad018659c889680970cd41e340478f1e28c201dcc0307020b2a016ca6d0dea18ca014c5dd0fd1005e4028698802722340e48055037900360068892800b00140ac4011852602ea003c6050e361e2a002c897000e00142ef888d0186005c446822d1116001400388910022004c2ae814b0cd617ec442822b159200ec01681f106962cbc40180288077082410781fc802f2e7c501869b15ae0644179888b111a001400388910022004c54483e312fa20c456f855d039a052c26b8bef08ca223c575866b0bf6221457a822b002e300c1c08a9d0b0e07645e2875d0aaa00a44018a0b165e22b450788a5052219cc1578469011e2e9c03981f3156201dc55140299322018463c85f91461005e00288d31115004e4c885d7002618c2008c891111a0014003888b0aba052c26b83fb096205ec24c819d12e616fc34380110096005c014850507ae01fa00bc14b05fa135c447866b0bf6221406881a1011e07cc03b82470152005c198839107be1eea00bcb25111d00460bd84b110ba175c4478c5b0746056c0e9819500f9001e44b800511220044033803b002e222c3bf83e10eb6223406185fb06622d1403c8007002e222c44880670efe0f841988b45111a030c2fd8803032e127c02387a707fa11f42ff89c102fa13a44df889918c6292c3e3844704ce097c1c24047800a22440088067111a001c00b80c309ae052c445819710061dfc3ad85fb0e160ecc5748a79010e1e8c023870b07c20cc45a285510a8e2d2c29787bb05760d1c1bc866508522adc133811e80f32cbc14a8291068e0a2c44c87bb013e286c3d8853505e21adc37587ff0e16231c53c8ae90b5d001e00b888b000a2244033877f07c20cc45a284d700221d6c44680c30bf6052c3858a7915d2021c3d387a3012e0044401888b00ce1d6c44880050e16231c03d80670e16222c4488b9f14061a6c56b819105e60014008803b15120f8c4be8831111a005c3bf8b17009e1d740e68adf01862a742c38c53174e2bec32a874307c20cc45a2838109ae17ec6018cb914320ad42a88547169614bc3dd82bb068a22941a38665000e1ee40248a73164e1a7403c80fd18162fe43e189a50115025e59787cb068e0a2c0e487bb014a027c0d88a1b031e0f0a043c70b1296050c48a407b80f61e8c023c2f70bce011a03dc8030fde270c36583e680cf223400b80c3180607340028011112211945cf8a030d362b5c0c882f311162fbc1c0806715120f8c56f897d10622c5c0278a9d0eba161c2aa8c53174e01ec039cc7d10c61fdc4af83f10bf632e45fb8c0b182607940df82c1036e1a5c6588073123901ee558815d180101ce649885f0d7a0efc07c4067821e030a01dc88b0eb614cc32f85d7111200ec2d440478a521faa01dcb67100214a200bc88b11a60012008c89700e62244446888b0efe030c3a18011111601cc02383b30efd004600b8aeb02b600ec27382610022028c0678407193a029a00bc88b000a22440398047162e22340e68ad7010e030c3bf810f05ea2b7c54e8a031512161c6298b9f0d360bcc4be81d903220fcc3ae8ba715f6195403d890109620fec3a18997192617ec1f08c03093205ec0a58a1908ca1c0c63e8107164e01e41f8801715122a7424c817b039a052c25883fb14322e7c56b8096802f2fe45d18c0b123a03ac64d8c850e160eac05088c70e16030c2fd877f07c205ec3ad84b100ba0a942b986c70352005c0338295108225fa050cbb301420e2405581ff15020492055c3fb0216252441140a78b9e312a050c051039206a204bc7c300ba15cc5d787b302e6318a023c88d09620fec04380730186224444580050efe1d0c4cb8c930bf601c41f08c03093205ec0e6814b08ca1c0c5cf8c7d14061a6c56b819105e62fcc2ec82df05c22ecc58b83f3153a213c1188adf12fa013c5a98c35008e223444580730efe0ec45f94047821e2a242c38c53174e01ec06a807907e2011c3e18bf91746302c48e80eb1936321438583a914d62bac04b8a9d039a286456b80490166072423082af0ce62a040f340978282027c3dd88bb1476029c08d89490215011e44680c3039a286456b8a03020e03c45758a810076011a044c91d0261021e448888d111600140398bff0e0a12640a583fb0186037443084d7084e0a5464b81350fba30aa023c4e70b9e011a039c89709ae223425883fb11220014445814b02f6) (q (ReplayFast.packedGroup 6 0x1ce2014c06710be0014446800115ae2c5c54e8399007e01f4412897d009e24b402389bd0b1a281450c887b005218bc4308c0300ea30b464980271522106c088811510be24b4430803f185a2244023858d00ce009c5488005111a000456b8b17153a0e6403e882512fa013c4de8a05143221ec014862f180601d420d811310021c0c0888c9310b621543c68747101e036401f892d11221e343a385d70daa1b6436885ad0baa1e44156851f0c2a0f6206ccbb3131a064c04781ed00f6018c5c780d909fe194c33084670e8a17942b6411598fa119448e80eb1306023c05580d9126d044e1e88004822300141e88b9e8117044406b4067800a24b402389bd0b1a28144468001162e286454e887b00522b5c1cc807d12fa013c033803f0e161d2439c406797de1fdc2938b9e807f1634090885f000a22340008ad7162e2a741cc8891022601f4412897d009e047c4de8a05143221ec014862f007e175c060886101261be463e8c0309d20e0404883c10662135c4df8027022a0abc2e381510292046c55a888701160fc4046803b00ce1f0c1498161021d048658b885f000a22340008ad7153a0e6403e897d009e047c4de8a05143221ec014803f13ca0304430809309d202441e08331137e0454157815102362ad4053403f973e217c00283c51122044c49685d70182223427485190afa25ac3d389970b6a0ee4416809308ee0abc01f8706823f24b4023411b9122175c496833d140a011c002888d153a2c5c49b80d980022b5c30d861115d62c0c06c407d80fa025a08ac0050f022624129838a8227224449685d70442217c002888d09d203040498a430f59044644684b10812055c0c189d2813b02740f8410f89ae0a4c162835a821712643eb4109958e2dba083cac7186e2232082c745175904060138a90815b04f405640018002223207fcc3f036a03c207ec98d004e064c07cc3f10076023206ac13d180e0352078c5bb168a2cdc4a48b4881db06dc01c846481cb023c4c140dd827a1fdc06aca8b12be2a44046cc9308ca023204ac09501c502ee04c88471689023e6018381176100c6449870317de2eec018408b97662aac05d407b80f621dc04782c1036e022c656846481a32cf42f480ce80170e64005401395d6004a067c709017b160c05e40c7962e0c8405ecbcf15c502be10680af0ce502b64af80ac8177224c3818072814f2ecc4498bbf014d02b65458a91011902ae4438c88811b24740f2807900720232053c70316f1019e381806681471c240a340a183de224204fc69b0462223204bc88d183e2a92047ccb30375022e659869e80ff32c40dd4039996200e203dcc87193501e665c81be80ef10e40e540758aaa072a039cc3510c501c63de8bf880cf15845fc405381ca222a01ac4db0f5e00d2019c0750065012e0298892805300a403d4049830e225a023c0ff1121010e2bb800680570c3c449402980222a0a004c011153a1cb4541888d039a2f6a002c88b005200144488009008500a6004889110220564003401182562232007c01f003605446374009801e22344488009000a2b74061400f911622440078897111a00240028029111a00444458007044e1a8c262802b01321d44099402b911a004400386a3044e134a008c88b111a1634061400f800e2244446833107c22d141de802b0186222c08788990022190c0a5823f192a286c0ab800f03c616aa014c78d16de1fec3a880290bb632aa009c88d153a01ca003c88d111622440098007001100ce3e585c710062cb4217401585ba00543be402798060e044af4015815a2a6a009c8970026224c446888b0ea2001401381df112201dc00a87a916de1fec3c68029101e205c2ed84fb0e82030c3b08a791146144c4dc401591160014009889311221fec00a8027008e2234061875103be05ec58d84b10d46012c3a889f316362d14258878d02f606740338071168a1a8c25882b50e3e0a1c06d8383006601241558881051629ba033c6a30252134a025c59f0c72022c2b840158ea21c743c8867f0e821b041d04013800a009c0ef888311161d440238005004e077c4488013008e22444458005004e005402540138f522dbc3fd878d005225ac2ed8ac709f6264c3a086d50662223402e83eb054a255c14383bb16661444009404b8ea2169c446817b096e01741f5878d022a167c2f38a59139e1b542908a5f05ae2294056804b0bc100564458027008e0014446817b0ff6067416c8331111a12dc02e83eb0ea2077c15280710d4615cc0ea8c49002a1ae414a867f00f214d403380ad08020ad40258129098901f64908a1880f707342764073839a2f5a031cc03169d011e448888b000a010e44b89cb11a6223c5c88892805f225c039878a804f222c4488027000e00244464007912e234c44980071722223a003c88d112e17dc32c802f112e21842fb8659000e1c642f38646805f1e943d1812d055a179c0f48c150c9d009e44b889100c6222c00280770f1a1fec01487510f52223402384fb0e8201f4445889100c6001444b878d0ff600a4023807b0ea213ec3a08cab16de2b1c3d4896b111a1b54198805d0086009c64b84e9005e144400980da804f01744b5878d111e1cac013822302d21e44089407d91261fcc3b086cb0f2218b428b868114f2144a03dc89711a6272c449888f1721018e446889100f6) (ReplayFast.packedGroup 6 0xabc3c0826914860f64563898480ef2a3c44b407580ea224200ac015111901d64468015802a225a033c14b03e5005600a888f001600141278091159100be447800b049e02445644015800a00bc1988015000a00bc1e0833100ea01e200ac0c10126135c005824f01220f040608b35033a05ec033835502c60df41bc84c5028a033400a807703e6129c1364079849e05ec0a58499016e230c0d040758bf6011a017c5fb00061c2c01789a9014100be00280c10e1617ec001878509b600bc24c814b02f6093c0d28093104501c6002857510960bac3a9809c80df225c3c6805880d70d940f984db03be1e12034c835112d016e38a889680632a4401880f280b3225c0018c96807f00fc44b404b912e1c7c302878a807f000c53a4039912e17ec001870b005d00a644880138026223200ac0b5016207ca009c4bb0bf60014048824f028a004c0e2805d14960c640be826907b1004e00580b509ae07ca005c0010009000e446800b00061bb2005c00b000a00fc2fa400b807e217c4308003112613a4014889110be002c2328c7d00b630b403d88610006224c1528c03000a324c49684e90e161c7438f8bef07a20e0426b8b9f0c6a223455a859702a2055c5758039054a004c00a4039849e15f403c85e7140a08840a589c31576226c00980d300b100a601c8028807f00040024039854a0054035806f160e0daa014c00b10c2217c0018893111a165c575807b125a18ac3c18b1711222b5c2328c7d00b630b46018005192613a41c08091005219ac0238739138e01d444e8c590e420d3c5028b9f052201e2014c88d11262ad40ab8151153a0e6461682a5176a001450c89bd07d623ec0098097120a2e7c08e897d104a02645238a89009e27c41718a05039a09c4014400b911a2184001885f09d2224c152800b007e1df4009c3eb01ed002e03d88610006224c1528bb5000a24b4274804b066e18840488ad7111a2a740348b9f049e002c50c86cf07d61d4448280fb01ea0c1a005c03900162d4c5a8886100f6016c0eb838118062fbc09e8069173e000c449885f111a12ec54e892d00960cdc3108ad7185a0a945da8c9309d201f454482f50212073458b8b07148e241450285870e1202f40bf898d004e2a4420d8071011e02ac0c98bc9015e0be43e98219002501f603d857d112101a6446800311f5012e03d81d710be21840018893054a0014274888d09762ad40a8809107a2135c5b787fb049e0fac02587b7176e011431d889080172a740008ad70732002c18d83f7163225f43fe82f480730e6404b897d009e2c643fe8a89039a00e202dc88d09d2217c430800311260a941ee805b06d60014000807d00d201ac044408b86220c4c53b4089800a093c584407d91262ad40ab815109760f74152807d12d22b1202dc00310be13a4446889300b6319455a407d91260a9402d858480f7000c449886100f60f743d3885f054a13a4446852500b6055c1a089e706d501ee42f807d0f1a119463e807b104e1e9c001889310c2300c0028c93185a22343ba8aeb0112223400188fa81132e7c4f18bef163e0e04502807980022b5c54e8b17176a224c34d809f122201e44a9804f16a22d4c0bf80ac80ff1d44183407d8006224c3d3885f09d22734277807b000a24b43f2882d08ee000c44983eb000a223436f805d081a0e1a03dc07b111900860108023003a135c332407b8f4e217c27485b480f30bcc4be8ad518d62bca03bc023003e073c2de407183da21dc03c80ed0581016623b8058805331f45a98c030051019e1e0834e80c70a2c44a4017952202ac00b808880b327a43c08118807f12c42048a4c807330340514029931a2de403b8a8b02020232001c07117de2184601838110be0014446800115ae2c5c54e839900520bd4412897d009e0734544892d00ce01cc50c8c0d019e18bc09e807d173e1fdc0138c2d1522106c4de8091007e224464984e90006019c4488105007e24b43aa8a790ea228fc28985a7101e021a001ca05092a02ac04781ed00f621dc03187c3054a0fac59f80bb15d6241c581845f0c22000c1ec807f0bba176c16086e7036e2d6402c803880fb00144468029113901d644883d90c9617742ed8579195501ce448866b18ae1f1202cc6a3098a001415283eb00b2298405d808a80e300fc496888280cf00fc002824f10c213a404883c1066203041f08b35137e2d1406d86a30f1a019c56387fb1625019e4468c630ff6270201fcb1710be0014446800115ae2a741cc802905ea25f40278825049e218460184e918fa22745cf87030eba00fc03a803f000a000456b8399104a25f4027889d173e1d743818c7d039a093c5448c030bbe286406083e1181a024c06789e500ce0e0404883c106622b240398b35137e2ccc575867302a22f1455a87d3014e30bc443802700e203e203acbef070202441e083311592135c09e8c7315d625344a98a93000a0f04048824f01822cd406d867302a22cf455a87f7176603f2033c0050296093c52483fb09322434464403f800a000456b8399104a25f4027889d173e1d7463e81cd151230b406480cf13c60014000814b08ca07341278ad71806324c5f7838101222b243fb813d15d6009c5458bc51522023448e83fb0932243407585b50ce6260c3e980ab011d00a601f802917de1c2c3a48738805300fc014870b0e92))) (q (q (ReplayFast.packedGroup 6 0x2b2200ac88f15d6000c5ba805900de2b543d380bd18fa20c40a58b0903e6288404482470152038c58b806d0a4627e401b804f02462a745a88a1b0556027c31e89530c460f6459e87e50bce03742b48c028023003c39b83ef000e293c523888d0012002c048824f09ae0044449805900de004c3d384bb054a015c33240119592223a007c88d11f600260028009111e052c0058aca801322340048023000a093c2798003001e0244002400f801e2a345ba874301e6047c26b8af1009602ec07b807b115a04744178024801f0024005814b000a093c2798003001e033c07a80fb0e92029c5b5801515d203043c283a500d6024c05782030036136c3b6889d0296093c2e38981006a2f7c125887f025e1b0c153850b0fd6057c3338ac708aa188c49f80a5035606b4476400f80122a2450e800b15ae0bcc0e38023000a003c44e8b9f0296093c0e684f3000631f46018bef0702135c2fa8acb03e62bac00885db0bba041c5638085153a0bd40f080c900ee25f44a980cb074a2e644188673099e090c585807d0eba28646068bc508d20374616833113de087c41780f106f20104136823d09462582008c023000a0024005800f02962b2c575838117de324c2328a89143a2b5c17981c7113a2e7c0e684f318fa26f460180110f4e005c0118009001e1194008808f0f4e135c002824f03c2007406083c1043e1ccc2968b35006500760118009001e001400584d701ee0cdc0a58acb15d60e045f78a89143a2b5c17981c7113a2e7c0e68c7d180630b4073897d12a620c40128b170142013c08b875d018e037200bc021149e2e6400b8005049e01d4060833113de2cd426280ff12d6265a00bcc2d01ce256439a897d12a6286450289df16b220c432081470ce611a43ae87f7027a2c5c0138a8b120e1f4c00b401b8036007403c8896804b135c002824f02f629245498c37098a026c5a24011800a002c0a58acb15d6135c1c08bef19262a2450e8ad705e6071c44e8b9f039a31f46018059138603dc03d867315aa20c458b80a1009e2a7417a8a190eba254c606813d167a2f143fb87d3004e02ac1f8803b011a247403a80eb185a0392007c0a3001e01d40828011000613cc037803f009602ec034809d0bce021c40788171146199c1ec4011805e0012007c88d0ff6030c00180a3024a01bc02580bb0bcd0026446800100460014023805f049e036c2328c9315ae20046018075001e30b406c80c517de0f44179838101222e7c0e3805103d60ad408c8111022602c409080c90eda286450280cb01021d3c4c789bd0186033423b86ff0022028c14a828b00fe0114012897d18fa123c0c289e9162e1aec3e888311426013c54e80090dd600b45758bb30de6013439680d1027a257c4c68a8b00610146023807501b601c41fd805100c601cc44b4063926e223c13484e702b60872028c05f01b6001402387bf0102078415b84d701ee0cdc048800f049e11dc031802301b60014023805f00e2003c03a80d901221efc040833709ae03dc0668b6503c20adc07683d11002175c25e83fb0e7627cc3618b45176e246415785e3052a1e04028826f11822994476815f05460d84227408180b2030a038c4f30186223202fc0470002200400282b30baa14ac446805f00ea033450380d9049e024426b80d7017202441e88bc7176e11dc495806380fe29041458a64808f20042eb80050252093c07e8001000a175c06d888d016a093c44487a7025225ac4cb808f00c604244b281e1066202440388b65008e020c44740638bae036c44680b511121e9c094896b132e205c0478081000a030406180cd0f02024c51482af016603841f082b30baa0d0402f86d3174a034c03182aa81c3078406580f50e920384574876101d224ba07ec0d907a2024426b80fd0baa14ac36986c912662eda07ec0d901220f44444808f0bae04a440080fd022a032408c898f0d860a5463486fe81d3119c55740cb949e02da05ac4f30185008e011811b0009008e002805b09ae008c4b8881113da223a011c023000a1da402d87410ea61d4426b80910296093c05a800b13da223c11a80c10113135c4c480e914420222011c0b5000a093c3b4805b0e821d4c00d801f0046052409985d7111a05d456387510196090413681710182128c25c8091183904ce2f6805b026601bc11a84d70b6e06d44b58997111904ce447822d1119045e50c8116821f043c0024087810e225a083c5d7020d04c60018680825b093c00240298052225a095c97d104a2f62094c8010fd5049e54e800b15ae0e62000c0010009003600688968027004c44b40038006225a050c0a1112d04965898896824332ac44b411f876e225a08ec6ad112d046e33c8896823316b444b41159326225a089ca3f112d044650a88968213177c44b410196de225a07ec631112d03ee2ef889681f324d444b40f78c6a225a07ac8c7112d03ce29d889681c3038444b40ed844a225a06dcb97112d03664f1889681a7231c44b40cf93c6225a066ca43112d03263738896817b1e8c44b40bb8e3a225a05ac343112d02c638f8896815f20f444b40ad90ae225a053c70b112d028e3c68896813b20ec44b408f8f4a225a006c08f172e0032047c7950bae30ca044c4d7142101f6447866b0aca188a032c2690cd60f94060805d17cd00ae032802a80f700f40cc4079800a) (ReplayFast.packedGroup 4 0x227c4c2400180020014546800d03d6069c102813109ae27b4447400d8002001454680070012046c12784d7001e176c008800d0e8617fc447807513861e6444687b5033209bc06f814d11d2019a008c5db0002224c1e080b713da223c446801300ca03e2007c0010012001c002811b09ae224c0078009000e001408d8893151a029c3a1874d0bfe2454024888f0e8202b40578075111a183c3b1810d035e228a007c3c1016e27b4447888d00c2004c03285dd07b1001e00780070236002c00780070122093c5648011017602c42f38337001e03645f78007173e2234616888f09ae005405187fb0202296401f817b00d2027400b891f06fe1d4c52a88c1052e0a5435b86bf17be0a1413e88a30cce193c2f2810a802f2234007800701b200444478c2d173e2fbc00a80091126028c05d80b10bce04040bd801309ae093c0a580f713861dea00ac00b09ae0024449801300b6300c05d80b10bce02441278ad7176a2c2407b8abb162e028454e81271432025c02e83eb08ee25f40958103081a2c440278099017e2d4c1718899112601740a58c7d070212ec487856f0dda0c642488a1b00320352008c88d0016003c00380d901222fbc1278b9f15ae30b40048893148e293c502869b05e6071c008801f071a27ec08d84d7002a002c0038091049e)) (q (ReplayFast.packedGroup 3 0x29c55080050012224c003803909e61e1439187210052093c26d85ff0f4e002c060858d001d002e446888f000600340538aa1000a02440048893000e00e427987850e461c8401483c1049e136c2ff87a7113a052c01081f300ca002c325889f0fb626145ef80430129003e04883c10112014c4c4835b021e108c4c086b6801b22344478009112600a4003800509ae0244127889309760f041ee82a50662087c1aa84c5011600f402a83b1005603ba005c4f300ca0f62000c00700ea000444580070012224c437888d001604b40a5800d0002222c005814b0e862b2c447400d8236135c1e08acb043e2534447801300ca) (ReplayFast.packedGroup 0 0x44880030002002444985971119000e4478003001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800080024000000400004000000000400a000a000000420200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800080024000000400004000000000400a000a000000420200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800080024000000400004000000000400a000a000000420200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 53, 58, 85, 87, 101, 103, 114, 154, 174, 202, 205, 219, 235, 250] 0x4000800080024000000400004000000000400a000a000000420200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
