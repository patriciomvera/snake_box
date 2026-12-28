import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1358ba)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0x3303605c0a013425044) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x1622bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x146685508)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1b235469895)) (.fork (leaf 0x13623445883) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x12fe5827a)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x1aa1642a815) (leaf 0x1e23bc758cf))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d432855) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x165ec4298)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0x1ca19422825) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfc5f13e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x139842)) (leaf 0x1822844f89d)) (.fork (leaf 0x1a21842884d) (leaf 0x1de3b4758cb))) (.fork (.fork (leaf 0x102131) (leaf 0x1ce35c648c7)) (.fork (leaf 0xea1cc29833) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1488e0)) (leaf 0x16a2cc51833)) (.fork (leaf 0x1021842f851) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13b66f280)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1f23d4798d5))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3985b) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1538f6)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d21e434865) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1d639c728e3)) (.fork (leaf 0x17627c4e89b) (leaf 0x1328b4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 28 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 42 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 36 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 51 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 39 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11862926c)) (leaf 0x13e25c4781f)) (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x19a324628c3)) (.fork (leaf 0x10616f) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x14ce92522)) (leaf 0x1622bc48831)) (.fork (leaf 0xc217c2b84f) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2744680d) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x13666527e)) (leaf 0x15e2b4558a3)) (.fork (leaf 0xee1642b817) (leaf 0x2023c4768e9))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1dc33857) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1706d929e)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ce19c31827) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x110197) (leaf 0x1025fd3f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x13b8c6)) (leaf 0x1c62cc51883)) (.fork (leaf 0xb615c29813) (leaf 0x1e23b4758e5))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1a232462889)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x15e6b5568)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xd619c31823) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x16625449883) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x14167b4f4)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ae35469853)) (.fork (leaf 0x2022043f861) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x15787e)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xe21b43584d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 29 6 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(inc h 38 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 49 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 41 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x11562326a)) (leaf 0x1be2844f88f)) (.fork (leaf 0xde1442780f) (leaf 0x1ce38c53867))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x19631461883)) (.fork (leaf 0xde1ac2782f) (leaf 0x1de39c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x14968b514)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15a2444688b) (leaf 0xe3dc037e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x133e6027c)) (leaf 0x1622a453889)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3bc738cf))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21dc2b837) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x14e8ec)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xff5f73ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x13a8c4)) (leaf 0x14227448821)) (.fork (leaf 0x1a615c2a853) (leaf 0x1d632c5586b))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x10d1c7)) (.fork (leaf 0xf61cc31853) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x15a6ad292)) (leaf 0x1e62ec59893)) (.fork (leaf 0xce19431823) (leaf 0x19222424809))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1f23646a899)) (.fork (leaf 0x14224446889) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13de744e6)) (leaf 0x1622b44682d)) (.fork (leaf 0x1b21842c857) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e234467891)) (.fork (leaf 0x1021f42e83d) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1558fa)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x10ae0e264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 28 7 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(prev h 43 6 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 37 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 48 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 40 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x11c63126e)) (leaf 0x3785f0a013e2584701e)) (.fork (leaf 0xa213c26811) (leaf 0x1e23a473869))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1021c434831) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x150e9a28c)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0x5b036))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be35c63857)) (.fork (leaf 0x19e27c4888f) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1386694d0)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee3cc71873))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e434839) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x176ee65ca)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xd219c32849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1101df)) (.fork (leaf 0x1722644a889) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12be50278)) (leaf 0x16a2b4548a5)) (.fork (leaf 0x1aa1d42a853) (leaf 0x1da3ac668ad))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21d439835) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1626bd296)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0xda19431825) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x13a2644a893) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x144681286)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x18628c41803) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2b9)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21b43282d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e81d) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 30 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 45 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(prev h 38 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 35 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 42 3 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(start h 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11462126a)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0xde14427847) (leaf 0x1de3a4738c7))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023045f8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x148689510)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742a81d) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba35462895)) (.fork (leaf 0x19623c45883) (leaf 0xe2dbe37a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13e8cc)) (leaf 0x1ce2bc538a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac738af))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1942a835) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x168eca29a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x390360680ca18822024) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16e2644b893) (leaf 0xfe5f525e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x12263d272)) (leaf 0x1c22844e899)) (.fork (leaf 0xb615c2a853) (leaf 0x1de3ac718cb))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x157ea8290)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1c23646a899)) (.fork (leaf 0x12223c46889) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x141852)) (leaf 0x1622b45288d)) (.fork (leaf 0xb215c2a819) (leaf 0x1fa3d4798b5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1548f8)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1d61b435863) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b62744d893) (leaf 0x109e0c264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 28 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 39 [40, 35, 55] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 43 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 52 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 32 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x11a62d26e)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1d239c728a9))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021c43786d) (leaf 0x1de3ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1468dc)) (leaf 0x1622b448831)) (.fork (leaf 0xbe16c2b81f) (leaf 0x85))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ae34c63857)) (.fork (leaf 0x11518d) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1376674cc)) (leaf 0x1762b4558a3)) (.fork (leaf 0xee17c2b817) (leaf 0x2023c4688b1))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021e43b875) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1736df2a0)) (leaf 0x1822e45a839)) (.fork (leaf 0x1ce19c23827) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1422644b889) (leaf 0x1035ff3fc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x129e4c276)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0xe616c29843) (leaf 0x1da3ac728cd))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d234464889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x160eba296)) (leaf 0x17a2d44a835)) (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b634c6589b)) (.fork (leaf 0x16626c49883) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x14267d4f8)) (leaf 0x1622bc5582f)) (.fork (leaf 0x1b61742d81b) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b635469853)) (.fork (leaf 0x14622c41803) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x18ff1862e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfa1b43584d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17a2744d81d) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 30 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 34 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 50 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 41 6 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x116e2626c)) (leaf 0x1be2844f81f)) (.fork (leaf 0xde13c2380f) (leaf 0x3d8740e71c431853066))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1a631c61883)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14be9028a)) (leaf 0x1622bc54831)) (.fork (leaf 0x10915d) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1b235c698c7)) (.fork (leaf 0x15a2744888d) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x134e6227c)) (leaf 0x1722c454889)) (.fork (leaf 0xb215c29817) (leaf 0x1de39c5786f))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3346284d)) (.fork (leaf 0xee1cc33857) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x14f86e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ce1a433827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x130830)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x125e44274)) (leaf 0x16629451883)) (.fork (leaf 0xe615429843) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x19231c62889)) (.fork (leaf 0x1e61ec39833) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x15d6b3294)) (leaf 0x17a2d459835)) (.fork (leaf 0xe619431843) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1101d9)) (.fork (leaf 0x1a228448889) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x142854)) (leaf 0x1da2b45288d)) (.fork (leaf 0x1b21e42c857) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x15687c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d61ac3182b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1d639c71863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10c611266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 29 3 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨(up h 39 [35, 55, 7] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 44 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 37 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 49 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x11e635270)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0xc214426849) (leaf 0x1d239c64869))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1181c5)) (.fork (leaf 0xf61d439863) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x15369f28e)) (leaf 0x1762d459893)) (.fork (leaf 0xfe17c2781f) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e2bc4788b) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x13a66d280)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1e638c59873))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3985b) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1528f4)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe21a432829) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x12de54278)) (leaf 0x1171a5)) (.fork (leaf 0x1aa1742c855) (leaf 0x10f1ed))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1d6334658c3)) (.fork (leaf 0xea1cc32855) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x164ec2298)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1ca19431825) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2744a893) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x145683504)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1e635c69893)) (.fork (leaf 0x15226444809) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x63e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1da1b43284d) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1da394628a5)) (.fork (leaf 0x17a2744681d) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 31 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 46 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 39 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 17 1 5 (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(bitC h 53 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 51 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 42 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(finish h)⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x113e2026a)) (leaf 0x3705009d1342504601c)) (.fork (leaf 0xde1442784b) (leaf 0x1d239c718a7))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe21bc2782f) (leaf 0x1de3ac578ab)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1448d8)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xba16c2681d) (leaf 0x112a23))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19623445883) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x130e5a27a)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xea15422815) (leaf 0x1fe3bc758e7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1d432855) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x14d86a)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2744a815) (leaf 0xfcdf23e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x12163b272)) (leaf 0x14227c4e821)) (.fork (leaf 0x1a21c42884d) (leaf 0x1da3ac658ab))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61dc39863) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x156ea6290)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1021842e851) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1b235c6a859)) (.fork (leaf 0x11318f) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13be70280)) (leaf 0x17a2b45582d)) (.fork (leaf 0xb215c2a849) (leaf 0x1fa3d4798e5))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3583b) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17e6f52a6)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1d21a432829) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10960b264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 28 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨(up h 39 [40, 37, 55] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 36 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 52 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 39 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x13783e)) (leaf 0x17e27c4b81f)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23a4738e5))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1aa334628c3)) (.fork (leaf 0x10a16f) (leaf 0x1d239c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x14d693524)) (leaf 0x1822c4568a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x2023fc7c881))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1b235c4b857)) (.fork (leaf 0x10f18d) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x136e664ca)) (leaf 0x15e2b45588b)) (.fork (leaf 0xbe15c29817) (leaf 0x2023c4768b1))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1508f0)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x117197) (leaf 0x102dfe3fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x128e4a276)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xe615c29813) (leaf 0x1e23b4758ad))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d232462889)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15eeb656a)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xe619c31823) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be36c6985b)) (.fork (leaf 0x16625c49883) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x141e7c4f6)) (leaf 0x1622bc558a7)) (.fork (leaf 0x1b61742d84b) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x20220438861) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x18bf102ae)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda1ac3284d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1da39471865)) (.fork (leaf 0x1422744d895) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 38 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 34 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 49 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(prev h 41 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x13683c)) (leaf 0x1be2fc5089f)) (.fork (leaf 0x19e17c2784b) (leaf 0x3d8770e71c431853066))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1c631461883)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1a233c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x149e8c516)) (leaf 0x1822c4578a9)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744688b) (leaf 0xe45c1380))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13466127c)) (leaf 0x1622a452889)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c678af))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1dc39857) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x16c6d129c)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0xffdf83ee)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x125643274)) (leaf 0x1c22844e821)) (.fork (leaf 0xe616c2a853) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1111c7)) (.fork (leaf 0xf61cc29833) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x15b6af292)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xd619431843) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224446889) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13ee76282)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1b21642b849) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x102139) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1021fc3d86f) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1857032aa)) (leaf 0x1822f45689d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d639c718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x133836)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨(up h 39 [37, 47, 103] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 43 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 37 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 33 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 48 7 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 40 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1388c0)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x1a214427849) (leaf 0x1f23a4738a9))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1111c5)) (.fork (leaf 0xf61dc3a873) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1478de)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x6a054))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1be35c4b857)) (.fork (leaf 0x15e27c4788b) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1408d0)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee3cc59873))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1776e75cc)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d21a433865) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1181df)) (.fork (leaf 0x1722844c889) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12ce52278)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xea1742c855) (leaf 0x3d83f0780ed1c83305606c))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x19e3346588b)) (.fork (leaf 0xfa1d439855) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x14c868)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xca18c22825) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2644a893) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x144e82502)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b635c69853)) (.fork (leaf 0x15224444809) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2bd)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfa1b43284d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x17a2744a81d) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 35 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(prev h 42 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(start h 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x114e2226a)) (leaf 0x14227c4b88f)) (.fork (leaf 0xde17c2884f) (leaf 0x1d239c638a7))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x148e8a512)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1962ac45883) (leaf 0xe35bf37c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13365f27c)) (leaf 0x1ce2dc578a7)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1fe3bc758af))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1d636c658c3)) (.fork (leaf 0xf21dc39857) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1696cb594)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e27c4c897) (leaf 0xfedf63ea)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12363f272)) (leaf 0x1822844e891)) (.fork (leaf 0xe615c2a853) (leaf 0x1de3ac5586b))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ce33c63847)) (.fork (leaf 0x1e61dc39863) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1498e2)) (leaf 0x1e62dc59893)) (.fork (leaf 0xe619c32863) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16224447889) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x13d673282)) (leaf 0x17a2c45682d)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1a233c64851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x181efc2a8)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1d61b43584b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10a60d264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 28 6 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨(up h 39 [40, 47, 55] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 43 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 37 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 52 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 40 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11b62f26e)) (leaf 0x1be2fc4f81f)) (.fork (leaf 0xc21442784d) (leaf 0x1e23a4738c9))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021c437851) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x14fe9828c)) (leaf 0x1161b1)) (.fork (leaf 0xbe16c2781f) (leaf 0x87))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19e2444788b) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x137e684ce)) (leaf 0x1762b45588b)) (.fork (leaf 0x1ae17c2b817) (leaf 0x1ee3d479873))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021e43a859) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1518f2)) (leaf 0x1722d44c839)) (.fork (leaf 0xe21a433865) (leaf 0xba15426845))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1b22644b889) (leaf 0x103e003fe)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13c848)) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1fa3b4758cd))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x161ebc296)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd219431825) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a62cc49883) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x142e7e4fa)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e635469893)) (.fork (leaf 0x14624c41803) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2b5)) (leaf 0x1822fc5789f)) (.fork (leaf 0xda1ac2682d) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da3a472865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 30 5 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 45 5 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 38 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 41 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(start h 2 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x11762744c)) (leaf 0x1be27c4d897)) (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c634c61883)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1de3ac678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x14c691520)) (leaf 0x1822c457831)) (.fork (leaf 0xc217c2d84f) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be3646b897)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x13f84e)) (leaf 0x1d22e454889)) (.fork (leaf 0xee1642b847) (leaf 0x114a27))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1da3344684d)) (.fork (leaf 0xee1cc2b837) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x16f6d729e)) (leaf 0x1822e45b839)) (.fork (leaf 0x1ce1dc33863) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x101dfc260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x126e46274)) (leaf 0x16629c51883)) (.fork (leaf 0xb615c29843) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b232463889)) (.fork (leaf 0x1e61cc31833) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x15deb4566)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xe61ac33863) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ba36c698cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x140e7a284)) (leaf 0x1da2b45282d)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043f87d) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1887092ac)) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e639c718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 29 4 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 5 (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 33 7 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 41 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11f637270)) (leaf 0x14227c4e899)) (.fork (leaf 0x1a214426849) (leaf 0x3d03e0780e91c832054068))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1546a128e)) (leaf 0x1762d459833)) (.fork (leaf 0x10aa13) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13ae6e280)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x17aeee2a4)) (leaf 0x1762cc5583b)) (.fork (leaf 0xf21a432849) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023846c8a1)) (.fork (leaf 0x13e2744d893) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x13d8ca)) (leaf 0x16e2a4538a3)) (.fork (leaf 0xb215422815) (leaf 0x1181ed))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1656c3298)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1ca1d432845) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16a2744c895) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x145e84506)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x1ee39c6b877))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e636c69893)) (.fork (leaf 0x1922a444809) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1da1b42682d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da39452865)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(conC h 4 (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 39 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(bitC h 53 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 51 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(prev h 42 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x11361f26a)) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1d239c718c7))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21bc3384f) (leaf 0x1da3ac568ab)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x144858)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xfa1742d84d) (leaf 0x3ec3f87c0f71e43585b076))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea35469895)) (.fork (leaf 0x15623445883) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13065927a)) (leaf 0x1ce2bc548a7)) (.fork (leaf 0x1aa1742a815) (leaf 0x1e23bc758af))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21d432835) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x165ec4586)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xda19416825))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0xfcdf225c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1398c2)) (leaf 0x1c22844f89d)) (.fork (leaf 0xe214426811) (leaf 0x1da3ac718cb))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61d439853) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1566a5290)) (leaf 0x1e62d459893)) (.fork (leaf 0x1021842e859) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1b235c6a899)) (.fork (leaf 0x11218f) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x13b66f4dc)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xc21642b855) (leaf 0x1f23d4798b5))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x17def42a6)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1d21a432849) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x108e0a264)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 28 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 36 5 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 39 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x118e2a26c)) (leaf 0x1be2fc4f897)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1e23a4738e5))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1aa324628c3)) (.fork (leaf 0x108a0f) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14d69328a)) (leaf 0x1e22c457831)) (.fork (leaf 0xc217c2b81f) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3646b857)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xe6dc638a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x136e6627e)) (leaf 0x1762bc568ab)) (.fork (leaf 0x1ae1642b817) (leaf 0x2023c4768d1))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x19e32c6384f)) (.fork (leaf 0xee19c2b837) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x150870)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ce1dc37867) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be36c6789f)) (.fork (leaf 0x114197) (leaf 0x102dfe260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x128649276)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xe615c29843) (leaf 0x1e23b4758cd))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b232462889)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x15eeb6294)) (leaf 0x1722d452835)) (.fork (leaf 0xe619c31843) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c698cb)) (.fork (leaf 0x13625c49883) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x141e7c284)) (leaf 0x1da2b44682d)) (.fork (leaf 0xf61742d853) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f841) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1578fe)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xe21b43582d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 29 7 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(inc h 34 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 41 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x115623444)) (leaf 0x14227c4781f)) (.fork (leaf 0x19e13c25847) (leaf 0x1ee39c53867))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1a631461883)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x149e8c288)) (leaf 0x1622bc56831)) (.fork (leaf 0xfa1742681d) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744688b) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x133e604be)) (leaf 0x1d22a453889)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3bc738af))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1dc39867) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x16bed029c)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1bc34867) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16e27c4b893) (leaf 0xffdf825e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x124e42274)) (leaf 0x1822844e821)) (.fork (leaf 0xb615429843) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1101c7)) (.fork (leaf 0x1e61ec39863) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x15aeae292)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xe61ac32863) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23646a859)) (.fork (leaf 0x16224446889) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x13e675282)) (leaf 0x1da2c45682d)) (.fork (leaf 0xf21642b849) (leaf 0x1f23d4728d5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x184f022aa)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17627c4d893) (leaf 0x10ae0e41a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 28 7 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨(up h 39 [37, 35, 103] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 43 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 37 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(inc h 48 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 40 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x138840)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0x1a21442784d) (leaf 0x1f23a4738c9))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x10f1c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x14785e)) (leaf 0x16e2d459893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x6704e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x140850)) (leaf 0x1762bc558a3)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1ee3cc69873))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e42c839) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1776e72a2)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xd219c32829) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x116a2b)) (.fork (leaf 0x1b22644a889) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12c651278)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0x1aa15429815) (leaf 0x1da3ac5686d))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1d633c668cb)) (.fork (leaf 0xfa1d439865) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1626bd578)) (leaf 0x1722dc53897)) (.fork (leaf 0x1ca1b432863) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16a2644a893) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x144e82286)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b616c2981b) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1b635c69893)) (.fork (leaf 0x13224444809) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2bb)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21b42682d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x110619430)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 35 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 50 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 42 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(start h 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x114621440)) (leaf 0x14227c4d897)) (.fork (leaf 0xa213c2380f) (leaf 0x1ee3a4738a7))) (.fork (.fork (leaf 0xde0bc15827) (leaf 0x2023045e8b1)) (.fork (leaf 0xde1ac3382f) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x148e8a288)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21742681d) (leaf 0x2023e47b8d9))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x15626c45883) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x132e5e27c)) (leaf 0x1ce2dc538a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac7386f))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ea1d432835) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1696cb29a)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2644b893) (leaf 0xfedf625e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x122e3e272)) (leaf 0x1422744c821)) (.fork (leaf 0xae15429843) (leaf 0x1de3ac6586b))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce35c678c7)) (.fork (leaf 0xee1cc31833) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x149862)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xd619c32863) (leaf 0x12222408809))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1c23646a859)) (.fork (leaf 0x14224447889) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1418d2)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1b21642b855) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e2344678c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1816fb2a8)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1d6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x109e0c416)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 28 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨(up h 39 [40, 35, 7] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 43 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 37 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 52 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 32 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11ae2e26e)) (leaf 0x1be27c4781f)) (.fork (leaf 0xa213c26849) (leaf 0x1d239c72869))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ca334648c5)) (.fork (leaf 0x1021c437869) (leaf 0x1ee3cc738e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x14f69728c)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee35c69857)) (.fork (leaf 0x11718d) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x137e6827e)) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021e43b869) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x173ee02a0)) (leaf 0x1722d454839)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x20230440841))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1722644b889) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x12a64d276)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xe616c29813) (leaf 0x1da3ac728ad))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d236464889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1616bb296)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xd219431845) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1a626c49883) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x142e7e284)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1e6354698c3)) (.fork (leaf 0x18622c41803) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2b3)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1ba2844e895) (leaf 0x134838)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 30 4 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(inc h 45 4 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 38 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 55 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 34 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 50 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 41 7 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(start h 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11762726c)) (leaf 0x13e26c4b88f)) (.fork (leaf 0x19e13c2380f) (leaf 0x3b8740e71c431853066))) (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c632c61883)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1be36c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x14c69128a)) (leaf 0x1822c457891)) (.fork (leaf 0xc217c2d857) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1be3646b8c7)) (.fork (leaf 0x19a2744888d) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x134e624c2)) (leaf 0x1d22c454889)) (.fork (leaf 0xee17c2c857) (leaf 0x1de33c5786f))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3746684d)) (.fork (leaf 0xee1cc33837) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x14f8ee)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e27c4b817) (leaf 0x1308b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x126645274)) (leaf 0x1c629451883)) (.fork (leaf 0xe615429813) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc31853) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x15deb4294)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xe619431823) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1a22c448889) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1428d4)) (leaf 0x15a2944682d)) (.fork (leaf 0x1b21642b819) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ae354698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1568fc)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 29 4 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨(up h 39 [35, 7, 103] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(inc h 44 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 37 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 33 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 49 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x11ee36270)) (leaf 0x3785f0a013e2684b08e)) (.fork (leaf 0xe214426849) (leaf 0x1d239c54869))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61d439853) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x153ea028e)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1be17c2781f) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x13a66d4d8)) (leaf 0x1762bc5582b)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1e634c59873))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3983b) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a6ed2a4)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d21c434865) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023846f8a1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x13d84a)) (leaf 0x15e2a4538a3)) (.fork (leaf 0xea1642a845) (leaf 0x1161ed))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d636c668cb)) (.fork (leaf 0xea1cc32835) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x164ec2582)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xda1a432825) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x145e84286)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e636c698c3)) (.fork (leaf 0x19226444809) (leaf 0xe05b9370)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11161b434)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 31 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 39 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(bitC h 53 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 51 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 42 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x113e2043e)) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0x19e1442784b) (leaf 0x1d239c71867))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x118a2f)) (.fork (leaf 0xfe1bc35867) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x148689288)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742a84d) (leaf 0x1161f7))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x15623c45883) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13165b27a)) (leaf 0x16e2bc538a3)) (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac738cf))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d42a835) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1686c929a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2644b893) (leaf 0x12f82e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x121e3c272)) (leaf 0x1822844e899)) (.fork (leaf 0x1a214426811) (leaf 0x1da3ac6586b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19e31c61847)) (.fork (leaf 0xf61dc39853) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1576a7290)) (leaf 0x1762dc59893)) (.fork (leaf 0x1021842c821) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11518f) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13be704de)) (leaf 0x1da2b45582d)) (.fork (leaf 0xf21642b855) (leaf 0x1fa3d4798d5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1a233c66851)) (.fork (leaf 0xf61cc3585b) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x154878)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10960b414)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 28 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(up h 39 [40, 37, 103] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 43 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 36 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 39 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1378be)) (leaf 0x1be27c4b81f)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1d239c728c9))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ca354628c3)) (.fork (leaf 0x10c16f) (leaf 0x1da3ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x14685c)) (leaf 0x1822c456891)) (.fork (leaf 0xfe17c2d857) (leaf 0x5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be35c69857)) (.fork (leaf 0x11218d) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13766727e)) (leaf 0x1d62bc568ab)) (.fork (leaf 0xae14c23817) (leaf 0x2023c4748b1))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de33c6588f)) (.fork (leaf 0x106a0b) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x172ede2a0)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ce1dc33847) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13225c4a889) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x12964b276)) (leaf 0x16a2a4528a3)) (.fork (leaf 0x1a61cc2b853) (leaf 0x1fa3b4758e5))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b234464889)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x14b866)) (leaf 0x17a2d452835)) (.fork (leaf 0xe61ac31843) (leaf 0xea1541a815))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a625c49883) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14267d284)) (leaf 0x1de2c4578ab)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1b635469893)) (.fork (leaf 0x12622c41803) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x18c7112ae)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 55 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 34 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 41 6 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1368bc)) (leaf 0x17e2844f81f)) (.fork (leaf 0xde13c2580f) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x19631c61883)) (.fork (leaf 0xde19c2782f) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x14585a)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x10215d) (leaf 0x110a1f))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44688b) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1346614c0)) (leaf 0x1d22a452889)) (.fork (leaf 0xbe1642b853) (leaf 0x1de39c6786f))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1dc39837) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x16ced229c)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ce1a433847) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1005f93f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x125643484)) (leaf 0x14e29451883)) (.fork (leaf 0xb615429813) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1151c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x14a8e4)) (leaf 0x1ea2f45a8b3)) (.fork (leaf 0xd619431823) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x16228448889) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13f677282)) (leaf 0x17a2b45282d)) (.fork (leaf 0xf21642b819) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1151d1)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x185703604)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d61ec35863) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d639c718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1338b6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(bitC h 45 0 0 (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x11de34270)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x1a214427811) (leaf 0x1f23a473869))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1151c5)) (.fork (leaf 0xee1d439863) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x152e9e28e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19e27c4788b) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x139e6c280)) (leaf 0x1762bc5588b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1e638c69873))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x152874)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xe21a432849) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b22844c889) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x12d653278)) (leaf 0x3483905a0ac15029442024)) (.fork (leaf 0xba1642a815) (leaf 0x10e1ed))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1d439835) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x14c8e8)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1ca19431845) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16a2744a893) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x145683286)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b616c2581b) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19224444809) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2bf)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1942682d) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x110e1a432)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 31 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 46 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 39 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 35 6 (by decide))⟩,(low h 82 [84, 86, 90, 66, 114, 18] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(bitC h 53 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 42 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(start h 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x114e22442)) (leaf 0x1be2844f897)) (.fork (leaf 0xbe1442780f) (leaf 0x1ee39c71867))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x18e31461883)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x14968b288)) (leaf 0x1622bc56891)) (.fork (leaf 0xba1542681d) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x13365f4bc)) (leaf 0x1ce2bc53827)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac678af))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d636c6588b)) (.fork (leaf 0xf21dc39837) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x14e86c)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0xff5f725e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x13a844)) (leaf 0x1c22844e891)) (.fork (leaf 0xae15429813) (leaf 0x1d638c6586b))) (.fork (.fork (leaf 0x760d419813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1e61dc39853) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x159eac292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xce19431843) (leaf 0x15222414809))) (.fork (.fork (leaf 0x10613f) (leaf 0x1b235464859)) (.fork (leaf 0x1a224447889) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13de74282)) (leaf 0x1da2c45688d)) (.fork (leaf 0xc21642b819) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c234467891)) (.fork (leaf 0x102a03) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x15587a)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1d61bc35863) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10a60d418)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 28 6 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨(up h 39 [40, 47, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 43 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 37 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 53 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 40 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x11be3026e)) (leaf 0x3785f09f1342584701e)) (.fork (leaf 0xe21442784d) (leaf 0x1e23a4738a9))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021c437831) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x15069928c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfe17c2b84f) (leaf 0x4f01e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be35c63897)) (.fork (leaf 0x15e27c4888f) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13866927e)) (leaf 0x1d62ec568ab)) (.fork (leaf 0xee15c23817) (leaf 0x1ea3cc71873))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021e434859) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x176ee62a2)) (leaf 0x1f22e45a839)) (.fork (leaf 0xf21a433865) (leaf 0xda19426845))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1422644a889) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x13c8c8)) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xba15429815) (leaf 0x1fa3b4758ad))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x19e334658c3)) (.fork (leaf 0xf21d439865) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x161ebc576)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1ca1a432863) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1438d6)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1b635c698c3)) (.fork (leaf 0x18624c41803) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2b7)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21b43284d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e81d) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 30 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 45 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 38 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 56 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 50 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(start h 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x117e2826c)) (leaf 0x1be27c4b88f)) (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x10116f) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x14ce9228a)) (leaf 0x1e22c457891)) (.fork (leaf 0xc217c2d81f) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1be3646b857)) (.fork (leaf 0x15a2744680d) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x13f8ce)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1ae1642b847) (leaf 0x2023c4778b1))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x16fed829e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ce19c31847) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1025fd260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x13b846)) (leaf 0x1662ac51883)) (.fork (leaf 0xe616c2b853) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x15e6b5294)) (leaf 0x17a2e45a835)) (.fork (leaf 0xd619c31843) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ba36c6585b)) (.fork (leaf 0x12e25449883) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x14167b284)) (leaf 0x17a2b44682d)) (.fork (leaf 0xf21642a849) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043f879) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x188f0a2ac)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21b435865) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1ce38c51863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 29 5 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 41 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x11fe38270)) (leaf 0x14227c4e891)) (.fork (leaf 0xc214426811) (leaf 0x10e1e9))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61d439863) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x148860)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1021842f85d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e2bc4780f) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13ae6e4da)) (leaf 0x1d62bc5582b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1f23d4798e5))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x153876)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xf21a432829) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e2744d88b) (leaf 0x10760740c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x12f65727a)) (leaf 0x1ce2a4538a3)) (.fork (leaf 0xea1642a815) (leaf 0x1e23bc758e7))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d63346588b)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1656c3584)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1ca1d432825) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x146685286)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e636c69853)) (.fork (leaf 0x11e23445883) (leaf 0xe0dba372)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ca31452865)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x111e1c436)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 31 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 51 1 0 (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 39 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 36 3 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 51 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 42 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb847af43eb85c23d72176c2ed1ead0f9e1768f5487cb0bb47a943e385da3d421f0c2ed1e9d0c4e1898f3887bf0c4c79b43dd86263cd21edc3131e650f661898f3087af002c79443d586b63b4a1e8c35b1da10f3e1ad8ece87930d6c76643c786363ac21a5c34b1d410f061a58e9e86ab0d54749435f86aa3a4217cce8306be0be473a43b186be39c21d7cd2d149d0eb66948a30875734a443b43a99a5a1d021d3cd290e45027e693809e874b386c5ba43a3949630521d0cd2f01660e7e2988132873b241c6f2890487331f6c4e04395910624121c3cd330c120dce1cd841c86e30aac3bd8ae70edd0dae09b8d2e86d3417c8308367949a0e746994365a0820004821404d9a5e34cc0298425009a04da1aec347111a26121abcd2f026600b409c433f97c22f8c151404187f2010420043379d523aac04ec785013a34d2189cf2d055a3cba176cf4b111e3d32175cf3b1b0a3cf2171cf67038e3da2170cf5905763d6a091cf191e2e35f477641199e020464781400b80163c4c7808f0302ca002c1ac835b1e26048c7618ed31dca002c1ad831b1e26048c78a8ef91df63bb47708ed106ca3b020b2ced71af23b62091cf031e023ae46b68eba80170d9c091835b1daa0d6476383571d6e0d2c753816505c60bac176831305c2002c8fb91f51c6d002e0058e4485c30b847294313866e3972176c3131cd50bae1768e7a85c70b8c7454165867e3a62091c35b06b20c6c1a583551dd23bac76b8ed91da63b0c7628eb91d763acc7508e9302460be41758e731cea39bc73181651cc1048e7418e7d1cfe048c1ae436786b60d6418d8efd1dfe3bb41b18ee51da63b141b2ceb11d52359475543639dda3b5c6ba8ed886bf0d7c72f82a91cc10d7e1758e6286bb206c697435b9d920ae4765435986360d5c75a431b86b20d6c18d82f905d63a147438e7f1ce639d47378e6302c639821adc3551d290d661a58ea286af0d5c1aa833f1d2d0d5e1a58ea486ab3a340018e8e86973a6c1558e9c867f0b8c18d8e8885c70bb41718e7885db0c4c1768e6886270cdc1898e5a866f0cdc19f91f523e638d219fc00b1c850cde1708e5086370b8c17c8e7685c70bb41718e6685db0c4c1768e5886270c4c18d91f323e238ca18dc00b1c810c4e1708e4e85f30b8c1758e6485c70bb41718e5685db0bb417c91f123de38c217cc00b1c7d0bb61708e4c85d70b8c72a82eb05da47b48f58e2c85db002c71d42eb85c23922171c2e305d647bc8f68e2e85d7002c71e42e39c960b866958e468017349c71c40098012376c00542df8012376400542c18012375c00542bf8012375400542bd801237240054007801236ac0054005800a354400342bb800a353c00342b9800a35340034003800a352c00340018002352400142ad8002351c00142ab8002351400142a98002350c00142a79a5a34a469e42a59a56349c69d42a39a5234b469c42a19a4e34ac69b429f8016349400442939a36002a13dcd11001509e6686800a84ef329c0054275994a002a137cca1001509b664f800a84d72ef400542699772002a131ca6b000d095e53280068497298c003424194be001a11fca5d000d08f652c8006845b287400142219436000a10dca17000508665088002842f283c00142159416002a106c89d000d082e44d80068413226400341fd912e001a0fdc895000d07ae449800683d3224400341e790ba000a0f1c8590005077642b800283ab1ee400341d38f6e001a0e6c7b5000d06f63d9800683671ec400341b18f5a001a0d7c7ab000d06b63d4800683571e9c00341a98eda000a0d3c765000506963b1800283471d7c00141a18eae001a0cfc755000d066e3a98006832b1d4400341918e9a001a0c4c74b000d061e3a4800682db1c2400141678e0a000a0b2c7010005058e37f800282c3001c37e800482bf001c37d800482bb001c37c800482b3001c37b800482af001c37a80048293001c37980048263000c3788000825f000c3768000825b000c37480008257000c373800082530024371800a824f0024370800a824b002436f800a8243002436e800a823f1b64004411d8dae002208dc6d50011045e3688008821f1acc004410b8d620022084c6af0011040e3568008820318bc00440ff8c5a002207dc62b001103d6314800881e7151400440e98a860022071c5410011037e29f800881ab0ec400240d1875e0012065c3ad000903261d58004818f0ea400240c5874a0012061c3a3000903061ad8008817f0d6400440bd86ae002205dc1b1000902e60d78004816f06b400240a78356001204dc1a9000902560d38004811f0694002408383460012040c1a1000901fe0cf800480fb0574000407b8196001203bc0c9000901d6063800480e70314002407181860012037c0c1000901b605f800480d702f4002406981760012033c0b900090196040800080c701fc000406180fa000202bc07b0001013603a8004809701cc002404180e2001201ac06f000900ce0368004806301ac002402f80d20012016c067000900ae0328004805300b40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd1c81247019ff23fac7f68da68dff42cc56390b48dfb2d2c6a046fb880235541fe46f981d61b2c18846f79992330c6a046f59a660edc29686968de70e0434485848de32d0459e8d408ddf0e0433c8584890b1e6424241bb8c2206ec2ee4423915622c41514347868e280c69743d784ce099415043d18f3220ba1e3c88d11f90d8e0e2830686b705fc2f5435982fe0c9c0f7431b884634ca189c8c111860a8a176c8bd116a0a8a175c8851326261a170cae715c60a8a08ccd2f06d635ac09e4115898e130c69f400b85d61bbc17082ed06963d2418983d1078e002c18d835906b63ca478b8f2b1dae0d8c08a8ed91e321f9475541159d623b1408c8ed91dae3c6478b8eb91d7604544058d2e82333b4c7608ed11dce3be408c8f0e878f0f1c77083d702463bd21e8c3d702460f4477c8f1100163caa377c2e31ee50bae7c28f830dde0bac7ba46ef86963d141f383f107bf0b8c7b8434b87be1bbc1e78f1106960f4477d46ef9e4e0f3c7858f011e063c9478c8d7f1e2d0f3e1a58ef71dea0d8c1aac2f91db90d2e17c83c71dc50be61e786ef0de20d2c1aa86ed05f11bc619b8eae8ddf1b6475f46ed8dda34bc73f873d1cf91bb673e805f1cfd1bae819800720691ba6836800520dd1b9e83d8a908dcb1b9469791350a6e44ca372d1330a6644d2371d18f0bf2464233ed1b90cfa46da370d1d905be476a1ead1e10012478a1e8c3c71dce0f5436c83591d850f1e1e886e1066e0f1a370c6d91d811b7e2a584868dbb22344f7898a8db33ae405a8eba8daf3c5c78c885110960a9a250c88d13de128236ac09101091b4615c82a48d9b0e441e6836c8d8b28b458a46c19106240a35fc001077a0ddc1b646bda2ea16ec8bb46b58f7a1efc15146b388fa0a8a358cd350d5e388458946af961634d2356c8fd03d22402355c9fb110e23f2354c0ab05491a96881910509962d4c69a46a1847607b234fc2ab0d3e0224042469f80ce01ac14046979a66105415280530935030e25a80c309751a4e5e58bcd054518b669788330c5a1a4641f82a68d1f1004020858d0b0a034405382a48d0f14145c488048d07359c142465d82ee088c0fa4655856205dc143464f848e0212323ca8315120a8a321c5e70aaa16122d8c5b10b660a92320c0d901b60a8231fc5690ace0a8231ccd330846109c6ae85331a5d18c6002810f02160eca317cd351622383c589462d9a5e20cc0d6882e8c5710541fd4629860e0c446d489c08c4b2c3469a46238cf2154c336461385660a92307c84d109e3502305cc29184a308c61382a7108e21246a04607a2ea30ac8bb4605888612dc300cb4f16aa0a9a2f7c415084917ae1408d610509178e2d981790b15178669a824b161a0e0c1d645db868217660db84748baf234c0f98d8f03d9039669780af01ca04e228dc44d0a35017e02f873f1a6513ae34e84ea8bab214c42a8d408ba71de43ff45cd81020a9224ecafd0939172e53b82a28b93167c4468cf108da30522dfc9051bc2240a2dec689091516de5eb8bd5054510862108d328b6b3e7c7da45af9fd60adc7f645ab914211f22d4c841108614fa24fc885093d04ee09d8d2e8b4b2c5469a459f93f61e4c4a684e28b3b1dc42514591839a06cc3fe457f8b8234fa2bdcc191c2230722bcc86d10c515de4448c148aeb203440d88008ae7468c15f91a48adf367c18344a78362129a265d103099644122b5d17522ee30e461d82a68ac31134332455f889a199a09bcd2f1ad204da05ac0b50f3634ba2aed0d721d5152689f82bd2281150e8e185428a8f19ec33245459b8219a2160c2c12399150e16091ca8a8330946118d408a672eb42998d328903228444484808a7f33ac6718d4089ef153427b453d8cf219aa29dc66b1b3a198229ac535106914e61848d9b060914d66f088368a57264c4c6452799d627e46914523947e095c60b8e2b1835147e3de876e8a3719e433245198cfe142612486668a0319fc33344f78d361292270ccfb09c10666311819889eb1f3c5ba44f1921a2412277c90d12223502276d1750b6a45da275c2490cd90b068e382c12391139e4468c1489bf137c69744e592a2253c15144e399e21386446898289bf20bc6f9883089bb25344a582a289a722bc62d41e38f921ffa0eec1e303ba2632266c98d1c162612259c251060d12c647e8e0111fd12b63ff8df30ff912ae0e982a6894b092425244a784c60a9a222c4451a69129633d866889472bf44a687c90edd12864a4849f99e2260a24ecafb0545126e69984251b6a1082212c4251a65126616086b4892f0d04187449587760ed415044878b0a163405385b105491216679898289030ab449f886b10c511fe18c8251061511f644488fc88f70ab443588ab10c511e6121830e88eb0c3c6d1830888e7132426282a488e300246488ceb1a4511b65ed8bdd054508b611682a317be2f7433c866288c31534336445797262e746a04443967e110a229cb8516fa3502223c46908d60a82222c24b1622110e5a182a68883241c6fe8900887f05040a182a4887b3384667866888771a7433044398cc210de23284630541092e69a8b0d04962c4221ac45b08b20a8220dcad916e9105621584310549104e8f491f886cb0d94826440f86ca412a205c3652091101e1b2904688070d9482242e185c23d921f8c2e11ec50fbe1708f6087db) (ReplayFast.packedGroup 6 0x1e6e7bc8f908e070b8c7c546e99ef23e2a201c3e30f5244221f1c3c10f4e43d21e0c3c10f4a43821e0c3c10f4243421e0c3c10e0642ea1e0c3690dd242921b4c36907820f8c201905686d30da484743c18f360f043cf901c8f371e2c3ce90068f171dd43cd8ff28eeb1bb43c58fdc8ddb1bb43ba8fc68ddb0fac3768fb687d70f841f58fa087c30b8c1f08f8c85c70f641718f7a806f003c00682a900b2125401b48098a662eba383c91904661c1a28fcaf90eee0aac4a187950a3d167615587890b391fee50388788e532ecc39447f9976628da3a3cbb30e8d1d1664e87448f63341452a46e39a0a28d2370cd1717611b3e68b8b588d4f345c529467d9a2a30fa1a9cd1518ed0d461a98350833b0d4c0ce41978d4e065a28bc6cf0a2d0b5636782d485f30be43d8435f85f23c1c1af86e31e3d0f6617c83d90dc23c222b9c5730cf91eb62b987ac8dcb1b943d647f7a2e2460a3fad17323011fce8b891808fe345548b247efa2aa458a3f6d123081d1fae88091148fd343fc88a47e7a202444a3f2d0ff22251f5e86b90ec8fa342bc86247cba16243123dfd0b1218d1ef61f7909886cb40441b247bba0260d923dccfe91ff91ede7f48ffe8f6b3ef47e8400b80163eb23d9c00b1f551ec678383d885f31ec417c8ede8f633b6c77943d5a3a20f521f8d1cf07a90f9e8e891d487bf473c8ea40d781ae3e521d8c0d71f25002e06b800b1f2d0d2e1d88f7c81af1ec41ef83f107ce035c1a58f468f630ec47c047af87623dfa1ead1d307a90b068e282c08cfb46d433e47ada36619f2395d1b10e551eae8d7872a8ae746342b946e5a31615ca36cd1890db114de8c38536881f44c4207440ba25e102a2a4d12d0a921b9489c45498a9245123d4d0f10f4f43743d2d0cd0f4342dc381d0a10dd30da484543efa0ba0fba1f6d05b07d90f9682c83e48dcf41541f1436988061b9c374905306d2418a374c6e920e11b9e373907e86cb408c1b243dba0420f6a1e4d01f07911bae80d83c088071e7c20186eb20321c0c81446eb8dd640da3cfd0030f3b3fbc3cdcfd90f173f0c3bacfb30ddb3e741f5cf8907c30b8c7bb43d99e3a0d7a171c6e305c60fac1f08f3f1e360f62171c2e31ed51b8e78286e19db63bba19bce6f066d104e736833687ab104c1ea86e123bd0f561ea91e68827104c37186e123b91b8e1ea91e48ae715cc8d086e3232d15ce2b991aa8db31b648cf86e323291b662b991a88a6f14dc8ce86e3232514de2b991a6881f103c372913c881f15248a4440b88161b9489d440b8a92451a203c4070dca44da203c54922850fbe1f7840706d241aa203c6e920f10fbe373908687db0fb41f7836920d10fbe374907687db1b9c84243e587ca0fb41b4906687db1ba483a43e58dce420a1f1c3e307ca0da483243e58dd241ca1f1c6e721010d961b283e30e0640c21f1c6eb207d0f6e20783db0e0640ba1edc6eb20790f2620583c90e0640b21e4c6eb20750f0620383c10e0640aa1e0c6eb20710ec61d883ef01ae3d0c1f243b185c63dba1afc35f07da0f8c1ed8f4086bf0b8c7b6433787921b6419b83c106be0ec437645338a6614dc69744398d3210e23b7c31702fa0a1237ed103220a1a9437e46cd85561dd43b746c59a6a2d1c36246c192161b02042c2ab011a0212341c0010d9905a6156855102e605a232ac2b102ee1a0c32a46a1889a19e428d8da30cd5193e02286a08af30ab42bc460f855602c4042460b8556193a2e9cc23184a183c305418d855a072c0c681688a4f1f1c2e944a38556147a233c2ab09450026004852686bb0cec1ae434d868e0d3221dc467087511e618c84788dab038415580af089e093c36a47878fc224e41b8413d9a5e012c017813c8f0b12fc6b584b88f0320046f488068ee30c1c6c8830a8edb07c46c081f28ed719ac6d18664826f04dc09d448197ba1202066c2b90199001e0038a0c8917122c69a4769800a29b2369c2df0da51d9e5898d348ecb2c3c69a4471974211c20c9c88f1a56064a1b6c00106d91d8e05a8d2d0f3d1d865888d348ebb000c3ae475f855a05a2244c4891a6912362468d34891f123c69a4493892634d2248c4911a691d6e15580848eb30aa401b43b3800a0eca319c2bf0c6501e600180788eaf0ab44314361800e0d8220fc41f1a651d5616f8d1c884f109c6994753883a34ca3a8c0091a4504d609a8d2e826704cc697474f906a34ba3a6c2ab0edd1c8e41c8d2e8db720bc69743dd906634ba1e7c0090db50d5615882cb1319035e1ee80d71e42048c78b8f191e4621146978f031e0e3bc41aa8ed701da3b620b2ced70fbe3b6206bc723079e3c0c7808165079e3c0439180d706aa3bcc76d83c90db20cdc1e0835f0dda0ec47368d571cdd05967768ef102ca0d5206bced701ae3b623a5c2430e930cec1884741970e1f3c1d243cd879a0f4c150409f813a027a39fcf9912263e6a39cc557054104e609c8d2e872b242c1ca46ad88821ab448782a68e6f2d245a88d408e633224396cc5b1c311bb63768e80879f0f3c785467d8cfa46f2395c67d23751c8e1e78f0c866f0cdc75646d98db23af238fcc7f18b51c761418d87050d1c5e30a86031a7d1c568cc8c8b23351c460bd80bb05091c3e859843321691c367f589991fd91c2e8818b4522091c2610c86248e0f248411d82a70e0b00141524703a04e))) (q (ReplayFast.packedGroup 6 0x29ae1c0868e94d30c9c13f4a6782ea1612197c32f04fd07ce0bf81f280d30dac0348132921b34bc0a080a9027122ce4f6890c8bbf177c459423b9f323e6c119823b0549299629880b309691a4641e8690812b07bc04a81f0828f09fc04d8282828b05140a38d3e94c703541524a6193ea226a52fc5e50de529761be858294b705f450cc03f04e7070c0f7427184e609c42c249cf8cf6273a244cd35013212243448dbf0915285e69a844d0cfe122a468c2bb054d1fb669a88d10ec91c5650b87ec880f286450b84068a6f1c5429b4549942e15223d7c4130f5d1b9e49486e687cb24a41f2478b88260cdc3c5900a87db24a41f647bd92521ef21d8c41307610d2e209834a85c70cdc20982e281af104c06b43c1866e24a420983c121e50da619b841312520da23d0c413066e1e823bac413066e1dd21f1c3371252104c1f14703866e104c3814a59866e104c3c5900487d7104c19b83ea87c3104c19b83e087b3104c19b83d88247104c19b81228ddb104c19b86ed1fc11ed600587b48dcb1c5437245738e2a15ca3d6c7150f591b6638a86d88fe328643f847ef94321fba205ca170815103e50b9125081d295e50c915094ab28648a94a53831e1d7a527c9cb146d00d60f7803503e9073e0e581cf0541293615285b106fa161a523c30d1af60c3a521c1d703b20a82256c5f703de011c02484ac947b31846338d40947334bc0ac872f0c59086e697853102720dac0578059054105b64a2894713de223410d82a3112a05b41e34a3793ea22e44e04a35808e0c9c41d49e7970e279a518c03d1125135e7f582cf1fd9133e26784d71a7d0f0e6448c5a877b0ef41e182a0891334d404c86890911142634e8508945f33c4446898a94573c644228f1686bf34d486d84cb06bd28a60e8833906192896216842f1a7d0e3620a838d084d288e0be8a22937f1a244df4a23808e17dc0fc4a219a661c3c8604a1f8e1e42f250ec2c10f56150c50a4a1b8cf609442f54277930a381c4c1426d84da09dc60e47b38a662e8c3a9400b88261ecc00589b91f0d002e1d8800a9433452c5ec914c88273cec0bf8f3c866f104c0248336942f44a42889126942b475c1ea47d58faa1e4c3a64a0b81a6070c5054a138c121772503c73f1ee9217644089191209088e0e18a068073013c01c875881d3088c42e40df81d2037c25d4a119a5e1f543c9872291bf034c46f4a0f99e22f4c65e4a0d8a662e7c25f438f871e13143c24241848230723ecc7d50fb20a8a476c927111a23b4176447b854616dc445847a941701645034a09979232f2503c03b0eb123163a781890db5067e41f819f10091c6e41f871b118a280e6f3880093ff21044218d4093e734d41c189e78f061892468cde90b49206e697883d0f1a1d3a251c7930945203642089d3100d15d6406881b11a215d24eec9dd036e0c221c9c39306d914462888b911a69137e697879909bd021e05280868483090460a49e181720a924efc90b11020e724e7c69b0cd923ce19c88f2938b242c153490d921a24024e1d17d22fe13b48b3916a937f02644b946859fd626847f646818bea1a1224cc68109311a1634286d286bf438c17cd0f72215048e17c812306bd26f685e89bba122429a4dccf9904563e6a4d7d10309b644124d6c883183a082c48249aba2b645aa4d4cd2f016604ca4cfc3c7111a24924cdcf9912423e6a4cbcfc11f9108264408905041226324c8c881131608244824975835e0a9a4b9c17d04fd257e33d866c92b7050c6974955835626324a9cfeb134a3fb2300d1030c0244120d5c1b103561d821b0c17d0b1506f62d281bd0c49056e0ad836084bb096c12e82a09283093412782a0927b3e6448c8f9a9253413c1c1905090cb21943ab4927911a32241e3892583222412488c73b1a5d23ee4c9889c91f31d5c15148f79a5e0d0409948f5a1f6443a043c0870eb523ce0e8830491e331946378d4091db1e5c4c148e999120f1a473d15f22da45f2472cc8d0ea1237e18e85da91bb265415348db868634fa452c8a1114a0a8a46bc77b0e9923466f38804919f1ddc3a648cd860a363c18541eb841a07ac4c543dd8e4637bc1ee48c58e3620fc40248c39a5e20f43c7874e9177094445bc67f0cc522ce2ff85dc91631e0c4eb87fe915b22343cc8cfb130522ae4e68898913f20f43be8802913b22144c5489b9392226645189c0912f07c46c181f68a331a7428c4895916e22cc15141c183820a82449c3fb1b5e0ffa2bcc8a90af122463bf883d100514ae442852a90f3272445789c090ef1e344ca8875931a37fc4c44873984e30a41534863808a1db239cc5550e7121860be85f707021bcc6e585828ff31fe463d485f872e0db242ec17903e9216e33d82550cc5216601f883290af0de41b648558446089c239418b83161d7a429c5650ac60a8241dc5f702fa20e60f68d8d03dd20de1118227054920d6075852909f520ce1c085f707f120c6058860b811a182a417c32702e207ba3e9c7d30e9920a65e78bd1054508865c485111a69086e10d82211829209e8879111099643dc86c90e2904b45648b44407a29e44ac203481fa20e446240ed0df21f1202e86f90f28f5342e4867436986d2428a375d08d21451b9e37586e68f4f3fc480247a59fe2402a3d0c6ed1fb51e7e7e28fda8f3b3f147f043eb87d63ed2171c2e31f21) (q (ReplayFast.packedGroup 6 0x34bc02e8118965319ec34c845f04a219b2514c68904fd1cce3998b2891e728a46b988f298af27ec6974c558cee1b4a629cc151c4a305a628c9fb111a263a412d17922f6181c8ab882497ff45d48bb8c3b17fd3136069830b068e31264468904988f05fc2c24c438e66243c4804445888a34d2620c005054d298649d8a60987f0ac41424aa3814e1632222caa308892fe639a8b94974334d459f8ba0914321cc5208c1e90db04b409788a110da221c5fc4c35862e2b4a619c2b5055e34fa617c8bf062e2c6218dcd33084e357418d4943927e250c1514c2d9a66185c02e8752984b0d1c4f7847e956f144c55b4c1395a61c441524c1191161d5a607c935141d302e64485c718b5301e5c88ddd112130160598529096921360e18036908f211c426856a94ab405c195901481af295406b8c031f1d035e06b8fa698073e647cd8d971f0d300686590c908a22ba469a4bffa2ea1a048bb4bf9905223e25e8c9fb17a1032e699838b097e032c21240c184fe03041404bf386fe160a5f2c3470a7227c25f0c79911890e261c4836c97bf10d445b4bdd816a0d9c59b853109692f6e11482251a7d1d363bc874c97a303ac6974bcf854a184c04b8bcb80ea2c0458380cc8adf0f5c58a875e861315bc1844bc599ee1d425dfccf1126a2ef66668a0897770c5c4a0830691f733c449a88fb11ba262a5dcc177046607d25dbc2ed11f92ed639d8b9497671f044e04bb1a216443438590ef10152ebe18c8641060d271664489c5114e242239ec28515a602dc20a405f8e7a017c6974bad911a322460a4ba788a22b9469a4ba1945a1fb25cdc5031a7d2e564fd83c697231dfc41e880489bf34bc5d484de96ff3fac1658fec969334d42488d6709252cd65468a8f09b92c661838d7706191ee633d87e28f6f1ee43db8feb1fda3f8c6d38fd495f32c5433c876a8fe30c6412883108b5732542d5418d82ea06323f7ca7b15f11c5638a87f0881f103c3f843e5881e1fba1e4c3c907c90ec61d88fa694ab035c7d447f194aa1fc252bca5522c10fbe2a4910722390fb61f6892907de426a48fc3ed212d246e1f690948a93152452b440ba242102a3efc0ef16691bf62658d350c02247c48d86fc8f8b03b43e28d2e8c33186464d8d328fbb03b43ef8d2e8af703b43ee8d2e883b15ec6998c1d183232641b3841c958b1a4c5a44393802a0e4a560c3cd05421ce45604a4f8f82293a538c5250a6614c45bc8d2e94732b7458c4a2382ae28e24eec32714451dce4e589dc8a7b2f4c5ec853c88f704c423d46838ac62b12340c5c514e115562aa844b06f21a0a111c0db0445153e49987730f121d3222ec50d0d010e5e2a7845d072e1afa1d6c38307591e6e3d7879a96f71de4233c79708cd2de65c387c316e92dde00f801908e5174e2a085d313a6200a5b9c347067609da5b8ca8f151a0a8a5b7cd2f027635dc09a4b6581fe34fa5b0c7cf13de25244554b5fa23e102a5aec73b11f92d665ec8bd30cc52d4e02d875896a317ec3694b4781d62d1a5a4c2a305da221c498886e968f03b420d439390a60e4a59ac0f1054121be4378756966709041534b2b8d96199a594c90f12052c9e66e8754920f06840c48906963b290449382a69637094458d4b19999e2c6258dc31905052c6649a8a9e962b15642ad82a0962714b427d41399a5e0cec075852d02712c4618b828288f704bc096893108f5106e5c3841a961f038407382a0961b1c543f74b0b87c20fac2da89b91f0d2c265c38b74960f019c0358282960b442c581ca57223615220a7c14f108a34ba580c07300f60a0a03ac06f00ea0a0a57fc8031bba20124e2c90f13892bee45789cd15ee270257cca91150a10045128d3295ef251c4a282a295eb3c6478b814f145634ba40fd0b31b7a42d2203c81f080d2bbe574844d1a692bae54683128b9729f42e547e38cc6371433447e18fc61f842db4ae19a5e2e8c36d41f783ee35640fa49898f2226944c48dfb130d2b6e45a8c8917ae316a467c9330f2e233a56bcd2f067604e21d1cc8707452b1e3e4877712662b1a56ac1bf03860a82569c27f00e20a12568cfd50e1a3f7c7fa4a158f7a40343e883db0aba0fb43f290950e2a42ac3f790c10fe6435437290e7058243ec50a910f0a86447c3d5840b11cf1b6452a88e6959f45f436c4acd844e07e24f3cccf13cd2b2e4f38d348c270ac43094ac98cfe19b2485c90b11022412563caf30f2e1d32562c45906ea0ed41c946df8d120dfc36f47019ff61c047ea8fde8c47113434e8622860b0c346b98304958721cc60e44219a660c6c6d984208a6b14d46974ac18722112c42b4abf854219043ac4abd8d0a254c1534abb81c22ae22bfd17522ee1af42bf462b863a07c21fdc3fd1b5a0fea11cc5e50c5508d611a82391a7d2ae6057875a94e3170c1528c3914e12ade2858d3e956b08845ba4ab3a23e45b42058ab194aa457a555c39b0f090446088810d04fd2a9e04e8280954b36b42474aa38efe0a9a550c7e30fc20a8a54fccf319792a6e1b38784952f1de451382a2897312ec6d984b88b9b07d401a85cc952b307c6fe8c189527272c3c187fe95172dd41d28638951324ec6678cbc950725246788cbc94f32d544398a7580061354152462b877218aa537c53114dd29ce0ba827e94e3000c1534a6f94ca12d405a84a094db34d45138ccb0b49) (ReplayFast.packedGroup 6 0x128a6c2c0050d2116ae39d85aa9b0705d43af4d7f89ca28da38cc719107e1e026bec94b1af7221c3ab46ad872a0a9c39786ac8f2f251c3cb4d79910630ec5cd4d7593de2702650c9cb19420c5c3144d7380922d926b0cf871ac106560ca8802937b427c69990890e1e26f2639c8b5110e31ca6b8cb870ffd35be5258d1e8f2f1e5c3a64d6d86821be26b0c7031ac135ae221877f0c5d35a604e82869acf191c69947d38ef21e543e9468788021a1c1fe4d65935e0a946b1d10309aa44124c8c2551aad1b764c886dd048225d44c14d618b6a281c0764a1fa13e34cc84990a7143d2eae5d5875094eb440c88289af14ea1802490c779094524663af828b050911165d0844483cf136c15241a7944e18920ccc91912420a9a050cd2f1a66069c0f38c76813f027c0c981990141357619589cd1a31356e0af815d0d221c8c6f1881a97533fac1658fec869f0d340c98197069d1b6e3488a230e5e37bc39141a79a5e34cc5d4873b0db6069c3234d5782e21d7a6a9ccfb0745061e6a98805030e066c4804d538312068448048b788aa22da6a8c85d121607d2691c17d16150b3e1678d231005339e4ed89d31a81313e20a840900d9171e6738c4f151a2a3c2e785c715ca05f45858cf109ba32f2343c0490d0d353e18a83310619353688184d12209352e6188c371a8134ae69582a28a571e4c2954d4990a20a9a467c7c9119d351e5928cec9a8b24cc2514ce784a2339a6a1c40d0822105415c8069068e2c7269eca27159534ee61c82a681c713f469f840101c613ea3acc03f0eb210441fe4d0989964362412d16722d62092673c5d10b9e1ee23d5c7ab0a852d961fc83fd01e62d92337c66f0ce634fa659c68b19be1612600cad9173e2de2585c68b1996161252acce7196528566008d09142903b667380ed16150cde6008ce701da0cda3d4cc010f511e2e0768ce70f151f5e60087d68abb30042ae42e381da0b8a1e0cc0101da339c52a83c086d303b467383688f4303b467387a08eeb03b4673877487c7300467380ed14aa0f8a381c0ed0e0529660768ce714b10fae0768ce707d5048e07681228b6b339c2da46ed99ce03b437647b599ce1ed2005cce700163ef47e942c19a120b022a1cd090a8534e660090d29a6f339c7dd4d3199ce3ee265bcc0121a90106200804101a2184a5c7c04911c607ba191c323044a07d2390c721196e1002390cb8f0e421ffa696c17d0cf6163a695c5b71116305265bc511196d34a6441820d1735349e4418c29173523764c988dc9a4b00fc01b4d238a220fe2690c1730ebd347e67d8bac9a3b05f433d8584943b1f3c4e047ad9a121eb450e4d1b8b5e3f5268cc17703ee02dc1424d179fee3f043cf473197a61cc23d2c7a5079134560238d1382e634462fb81ee945305d45144d0f81aa02ec152487993e224bc43c43cf882a224a0c2c52f079d05ae0c2816b0ebd34362fb83f69a1705f451445ef950a17ba40fd09d103e427a684d1bf19fe4702380cfe50e010b3e4018ddf100d0b2e16782cb0549341e6518d058d3233fc5d64d0384a21ee2680c173031533b669a8ad9170e1d82673cfaf04a63ec2672c67908aa198a670c45f0d3a328e651866099ab055409a4549a2161522668c55b0ab21f7a363c69d0d8d23be022843107f523ae47588ef04813336558916c95032a0454382a28a371a7428d4cc991721cc20e4c33b161e0c2a0e0c1c903811e9e3d386e684730a94021823899870e046614cc586762c3c4664cc38cf2163265fc2a10c8210dc3074cb780921ffa2ffc5ff022932d625e8d6f097d32ce076823b15ea2c2a658c33b01d6233254ac67b05090d862a9867b06c1098e11f8263152912262878488995b2e9447243e1962a19ec33243d981da34bc7808a2b07c105961ec80ed9dae3b640b280ed1a5d32ae11e82571529157e34e855e9953246c85543618bce0d82653c09d04fd329605884b48d8f154c363845f12bd328e6e68666994324dc49c82a2993f154c3dc4c9d882a0b1451246af9a6a1abc70f876487b30f640918a2b1e05326e3ef852510d52a5e04e80990ec91fb669a87ed152e18ba64bc32b13662c62649c8c10ead2e6e60d8e13183922b64fd88ac86c70c5c128836280630e0c1c08412805700c401583fc891334d41c08488969f20144018aff00920cac0f744fd89fa2e6a139c03b04e5234626a8b4f11a11a8e1cd86a314c9279e1e48ff52011197e32f8657060d112e22582a0925309443658b1885cf0b9c35d86c3046a07c22a4cb0322b5122e18b817d0ede00d40fa8ad3016e16c452e82a48827279c69a440382e616120c7c48b00e6124a0b4c18f02d10cde52a8549082624a419b840322390f2652a83c88dcf295437343db94aa0f6a3ddca550f750d9652a836486d329541b44c9199e22eb2647cd35199e1892248cd35054a11cc1bd849091a323441524081810201fc0fa487b90f61d5c0fd89089917094418c8b188ceb19d436948f38d9223ca640c9fb111a1e3413b4ad79a5e02cc56b445188a22ba469a4a1594aa3f3c3db8fe306ca265c50a4a9f95e22a7a036c4bf00da12d2435c4ff089213ea0f9c86b03e523de697805d11ed31fe0be83171282024413f4c77826204bc39d8bb698e72f344374c6d84b21194057808498bf05ec2d9858a98bb1c2c87749979ff21c04386899698b3)))) (q (q (ReplayFast.packedGroup 6 0x345a044c17d01121a7444682df15222a146998c0514e20c5c64481ef007e029418b82df03de00fc0448c891b6622345428d33151a0c5c061846508c610dc1568b710f9219ec58a856f1a5a0a5c615876f183a24cc4c088d681871a745388a8f032d0296537867b08ca02c46d280c3014a184c0308288832f19ec6d3866518b62c5415582ec832712fc25d838b0d5102260be82df15222a146998c0514e20c5c0448c9119e2303c59a8367197a1a2c6658b0b0b06346432d864d1b69022618b82df03de00fc0fb8101011211942318437033a02042b74089862e0b7c0f7803f03ee2a445428d33180a29c4546808907c20c5c16f81ef007e07dc542888d151a2a446448cff183a30ac0c980b70cf634b45f78bf11941064e18b81f70202322408e861d0c42065c4468cff183a30a412081ef007e01246998b870326133c4468c8919fe2fb460e44cf98b60bb415587c90ef220143488d2f1632191426743e1862e0b7c0f7803f151a32241f08a851a660c5c16f81ef007e29c45468a8f1912369a1f0cc5b05da0aac1f0408994de347433d82ab0b062dc405c8adb011219146da80a50716019403082a5155212e26d9ccf1166a31566658cbc833b3224684856f0236064c30e819d0c4d2aa603d8288899f18dc3af82a085bf2a445428d33180a29c45468c89117e070c0df8c5b086e315416f8c55191222fc62d8a851a6629c45468a91151e2e1c0be82fd111a070c0df84371a66301418b84cf0c8a18d467f8d1d0c6e307456a8be717d20aac5628aa904fd133e69981c3037e10dc18b8db31b4e029216fc17d01110b1680483c88113223418b8c89194604746828cff06ce307412083af14a20d4c5f6826f14de31d433d82df0b0603ec2e285c3054a133c04482c5051136f6152841507652aa604e8aa89b4f22346d340a594de19ec2c18db5071602941524db781121d6a6dac4bf00da298a6d9c88d062e36946d3c67b17da199460d8b1506ce0aac25a8ac500ae09fa6d2ca6f0cf6160c05d85c50512306c02b8da69ab3017c5ca8d2e8c1f02c430780c301120a92683c391096932863b782891596024458a4c55991222fc62d8a8d150a22346488cf1166a0d9c60e8241197a09bc1d78ccb198e31d41a98a50989f07840bb8c4f07f93016022843107f91e867768d2f1e0228ac3d04b67850a1c445b347ada2da45f436c87ac96cf34cc1598613082a0e2c2124b338bf2316a052c089014a1d6a523c6370541151e5ec8bd30a8d038e36580e28c6f0e441b644cf899e029425e41098d1a042425f45418d1a19c4333453b80da1052251cbc11bfe33dc2a0432986523152081c3b70eb200fc27483f881c7040c25180e31b4a13f45468a8f076e35b46978a851b56094418b8d5f0c36117c2928c8915ee36744908b71062630444458c5b02fe2fac2fc832303ea307460d865d040233fc1b383110a761094274863689fb094418b867b02fa17dc2c281f50ab6156410084fb8fbe0c42081cc89094622e45b38a8d151e2a141e287cf01c6117c6d28525062e09446d58c5b0bf213ec081441d937a34e2081c8b91912316c3e7845f170e107444689ef11ca367437c8335120a23f44cf811f00be040a27dc251062e347433d817d14b62c542c181f501de03ec1888ca109f6047c05f876f021613f2251ca4701c60c5c128830701de03c449488b5117a34bc1288a8d16e21de42518d08948f038c18b8251148e36ac6448c5b0bf22ccc100817d03e92cce07182511b563224494841c8c6f105403686370d1a2d4451243ff880235641ff4a9b962a257a2a0cc67147a15046748c1c94df19ec0be85f7162a16124bac68d00d9038e6d88c8901c625d2327c64f120925d645f81b704a2107669787c308be22345ca89fb120a06445b3881b041233fc6788ca2841326b459940e39b62084c45f8c8918b6038c6d285f916ce2a3454783c50f9e22fc22f8b87111a0c5c57b89ef120a35d447281c3052608544e58209192236741b38d1d0c9a29ba104c52501d621ac128888d120a17e422f8a9b111a23f402f890504ea267c29281d310e6107460d8cff19d20d9c3338c0517ba28f4345820912e92a6e68e867b02fa2c5468385830ede2b4c32780af06ce2a6a6d8cbd9178236b62fb8d1c955302443124a9b9a1e12f24bac6c5054d038e45f8da5170e32240758251036e23341a3811f066a0cec4cf888d11d2241402f8dab18b62aa41e28e1916da2d9c47280e3166a33c44c58983135a25d2071c45f106a140c2fc8dab04a203ac64481030cf605f465185830d1a03ec071410398ce040a472ccf711c9040e13a888d01d614941db886b106a074c2818873083a306c67f83671536199c2128103144936ae5ec8bd31a0536a65f485a49adb0c5c1288d6c8e6f170c2e282a483a71dfc31781d30e6e08544014da786ce12d2494c317125136966998a849a132c543dc4bb1a1ca43dc5d88d0922150c9619281f09b43222c4374d9d97823672130c2611a01303e6678c0e9b3b332c5414d9b88be141406e84fa8233017c08c4d99886e257a533c32d0a2631524aac67b14cd1ea666e8cd71a810da61b4870f0f511bae4ca895484af1bac3d4423d84ae08f460d4d9789c21e446c8ccfb163a2eb26c7c93112660a8a6c5c0f901ee0fe26c4c12d1a55361e0d087fc92eb09044ba44a389ba) (q (ReplayFast.packedGroup 6 0x102a652c6cb1949374e18e81bf1a2935d645c8d749ba31c347fa44178742104420b83fc937b1a4435a880487eb43dc4de83f48a770e6c29d4dcb868e11d26e4c1bf086d370e78c81551e2d2176298885c9b832a3c5468ac49b7f2b5458c4d2581ce34926dac2350549340615e8bda92e30d0418841b5836a34024b7c8dd12e225bc1204da7917227bc44686dc9b4b33fc6788da188be328a0d0c347120906260d0818911fd083e1078d2e9b3b31a45e08c5a8da345d48bb856b0b8a170c3684d9b8baa1ff26c6c0e101ce2c3c0b9856e9b03223c60e4d5b95aa0c1a686c0451a1909860da82609aaf097c3658ca29a7300fc1fe4d2d8b861632192c2250649295e52b916c994b14941db8d9a988f222c3ab886f188d0ef61db83bd03863292672cb1519c9157e12f855e994b099c13283d7162a329268bc9311b4134460bc85c514ab16246e68582943f3bb47ba8a1f0b6a001452a4257a11234cc84f870f04ad0ef61328267077a117c2fb810307ae2c5431b41098bee099413384950212118c2ac8636821309941eb8b0f0211329621b8636847b08f41d64195832a1ffa650cc3b0d012ca63658b2898af429c1a440a5814a16bc7fa46598cb218f413f4c4f8a9a340a626d103220a312626884d91a7d30a60238d108d9b09442b285630d992dbe15d82a48e5b0bb43964b678bee28625b2d00d07b5218e54d88631ac91ae651284248c4f136c31343298d72140c1944b0b8a9a16c46964ad182fa2a52554cfa31a61056e0ad83f894a708cc2eb4a478d260bb462d4a1f9dda3dd42da80ed127a1b5a0b4c1bf02d125d64a08d56872712541c9485d88ca287a3c4c0a909b612da3bdc17114a5158633f85608edb03c408447598e0e3e6a03bc0770b36164c20246cd8fbe0c1a302c465194910162fb8d2c87ef1dec5544393886e0e4c1504349a17a34e212ac0470c55083e1a483a083b7024c20a41b9934a26120adc40507ed02e6124869d0a8d02563c486cc80ef2a1403b408984aa0964150407780ee29ea035c06b00f612e203bca91012a22fc05c8db100ee011c6998089064e322462d85f914ce0ff420681db0c36083c6c681b5037207b421b8177189e10543468c9d02b628920edcd33008e17e41fe840d117e36c41938c89038625d469980470bf20ff4206842b08120fe42878221180a22fc6d88c8903b61d64124869d0c260c9c4f7888d124e21744828233082a0ae404980ab054e0a24302823d0ed925d60f6817702e2105421b82b9189e27bc446892719fe08223b6c68b0b491d665478a8d117e27bc446892715ee241436e823319fe1054036846508c62b5204ac0b900ee022451a8a91117236c40238d33064e322462d85f9012a1db453383fd082a10243ac85f91a66036c0844759905e103421b806d0d1a2c2c4f78c488173022418080771a6602e40444223906e25d45ed410987761d6205ccdb1008e0c9c45c83c30bf22a44417809507fa10242088415081a09441818223086e01b40438645148d02265428a7b1a6602e41288077064e011c0be8a350bee07b40f78273117e06fc21b8109076a12543208c6d010a0c2c0588088821317dc33d817d008e36ac64483f907fa2b44110850f081a1024346810918b612fc2c18bfb17ee13642d24ad1808e299c128832715a22c2e1fe8409081a08cc11b841516ca04740364ad1911a313462b8904817329ec1288077064e32240238db102fa19ec2fb819703da07bc54788bf037e316c21b8a91150a0ff4699840d081210c405c888d151a2fb46d98c1d19fe369a05cc5850b06191405c4aa992661f521b8c93306e12a6e88191051aca13642688234876710ac1d94a1f815e12d246bc9471241234639b91768f630a046c082828f5b16d47e5462597f62fdc312474384861dba395c5b50f3d1b168819105135e189a359c78d1ab5150e39585428d531a7454d465ba126429a313cb5511a118863bc872f0a7f0bb435944cf9606424488590a721ee128e85e83f59a72438a1f0c0f5020207d21a8c5f707ea07ba1a6ca1f1a710b7e29f8cbc835734bc41e81ab0e450a1e4cf82088113047c644808883a70c5c0db81f6833b34cc1c5842b0849038e5d48005157901de03b81b7062e05f410381f681973e647cd823b0572066205fc197162902967e580a48113040405f861d069a0d44313407784a229ec6d88a8f01c62e1c64480890f9e1d0445c8b751a662a4462d85330bf230140ce80e31b6202243a08d331522322445c8c5b0bf230145c387cf16ea22e462d8a8d15222a3c5c3888d13de2bdc50e890511fa267c4e38077089a032c02f8a8d15ee318463387cf170e33dc25181d3172e09a443983a90c5e306c3a1877906ce1ec45b883af19262fd436240cb983a08245f48be7037901de5478af7117227bc50e89cb111a23f402f89c7062e36742998c5b1a662e1c16f869d0196184c143817f02ee324c1528193054602ac03b892116dd0a1e14282870d1619fc04e87610c4a09a45f484a318390b7e45c888d13de267c5478af718b617e429986dd19fe296c0be8da6833b05f433d85831a3a156c5468a9111721f3c6d8888d13de2bdc18b88fd133e296c6ba805f086e29bc4e58b67050a09fc56986dd1a1e015c67f84ba817302e46da4197862e296a061cab1235a1eb2044c5f7011102967ea8ad11fbe) (ReplayFast.packedGroup 6 0x1dc07987690f2a028408183c5038606fc22382ff05ca1b2c12f88b919120edc5898b8709fe316c54785f7151a3014056825f117227d41fc841714de19ec1558527093d02b605688b918ce318420b818713ee2794378862f01fe1de43108b9a815b29bc568817d0cf602b4309849f0b0604e40028d791096352234fca851a6518864448b70830f2a340c3877916e214fc44489248a4f204c29f44179a4e1e2a1fcc621030d0f161728d2f13ea097c6448b87150a2e7c2fb83c51a66230c5118c0507f22b440be867b0c26160c24f80051af21a421fcc25f1a4e1e2c15380050d3d040e05080f305fe0bcc3b487f9149e03cc5c38a850bee2a4c6998049082d028607987d30bee1e546448077136e1da436587f9062e1f74050876d078a301469789b304be2e1c5cf81030a4e288c155804914de0fe469384ff0f151fe60798939126e2dc23e9c7950d961da412f80f300ee0c5c3ee8d2f0fa6040a36dcd2f02b21b6a3c5c4430c5e111404e877f0d162c4415380050c25040e6448d2f13ea1e2c45c8b9f16e217dc4618a23055a22240818447041233f46778ca28f1734bc6998d67111231da1e4c78b07911f76075874a8f2b322403b80f3151a2a3c20d88b919f627bc4468bad15ee24144d68b1d165e27044c7826d13a2271c4d184568ed303cc03b8c891b6222e44f7892719f6369c0b646b9917227bc493816d1b4d14a65cf8b7489fb2c5433140f39b6203ca1fcc5f715220fe2079c5290d9603cc0db807719120c5c49484fd0a2e09446978347060e1f145cf8d2f0f3233ec40d874f118a21cc5cd8c1f110a290434846b5836e145c0be820103a51a7e32a867f179d1a1e3e487cd054514a66d8807719f62eb403b8c011a5e03cc5988b47062e176a28bc31704a20c3228ac9ad1b2113861218cb0893f05f42fb83b715a6160c13f8711013a1054343448391da23ea219c20b182d0f1e33d8972877b1e440dc428f862e097c365867b15a20ef412f86cb01de03c458a8669051e198c18681bf088d0ef64668307051e06fc0e184471aad0e8e58a8d1c86bb2d0c3b342eb8b6a1e72127c33b04be23320f0c7c916e103ce0798a7a82131b2c1d140f3821203cc03b8c8903c2042436580f317a601dc127825f196234bc28f8ccf17a633bc65e893f16e1093e64482eb077907860f086cb04a232c434e8251062e117c5428d330a4a0edc1278a8d1a5e1f0c5e9807719de32246658d27090613fc35a843311122cdc60a424f9b5a17dc33d817d14b62b4458a8c0515a6160c30980b11a1e0e2c26041e184a21b2c5e983bd192203ac4948b37119a2a3c45f834703c2127c6cb410981e601dc6448bd318022e1c12786530211093e51c824e83c3052c26e410997a636cc2fb8d1c81e701dc6448db104a203cc22f86cb0a8204243658251191214a40758929119a22fc1a3811f066a33ec4468c5b078e2eb46a985f900be0d9c6998329076e1ae2084c45f077a1a746ab40f381e604241ae80d318da011c6d88077111a354c699884d14de33ec5d68b2119122e6c128831703c1120e6978ba11a4e1a443e18b9f0a6a2ce459b897f18a50ef66978cfb111a1e644fd8241175a26145988d290d221f0c29a435d80ee3004697423d811a2c520f0c17d0cf62fc45f78a9704fd03ce0848077191230045c3824f0d76046c03b8c011a5e2e1c08482511b620c5c6448cfb111a052c6a98bad173634cc1b38b31164229c45ba8b470f922a445b882ed055a2b6c2fb8c0501e633ec6d88bad164232244468b9b1a5e094418b867f0daa08f401f8a6f17ce349c5f48b17013a1dfc13f8b1d03c2372a079c0f3007e10dc07f8d1d14de05f433d8ad10c8a2ae402b869f0b06343c260424f9a5e0c5c1288b19117e36c467d888d175a2cc459b8b750fba23341a3835d124e08244d28ad081ff2f9c6d440f39912056c1fe80ff01e6187428a85170c3d08f633f8db1111a354c6998cfb175a34bc1288317191221340ad83fd14de120c69381471a8504260848c8900ee1e5444688cf0296093c2fb804715222a3c5b883f90b6e2b6c287823c82131da408443a384be32c2175c0eb0a521b2c22f8783191233ec467814b05da0e8c0a58cfb10d60edc6998a4b05d50e8e1d183bd1a66292c17543a3911a33ec466834716e6249c6a3879104121a2c5ac42eb950e34aa084ca8d0212322403b82eb1a5e0cec12f869d0bee1134350855b0ab22c3c5488a851a66105c1d0803f08222be41ff848315710bae3ca88cf151e2dc42db888915b608f45908b23182908f65cd826f0bee2e1c3c18ced0ece337411e87f918e9042664480770f06233c0a5824f05d601dc0a5867902110bae676868b0211093e67d8b211b122dc20a5ccfb14922f545d6410980ee233c697814b02122f5c5b84109919e0bb44468cfb0bee2eb41d18b371a662dcc5b882ad1262311c2ac8b0f119a093c56a8108829701dc46782ed111a33ec6448d2f0f2a17dc5c3878302361aec5488a8f150a2dc42db8d2b1a660ab44988c4717362cc459b84e1130e1d5c2ac8b4716e60bac4b7899502fe257410d858310a21a042e087fd029635ca3cac8cf1b811da603b8c0108be375434e8d568d6b01dc60084ff0d6a2dc43ca843395220ffc5cf8a850a6a34cc3488433167e29045168c270ed1375667d879913f6223413b42f985f2))) (q (q (ReplayFast.packedGroup 6 0x1ac05081a9023a2dc20c3c241075d0476050861900d6171c0d48ae305da32645728dab18b617e41298ae90a820c5c4468931023a028430c806b04a606a42e38ae915ca2b8c1768c991b56316c4468186823b3474651817d0cf615645688cff023a03d452a8ad304fe02ec60e861d18761a0439b861f134a00d416a8ad505a6018405e88cc830f328c5f68cff1839043e5e984e280d701ac4f78c99111a02845718ae7112a24142e385f71b62332462d8a8f04ea2da45508d7503f6103414983c300d627bc2e380a115ce2b8c44a861919322b946d88b69081a22344cf86dd19ee241462d827519d235d410a82931a820af41288a8f154205fc18b85f7150a34cc6648a91180a2ba45f58c1b06ce061c08d86bb06022ee40fa83e1046e34fc338828515a6042c0878dbc87870f0c1d5440d81422b9c0358ae3112a27bc516418784a222344f78895133e1b7467f8ca280d732640508a8315721b242fb8ad9062e36c462d8a8f150a2a84699817f143201ac1a389fb1a5e14c40bf867b17fa1614537864501c202bc42e8419026501ae18b8ab90c322a0c36485f701421b2c6d88a8f154205fc50c8c9915c62b9c3968a91150a34cc602909f2112316c57291ad15b2445c8c28da315d240044468f7506963e1c7c7899f120a2a7c20681fb19fe180403586c90d9636c45428d330e1e427c5488c5b21de445c8c28da322ce14c40ce8fd51eea0d2c06b8bfd0da2455c53780e10daa061c86c823b15521f4a035cd2f1e02048c37487db062e05fc50c870f21de459c7ea8f750696035c33d8bfd0da2455c5378a550fa643643fc809110ee0a24153806b01761c1255cc0a115ca094455c834713f6145c4668d2f038603846844ab99506186464c8db104a202845748ae5153e33fc6514aa195ce0b842db8d7a953f22344cf81eb930607ac4c543cb879618da541c0a1117a22d41704a2f84ce038446644e399e222342718a2f133e07ae0d781ea94c305f40fa4a5b92a6221626b87588c33153405086191976094c57486990cf6199230cc61911091a4e1dd8d388c3302845718ae705da171c30c8a8f16e2291c3498bfd1af51b3636583170d9929661a38bd1119920be02381bf105d292e699909f0e1e315a524c9ef117228b23a8cb9d19f227f43a841eb983a09040f582a694730c5c4a08b189223244457046859a5e3c0c34243d58bce05f4344858e85830b041ea4a2d9396287250fc0a902751b6e3d2870c89ab055c36d44d189aa1342205d10b081528561af840a940b303447f49f7923e42aa4f2d10d081502862e380a091f3225447c41458cee05124dbcdf113191dfe0ea81b1130a263467f82530ccd0d763bf835c91a3332c46846859faa3f047c38f751dda05943748684932b3c642ea8f1689d719fc22684ea8d0b287c3cf868492ff02d425e4363838a0d8c6bb851692e71a2c66587e292e3094428044a193ea1284446899f19e21e341044749862e1d221f8c88d04810f7e1ef83f0926f220c60b46058d3a18123a4cb0f0e91245e1288317161e25c2280c44d0a01245648a89171a8122de45b8dcf126d166e2d1859b0cc125be6e7866292730edc589486d893e1a0c1eb46858f4e1a1426b886d1e323c5c36b8155000a2ea2235d0c10fb911a6234846b0fbe356a492c45f124924de22a850090fb19dc2898b50850719fc04c8282828b19c40a24869979a2514434887d1925249634c866089bf34bc39d89fb09bd23ee0db851691db06dc6b644d189b613446da48e58ba20282468cbc31505233e2e880a0918b054402288c380a601e2052cfc11f921e7405247c7a1fa443a09ccfc10eea1e9c68d8138858732741618a248f2f1f1c3cb48858a9a36b2439c177046607da436cf750f4e04e44a987598eb23e623bdc1bf0ef5213656a847483333e640cc8f9a8ff72cd454f456f802e004c2b746b38d6634ba3fcc015001a31fa3ddc131129621b20c6c551049a06321f6c7bb07d90d961b283ec8f7b1eec3de43e786ca1ef2160c2c107cd0f7e16083de8faf32dc3eb47e1996e43a23eeccb721cd0ec61d88d3681af035c69b43dba01e0f6a3edcfa51a611f4e0058a1485cf0bf417346a984921aa23cac3b71935097612e8cbe8ef709143bd478b93fa23922fec5fd171d1b1e12486c68edb153459447698fb6298236fc021003a1b7a1fbcae707ed09862ad82608e432f1c68b43298bf60ca2373c93118e51ae63bb8d448d3f2814656457984a6325a067c0cf18d9149e2fc8c0a8a2b25145e3888b0af10ea602f83a8875705fc1d543af86ce0eba1afcbb106bd141603d8d0e814302842c9859b0809127e0e18d2481f71cdc52a40f581ea03ec52a444784b2105e046827e882333ec28a440d9912017c6af853e87f3352c8bb43c58cf6198a050c0a114f50e161c2836c878731d4172c7fb18f9061e0518db682732964373413791a245d2081cc3122ed0286050820702fa074a079c92f1381028605080f300ee040c3f0857b117217dc0238c8907862a4454283fd1a661f6c546842b081a10446978aa111122e6c09c8137087e2fb46884103830e36c42fb8c8900ee03cc050804702b614140818b8916ea2e7c54883fd082234bc069833b0741061e6998a84827322e467d89ef124e05b436e410399f61ae207fc72107f902b67fa87a4814303cc3e78db10d3e) (ReplayFast.packedGroup 6 0x35d20d8c1d503622612524c67b04a21dba4e7cd2f0f862e7c29a43b18656272c183434b87623e6406b834b1eea36547cd460f8bf231d21d3c049074d091e123860e85af367c16b46318c6202923f7c12d0fdd245e0db89168e93090c3a4465d8492273a1f5c3eb0cb9073e00881ce888704b422149e193963572468c3eb11a111a66e3846890fb24ec52745b5939a16d238ac1c50e290ac61588d328bd31f042f44181801e06020adc3b902b5015602a8d32865b0cb443e435d86ba34d24dbc92f149115162a28660810f119413380d9010d1f5657e87d492bf26dc4c544198a6610620f9c9a503e51e5e56f87969233025c35a485b803a006411d46f78046007c11d46bf9a6a0dec2628b4880132e94642800889f3162c4f081f485bf1bdc16f44f382fa17dc37942958cf6257c18b829487972dac1e58a6501d634bc5428d3309e613e435f87df055a216c3ea8b7085af0b5c17789188d7f0e4435f4a679a6614ec1cd842694cb03bc0788b1494c3334c66c8d408b7b1054274cd33084a357c21343cb813a13cc27485bd0ef229845428d3309e62dc415687df06ee0f2a530c0ef01e22c522decd35070216f2321c68906f2190a159c73717e60a9213ec2b304f929062a582a50b620dfc1ea48a182be056464488a08efb1df440349e1806a2782140c2b7050109f604b827c945b34cc30b805d0f1630b250fcd2f0a6204d2248cd350a1e010c2484a0d88be355a3d8c4150586025c3d8465584860c5c32a49c1802e004421b869d0969062e12181cb02ea062a4cbc2510cfe051a2bbcbd7191215da039cbc100e525de2188d0c8fab25343ea471b97161c6a46dc221171610021c4c36f0711121e152837d090d234632e82c4919f443458144ab832a12aa07fc6fb01fd01ee04b807b0f6122565728b7890ff13141c58a0c90cb2b943a0407180e201ea268c4d909a1104e69a8ae50825213624e8bbe828334bc0a08a1e8d1f063c34747ef911223e2321c17d0c851f4e10382050ea51e960b882c305091e8634e8a648f1736e420f477586ea125431b472186560c743ff4715917e01ce6448c5a80cf01cc03384ba8bb30c742ec46ff854212540e746f5926235ea0e7c1cf16a51ad669a8aa5091901ee69a807b154a1ad2376cfc91fca265a36ec31d10991b6e00f8019015211cc25d46b78f062e1c40146b580f601c424645298f8614a21c3c05f0e760e1a332c39b00d919760b287af1f1e2aa47e586ed1ba2029231cc67b0a9a198a2a4ca750a9118c63ba86da87f30fe48ba45d1811a174230fcd33083e36ec212461d9a6a1d6c04e8b870c5d16d6195817d03dd0f26678878d131d02960b287af1f1e2aa437485b5014a3f043ba83c91a361e9200dc0190036007437a46198d3619922d9c17b0b66161a14ec06b053917a64fa88aa8ba305f453445b995d22a2a2b7c1750bd5150612b880a80ff023c03f8a548a0b05e452a44e395461612221c46d182110661b38aad0ea5076e0bd81da81e727c407942b188560ac2206cae511a10f862ae87e487871de457f4333871618e2197cae50875045e35b8116858710ac21882c285930ccc46d42c385920b0a158c38b084d0a7630982b105490a5614a829d05090c8e4e68bb2830305bc0c0856e859b272419742c9859a0b2415242d58b7218ca12cc25901090b2e3cc8443148233ec59d42b181262f2a111c2490d3a19920ddc6950309056e2f681ba822f17a4533406b856201aa081c87f10c903d6081917480ab0154218842080d705ec2f54065991201ac03280f515ce056c5478aeb128a16dc608852702fe045a100cff507b507ce4d08c410595056e5738b708237307c6ff8c1a81eb23942fb80f4822f084c103831703e903d605085c7191201945718ae7062603d45e08a8f16e2316c57b8bfd182103d6035811b1abe322403280a115c62b9c1898a91150a29ec5478b71180a16dc57b8c1102fe29541008d2f0a62067416a8a8514f601ac08d8d5f1522028456c8c8900ca03d45718ae706262a3c57b85b716e230440bf82011a5e14c40ce861b0f9e387c57489cb0f062a4c07f8049036e10b4204815b03e607bc08b822285ab0c5c33d883b007e29bc12c8c1285a72b4c152420195ee1f3c4f889c1036e28b419581f51432080453782510cf60c44030827e823734cc54240f5946a01aa032c06b00ca185c5428d3280cb01ac07a832302361b2446786bb15d22b6457385f71b62019462d82d315222a145b88d331116357c6998317036e1974128867b02fa04745f68ad115a6306c41b841506ce18c416a819c86471ad403542d58a422f6a169c72116e10a4e5af8714851343043eb41fb9dda34bc78087a114561e9c386813881eb07ec4728ae715c60bb206fc54d0d321992032cda30d760c5c08d81b71b5a17dc0be867b032e191458a811d01ea2954191820108ea01840328289021634fc06f87ee846f1bfc844421590ba2c520fdc6b500d506a62f3811d862e2982035c11d014201ac0d482530c322b645748ae315ca0bb40fd831702fa19ec5488a8514f62dc469989311b5a17dc0cb8ad104fe191458a8a55180a015c28284b883f7174464c8bc118b6149c5428b6916c631846338d330f16223433d819717da307460d897719d233fc1b3876b162a217469789ff0a690476050806b035204744a28b70823b)) (q (ReplayFast.packedGroup 6 0x14bc69f45458bf204a2288cb8116e9141e34c8ac889eb1a642a244e595ce24820fac05f0c3d026e04d80b703e90dfe84f891f21561efc510855d0fba43ec3f58b0d0fe6443c5af8ab122da45f436c857307be150c29b917922d6456c581910b06fe43da256c5f90bda316a250c9cd115e2872237c2a711ba11763c8898e88271e5c5b8440595ee35d2113c023003e05dc41b81d2819b089c0e940719a6a2c0404b807101990f76697884317321d3a1bfd09106fd0f561ee8d2e870b33d44fc8c8517550dfe52590e285ff322469342fb91062712174c17d006900160028a8f151a2bda079c17b187d009e69983b70b79001600280271a5e039c0708b14804f00141bf80050ab2156c6e682fb05d203cc01385710bd22d9a013c2ff0af6009c2da8a3681e715ec150806101e605f413f437f9a6a27c41978a4f017f17dc6e687f9017d0cbe457832285a70e0c1c0837d08260b4a181c17d185103a62fb80e8859b34d423986b4800b001454840e981d221542398045112d0146697805119a9034633c8460800b034469a868900090a562f28a12800b00146998a84800b29ec0028d2f01d6038407380d106060bfc17d82e9059a001469782e905f60c0c06880e701c222e414a8a8e859b26dc1978a8f1a6a0e143318a8d09ca34d41bf866d19fe0e045708461055a2bac5b88bd3141e167464482cc865f2a3c197844d1a690cbe331832f151e2a342728d350702063c3368cff16c60e045708461055a32245078b7117a61674166432f865e13d21c2c43508de28a21bfcaef0cc60cbe3b4849c852b088469a845d07021f8c2268ae10cda0ab434a849d17a632241678401052a1e92167c5f90bca316a166cd8302ea223c60e8bef1942161a14acd350cc619b40c7893b19fe2ef4535400581a234d418182fb000a19e43f14005800a34cc54242718a1e011c419400581a234d443e8689000a0bfc17d857b05d226fc685817d013a025c1c085f704e227840ad4271813a0e042fb841511b62d3a0f9c5e50c2217720b7caf10a51010620085110081056e40382ce81bb012446c81ee80830ff402486fb1001001602080d11a6a0c0c17f82fb05d2037443e8d0b0d1205f4030876f02b625245e980051a16025c0be86890bf20de423183850b0a163c634871111de0a92002c6890ede342c04b809d02fa17e4477838109e6163c6358bf70e22065c65e8415054a0a845d383ff000a34842888691052a12b44d8882282b7025c34485f918e231a427c837f04e1037602080d11a6a05f42fc8843108233ac6718a3d0de5010645c82e90606034469a857b05f60bfc06e8a7b08ba2f4c0f985f707022f4c0ad85df0bba3224306887d09421a241ea876f02de01020f9cc8918b505be2838c3281bb29ec2fb8d35070230140b789cb01b905be2fb83811a161a240be80970b62163a06eca8f151a35fa068c9b705f60bfc17b82e9059a34bc37c830301c2039c2028d3301a205d457040d185f60ba433d8ad304fe0a1404e82fb05fe0bdc17482cd1a5e1be4181816f065e03745c380e101ce15ec45c887903ee03446c681ff054227bc33d8b87055a360c44787411a2617dc0228049169e1ffc483857903e6262c67f8cf10cd116e62db8c10880b21943dc40d18bee0ddc2028065006a0a9406280d10b720db243cc9ef115625143a0c9ef1156251c5b8416f85f60bfc174874102de1d7c04189b715291d061668d2f01ce038415082fb05fe0bdc17486f906ee1d0443284630c6e34ca3a0c2fb06061ee2197c2fb05fe0bdc17482cd1a5e1be407080e706060cbc3a08d3315c234843dc8c0f14920a5a411c9a111391e1e6c282a4859b0c0c17d857b05d22a1469989f1059a03cc33d817d0f7209fc572806111ae2dc42fb81970ed30ab457040f3939603cc1fb88c116e10b3645789cd143a1ee416643cf808a2b321cccad309f10b364a8894f16e103de04c8a29158103762fb80d31a5e0c0c17f8a851a660ba417d80db01b219ec1e7867b01ba034c697830305fe2a1469982e905f6036c06c857b15d229ec59c88af086e1f8c156817501ee2e2407c8b7504fe0b345b8893b0f0e208c1cc43cf8cc619b453d8cff079e2a14699857b01f22b8468a887914e50f3e1e78ae517a62a221e7c3cf02ea2b821e7cc2901ee09fc15083771b1503de3af876915d60a1413f808301ee0f3a59cca851a66374c5704b318cf21bbc1c08c2b0b1d2cbe1b3839b19212ca61bf8d2c963b0e044bb4b17914a35ea588cbe316e12bae0ba8017011219ec5694489891234d20dec1bd0b4a2d341534ae1962a0a8421b890f86ee18da230c69908c10d8e3648362835f262c0d7898290730c5c41c44418e5e243c2204937987624da56fc3470682249a0e7c0db007a073a568ca8d151e2ae621185b718b52ad636181ba955b229c094cbd31912316a093c129024e1c5c0dd46d3914e322462d432186421b4a2a8c1730aa2162212ac1b704a909de67f888d04ed2a961328d20932f33ec54f438f8132265a051c699089a0e3a045c08b01461d6a1c6c38d05492a8e27f8ab486bb0e0c1ae4aa199e62a824b7c96f0ccd2a8656e8bc918a92a4e1cd853109812a2e45c80729507229c0394a698aa61b246814a65908e0fe206ac0c701aa160a403c049100d0c9e19389be83271a740c945b398be36bc2d941d59292) (ReplayFast.packedGroup 6 0x11cc25c478b9a6614cc3c587b28f5b1eb47ef44338092225a175c2eb0b5d07a60f484328f5b26e43d6484f9a6a124c58e847283e7113400b855903e5211e1a487e0831f17dc69a8679070225dc0c789c88ccb27dc33241a9a12206a2335c7ad05d5053e34c854d0cd504d669780a9029e04d20d4c91b0351207e0c086308807156c20144939a6a0e0433c84928fd734cc1cd853114591f765e3886e8e97301454841ab849606ac153473d95ca32f2383c1af17fd1b1e423856b109e0fe2332c70f08d516be2d789e68c5327147e086ec8bd342443f5457980be27b2093c553024d12de25b8dc509790c4e15183131821139e697834118b1114e21b8460889f179c68e444b99e2139a224c44f08950dee6428bc486471e7c3958af50eb10b5611882d485d30c3c6c9830a85a71a64332424982ca0f0c7ba41a988d61f740c5c81f214d03fe0e782a081430c5c17440139a5e02cc1ab40098d92097c1dc80ff04920c8c1698013002e155c0eb818b1b06223c64488b90892188c3e7837b127634d457288b9000a06a45e983170e960704491891d151218a469780090142338c4b4838308a6323a191c32301fe092449d87cf113627ba191c5e7032d0b4e2a9869d1b3107be21589be81ff29ec121800501fe071418b831081ff188c69a824914420ce416d82f3191203fc17982db0bca0ba419185e912a22dc207fc0ff064617a44a88b7081ff1b1c3e78579152219ec18187cf170e17940be81ef00922e440d489f5048603cc44c873d15a609fc16988110e0e027407f89b51201288669780050e9707143a54a1d907a1c1a506c42b06fa0ff2131c26319561d9a4bfc3470d5924de34e8a0c8073076401c442980a610a2311c25f0c4518be36485530bb910b6699842d0a42109a2dcca8f0b722dc2124c249193d0f5639183d512fd15fe69a82e10c5d053609b814d0afd1f6e60b89371a7505960b28aa90fb6300c37445e38bc6121a509c7a704761caa502c2eb13ce0b14501c5af139527e66978f0114561c0a4f6c05d11f9278634c839b10b9169e2d3875293ab10dc4a7439f80ba0e7a3a6c7c90e99272e7ea872a8b0f162c6d785869393330c2718a6290671e6c3d6873f1ee91ed63da883285c7002c3ce87b7138a2722091c12305c51f7686187dc8fc3430c3f047d7a1861f5a48fd0c10fc11e4648f87909237247c85648a992361e423f5c91b21590f6e7fb83da858b3fdc162434b86963f3a06bc0d71f991e7606b8fce8017035c00540ed81da1e723cfc0ed0f3d1e6e0768fca82cb05943cd47af82ca1eba3c2ccb50f091dd63f58d34871b0e346994733802a1cca191c8a9064507ce00a8774824f0ee40f941218242049a0dec1bd1a6918c624a8ae087d70fac31847ef82621fba27dc26709f524965728c0e81bb05fc06e490f876a243a068c44d01a1134e22f84d29233156c55241cf8776073a13bc69d04ed19762a6865c8887252c221450d95da24621c5c01112490c7e286831e80470e2c01141cb801e2baa0c0c1cb03010dce69983b706e520ce3db883293932d941b2483390660d92091c1230f5d27167ea870d0bd924be3cc8cfb18a10dee4e4892f0f9e0dea4dfc37d0df522ee4a2894716e108be54d822f0462313242fc0c909f10b4633882d105091cce429885e89670c5c259447d992a1cca0c8c47d111224140c882088383179c0e085dc80d70924035471f992a310c1ca82a68e3b156c4aa4089802a003404485d08e0b319438f46bf95ea370c38286d6817702ec2f5420f9a5e01741074449920a27ba010cd3508921afa00cc02100320c64309809304861c7221ac4351175001e4ea80068c471b2431146198cf6153412486189363117c595410f9912043a242c9fb110e12124a7c67b01bd0f466978b9f07a11bfe150803f0dfd13ee00a80130d9613ea492c01506ee29ba48cc94d124114465c9851083a30ee40e881f28647253c4fa8322920f094428348db9812281246bca03100923068818b4b2209141e2268506913b427c699870f0fa122662f3817d04fe02745a746b186fa0a92111c67b04450dce699852506e502164a08084898b34d435887610706348a24bc1b7092d031e26280c700ee34d23c2c4bd0f0a02d467f898290fb34cc54248798d161d821e1cf870e7e0f0a42ac9d7139a3f0480088338dda2d92403c7cf1ae1200618b8d5a8e970c5c3a547ff928a324a04dc17701360a123f5c47312320a923e5cd610f3d19d667f8a9e8bf7271c4e88d408ac70a14569809b054910e600b80110ac610e218fc31f0d7617ec33a47bf8cf6153433447a587ee2dc23c8c7bf0f96207c85547698f2616da3a7c2a1086e341a3a0cc9517691be629880b307222702374c1650dd11ad63b383831965198e64488b91665198657a8dc316de1b5a1e1cf8f15510efe5c387c907850db61df836c89e327b4278437b93de2262011c023003a0dea30fccef15ba32f2198c331067a34fa2d2cd3515b21692308cc191c52305a306c6990a9a1a8214ac3b9052917b67f18ff88bbf370c07145bd96ea2bcc5b843d19a5e27ec1e845b5884a2a422ceccff09eb2f046448c1c88a3249427a86991a6a19845c3845116e9163e3bb87d48af72e145be84ee8af32b945844571970e2a3c1708b7489a711442268b791a690ece63584d286f711cc1bd83b28a5f))))) (q (q (q (ReplayFast.packedGroup 6 0x23c21afc9bf1a5d01a65038eed0f5e3f0406b824906a62d8480087b5150a1bb45b2889d213e27dc2ef88a721de46148ab916717a632244468cf10e622ab460e9089083a17e454890911202062c33d83e506be132c1e5844d222e0dfc5e98cf1114e322459a844d07022a4455685f9111a30745038b2f15ca29c40c881f30e3a34bc58786d50f4218c40878059068e01a42f7804d0e6e05ec52a437fa1b60dfc8ba85c50b8623bc3ba435f950a2f4c644888d19e2229c546818714a219f459a8aad18de30741f88705140e2cbc398916716c240048c291571f823bb469a90d915ca29c439e8cc106be21bc4a984d70d0230f21afc35f04a22ab45b0853686bf445c5af8ccd0fee0d7c12b87a703223c0c3108a071a5e1be428b46219faa043c3e589fd132906465c38cf119122f4c45387c313f614345b88c070321145e28b8a4887970f2c413453787962db464488a711a6238c47088cd1ae20d1c3bc862112090d4e1a9831702fa2d9c2fb82510cf611846e4848a86a70d4c05f84f286a729ec8778a071dda1ebc7e080d7049225a480087b5150a1bb45b2889d213e27dc2ef90d9046e1e2c69a8ae504a229c45e98b2f19e222348b383171f0e3dd4374817d230a455c844841d2122062c1f28685062e05f45b38251078e117c1a98b150c9a284a1a9cc8917a622346788c1d0cf605f42c38c3115ca2cd45468a0f030e331c52883530796183c29b4685a22e2d7c33d8a490716333456987f706be095c28b8fd50d0a22144fd837f166a1c1a28bc60505222b5428b4a1380ae12d24b4ca8503a9218634488609137094423041d58f9e07544e889ef117205f45e98c89111a33c439881290cf6198c4828a8d032e09d43078c790d4e061c2d0825108c2073c21b4187830e32422d0c5990b42162a442cfc1135e358c50c8a1290a3455c69a90d9046e438c3c590f7161a1eac5af87b7199a2c143fb9103220a26bc3728b5511360f7a2f1cfc104923f247c38f750dd225a22efc70f05110c8e56985e2815b3f047818fd51f0e3bb47ba86e90bbe34bc1248fc91fbe02b4191895310a2221250cc86f16fe29d2503cd3315091c0e6b582a68a6f1c5425943239f823dd47c38eed0dd214dc1248fc91fbe02b426b83228bbf1cac503853687b73f0477682491f923f547ef8f870e0508067e08eed04923f247ef87af01ae1bb410083db0bbe1f2a501cd2f1e0228ac3e54a018402280c1ed49ed9e0628140768f191e2e2bd44258758936b2b544da482990521cf2381c70312d126d650c894109151c0e38189e70bbf21442ef479f936a13ca29bceed0f3e1caa1f5c20109ae27b2191cfc11dda09247e48fdf064605740af89530a6d0c8e7e082491f923f7c7c386e90eb20c8c1f545378dae14da1f5c3eb0bbe02b24f6c20107b6254c3ac872a8f3f24f43cf832302be1b5a442cfc11f0e02b444283ea85d7071418b86890bce026c17549bf862e36fa175c1c5062e05f40508ad3148103b64b489bf05d6281c07649eb98d6229c62d49d98d96270c33a49c9929a1374522846d192a112a4e1c0ef01e233924dfc5af12d126e605f84f2936b179434481970ff21ce24bbc88d192a1cec4fd84b092eb11b40f544f995aa13e24b4cfd51fbe279c52d8a048ceb094434484b30ff2070c0df8b1517bd18e6128863919462d6433a42498f5e09223b8cccf126a33c439e410382060a9a325c64b0c8a1dc246fc8df1469244604386308ce727ec48843218ce60c8246fc48911be0fdc23d8b7092a32e7c5f042cb973e2b64165493b98d62a0a0c2c61b03090dee5008ba506f506161a181848353461436c40c3a11206a406144fd8cf213f2491c9eb1402350246fc9b711be34ba48fcb8513b22c9a48cc68b19d9239e0c0843e909327dc8488901214e2c341a487f3031621223fac3ef0f6f455c3fa4573a2ae15ca2f1c5f70bc5030e20e80c28ae71edc4e186d90e6615cc160489b8e662ffc56740c3a1c61e2c87b8b0d0f56030a091c9b90245030e3f98b5f01851fd68ad87f490931b945af83df11ce1cca3fad1570f6e270c36c873307be15ce2b987ef8fee1fa4276916687c7456c3db433787c6443419b43efa2160fba3f4cab10fe91ede558916e8f5743f4888478ba1f61fa23a6d0fb2221002e00587b68dcb46b43724733a35a1eaa189c5b7062501d6007897480e32c1c03a8070845b2bbc116466597461e2a14ac4630e6504ae095812d16e104be0978131162d04962a582948243049409043d3825e1fba01cc3d3007117c6573874c85ab17c416a40ed8f3603b20e7c1bf1231003600681ce888704bc22142378cca08da3cdc1650f3518e612886388247048c5544825991222e462d46c78aba1f9a2a1ca6510921b1a29bc79f01590e7e057839e880f2a140e88d3286bf459c877835f10162c0c8ad916b13861b642b983df0a8614dc8bc882522ea45dc44d8406879323741e4491d839e18c248ac6cb104d062e877818a90d70e6c8b348278a4a0edc435480f901e21d20c5c827031643ea480d0ef0fd21f9487d84cb21b206a23f0cc8907e1062e48f818b0fc11bf635288c10df9214678c88511e2d05ae2b2816a913730ec2e28a748dfb245437e48998cf622642434237a13a34cc4fb8236815702ac26484b8913319ec62f486f9fda26847f5423788d608dc0d447b3889a) (q (ReplayFast.packedGroup 6 0x6c0b681df1492094418b8b19038606fc6178cfb111a322433d87b9086e34245ec8509145e347c1a38b37037210420e4c1df189e006c0e48d2f13f6077c1288c89111a33ec0ea89b9114e11043e18b9f103608245ec87b883ab459c503870f1dda1ebc7e080d7049205b480087b50dda2d9484488a90036072426f909f19520a24697879913f63e1c13e81df04a246148ab8fc91a6a43643858c0108d61f9c3e18b9f139e135440d856b048621bc49e8a05083a438c3e383e50fe61b941ef87330db245f4666840b103a095c67087a71faa0752121c2cb0d2107260b681df04a230bc627801b02da33ec4468c8904a219ec0be838b062e292413f8b19037e2b546628063145e2d641a383bd050d05b60b689ef0796128445d416d940e27bc45c81df0cf6006c69a816d048609b40ef89ef04a22a14503852d076e22e4644888d0af20d340e487be869b077c1a9426d8f9e0944546841b08262a3c57b8405055a221c4af832b138e274424f8a4907160f1c4d382a108ae018c64186388487006c69a879703be313c12141c98b46169a0b6c01b1a6a1e5c0ef84f7191233ec121841302da2f5c0e44243991227bc45c888d120a33ec0a58d2f0f322fe43e0838507ba2bdc2db892f050e09b44d185fb146d077e00d81df069a34bc1af824304a215341b485071a690da65bd8b7086bf252c242434d862e0d345b0824304a22c64128867b078e0e2c56a806308c10d762218b7086471534128867b02fa0c5c191434d8486094433d8317078e0e2c186806308c10c360be83170bee26d20a9c1531a7d0c2e1a385788487077c00d814b19120c2c00d81df02962a3c26e82510cf62f4c6798c89111a30740be8317149217dc569827f1312328404e858b08ce156c2ac82ed161e090c4cb430b9a5e22b42cf84dd056f0bb45fc4243868e27bc18541df8036077c32e82b703be19742318242856f34bc5cf84d28567121c293838c848719742a68243062e1dec3a483c700c62b520efc01b19e62f4c6448a8f07e2077c00d8bd3151e052c26e8cf30391077e6978b9f0f8627ec0ef8951103634a415341e598de229c19d8c89111a2dec29b85b91196241448189e900be115c5a383a0839322346448a490bee0adc0e488b913de117420841df8296137449741d59dda280a0e4c31704860cec1278a2f1632039c1d1837715a901a669a8b87026e2ffc1ae874a80373f0477682491f923e1c03481c903aa0acc0ef81d500d22a1453d8f871f823bb41248fc90e7e2d848008a0504fa281c453830d093e17dc80083b7072e006c27080eb1faa2eec7ef81e513ce28345d4430d861a127c18b82430d462c640df8436861b0f6c781850d112a20ac5b88c890d550ace4308d34839332240e4873f114e2234278900104a2340c5028bd90ab6156413e8c5b161e06820e4cfc11dda09247e48f871eea094437487b90ab615640e4817d191219ec45c89ef062e2a3c5468af716ce10dc1af41c9a0020c5c2f189ed039228ac78080ec84fb3bb44fc41df83aa0d344308d3483ab01a45038bd31912075453d8aad0bf22a440ef8d350d120e044468cf1183a11340be88ef0b0617142e1877483bf229c6448bd3140e2b945388b6119e22cbc80083f10a6e34bc78183db0716145a0eacc8917a601a45428fc11dda09247e48f871eea05f4374834d1a6a1a240ea888d19e20c5c8008c1d0bc628143a182430caa09f47cc885b05220acc0ef830c869b3bb45e98069150a281c5728a7103aa2cbc80085e31492145c14c89c080d32a1484f90ef230a455c5038eed0f5e3f0406b82490dda002c0348c4f069a322469a90db0996177c453836909ae0fb444e8237222e15743c588f51a062c345af8bd90f6e316c5828c7107e9177e0348c4f069a0f2c69a434d80d22a148c28a071dda1ebc7e080d704921bb48b38c89069a1884453836909ae445c2788d0317b2316c6388d030ab6455c5038eed0f5e3f0406b82490dda002c1f6889d213e27dc2ef90890e1e07cc424917522ee30e429b8d2f161e19d2310c3cb069914de5c387c313f6301c35644f18f9e27346ba88ba89af09444e18826879702fc279434da2ce01a4542909f21de46147e08eed04921ebc06b86ed001643641a683cb069a229c6448069111a0d4c681825117b2156c2ac8c5b0fbe06821e5d11706d20fb444e855d10a2107453d436996ca215480087cf1aea22ea0d0c8d3034223321a6d0d900d22a148778a071f823bb412487af01ae1bb40058f75079622347c38eed0dd205f464480690cf62a1484f90ef230a455c5038fc104923f243d780d70dda002c292845f0a123f547ef83eb07da227411b855d0f160d4c8008d0304a20c5c52489b117b2156c2ac8da5078e2b4c68287df07e20d9c2598801119a22fc38a8057068e17e425b8927041226b406a8abd134a180436b823b130a23d4395878d07ca1e9c781834d06d2438c50a880b103a1fd21e5d11714f605f486c8c8922ce19ec84f91852112107438787bd0fa215744288b6504a240043dc88b913de0c5c5b3855b086e22ec1af437f809207b21afc5090c710d4e33d845f0a12322445c89ef04a22d646d2816d153d01a603483531a6a1a24226889a86a70d4c5b08ae500d22f4c6788aad04a22cd433d873d0eda1184660846308ca0d7c4468c89114e0dec2788b79172e) (ReplayFast.packedGroup 6 0x17dc0be8c890cf627ec446802b05320a5c0cb81cf086e0a8425c82ab01aa2dc430988b50c9d00e653d90891dda1ebc7e080c101ae092437687bd140e1c3c84f87d1003a006c35d86c314920b0c01290d90aba1b2c69a8b87002630046d183170cf605f413f809d15a617dc3e186c91912461488b8fc91f0e3f544fd888d1fbe00ac7ba86e907d600e42f19001060222e408e8b4f143a241201cd08922ae00e2015c88d13f62e1c3e18c89114e12c457f89051022234c56d8570804b17dc1c086930185004e00d8da30cf6281c69783170716292424f80250a6200ac0798013039e0a5a009c69d1a5e0cec1508b0f086e004c123402b804a43bc53d90891dda1ebc7e080c101ae092437687bd140e1c3c84f87d1003a34bc24f80c321b2157400d86cb1a6a3c0c3649185222e455c7ea8201195211ac3c58b0d005602b41ed90010f9e27bc45d88aa804b281c697849f0036368c18b867b02fa09fc5698a49071617dc034833b01e60a6c14c8297039e0a8458780630a8e347c1b38d2f0a620d5c01284c080d329ec5038d2f093e030c86c8d351e06427c38790891faa0804654846b00d2438c20e80ad07b6077c8004069a2ae007400d86cb222e29ec8448eed0f5e3f0406080d704921bb43de8a070e1e427c3e88d2f093e030c86c855d1a6a1c2c3f38b0d15b20c5c33d8da302fa2b4c2fb86c9230a459c3e38b5f199a1fdc37282c10e661b648be8068818717dc33d83810ff20e8a01cc901161a00ae877909f211232a48b3915721221074061818b21c645d48bb8b5f21ee30ec2e285490ae50076542801d0d96006a00ec01b003a00ac44a8533180200e45c38ae504a20c5c2fb817d0c92194c32b863d13721b0c35d838b0cb236b4033858b0e2202741be82a5098a08b40228ad503da015c26884ba8073281c00d801d005600e445386c9152222545cb8ba50a662e1c5728c010c92194c32b863d05a616cc20a8a670936322402f88b3191218f432988a717a61b0455685930bee0acc4788cc30b1a000c6608383037900e600e8191005734d400d865309e50076542801d00722f4c5038317003617dc0be8d2f0a622cbc32486530cae18f468e838b10ba01b41be84f8803b00ac503801b007234bc00e88611a6900761cd85310c92194c32b863d0b6612d405a801d197217c40b6401d873614c403688a7003a2a442938a66803b226400e813c805700ac644801b17a62a3454886d3114e1c142fb8d2f140e00e42988c91166a2cbc678888d07e230740c38a510cfa07045c3873d0c92195c3d08cc100da2f744c385f1041a0d7461e88d511b2164465041c18cf634d436a844d070214c4324865303e6255403684e3054201642f7403997a600e20b6cbe316e104f634b8a908073006c01c82510bee04f4015801b0da617dc0b68a07150a00e469786530c7a322454888a7111a2dec1ae817f1196162c48185930b2e017c2988752827b0c5c0be863d07160c8c1e3848b061a011417e82f100ae04f40f6416d8072218469a40c181ae002a01cc01b14f600ac01c8a8f15e232245e98cef1a5e281c0a5888d07e2137460e8cbd04f203045bd8cc705da16e409481fd04de079430782e50755030600d865309e634d201cca8f15e209446448bd319de052c446875109ba19ec36186bb0cae194c60e8cbd04f203045c38b7b198e0bb42dc8129059e2a7c0bf826f13d21bcc2c385851a821bc42dd85c107060af43b380391a7d030633d8c891a6a26e41c088a70da61c141678a9f18de2a4437789e90d1e05fc22b85b90f922a8a01cc09d018100de2f283b906fa10ac200402b8d92006a012c0d50549006e503801b02da1a24012854b007200dc53d81250bca16cc0eb81d90dbe10d42f283810772182434481c908921dd40158431150a1082020c251116d00de503801b02da0094697812503ae076401b40398a96182434482eb0ff2190c0e0824d0799009600d8a6914f6006c2a9828f004a27ec3e1859f02da006c3cf85e50702281c1dc888d19e21a2452f88a71912138c0bf8bf9133e0e5422185c908da08241518a3b05721e340208a6b099a3774110826c806f1b5456040259a5e05b400d879f16c2281c1dc888d19e2155429886d514862f4c644844b06ce00e42ab8739161e00dc0128539068e12c455785cf0ea500e64468a43191230742f283810d12297c45384e3165205d458782a10a7200e41a382a505720a1a147c16d0c46006a020c2a70d220ae420a804084db1a4415381b31009090e3c7853482ab34bc0298155143d05b600d816d14d108b60be839883bf27343e78d75128a104a0eac13904ad03262a9844f06c203242f3817d0cf609440e28317073105b600d8a0702da094433d812503ae076422941c98a1a2b941dc88a716e229c462583870d5506e61958ca682db33c469a8a07003605b40dc88a717a632241f8853706c634ba0dcc8a3001233c4446894913de06bc6448bd3050d05b600d85e702fa071418b867b06c2154c227825115a6217a00dc1df189e07240b681df003606e411681b902da077c0ea422d9a5e29fc4fd8c89029609444ec86750f8a2e2c5cf852910362bcc11682ed08210756128867b0cea1fe418b80e7163213f422c8ad48373006c67d888d02da077c69a81b91a5e27ec3cc8c010f86273c26a824314920a3c4d089848373))) (q (ReplayFast.packedGroup 6 0xa9a19ec25f06e610e434d8d35070a0e6c19e8b87150a153465181690cd210f421d845108ca12544f9853315aa0d8c03b8d4f085a19ba1c3c6e70f490e166998a8486e734d45e9877086d322fc1d8433d8c2a0cf455a43639a66180c217842686c3275c38c42b399b60aca1afc1230f590d762868b7082d72b540b543538a1a2c443fd41df91ba0a9c440898e813717dc33d817d013600d456981df054905261f08b0d08d605221a6c759047621fc40d43498bd2211c4dd8a85213d0d1652b87f706520b043998607068501d63f988f506522d7c03a82c082931fcc47a832916be0f7c03acccd06861cca02ac14900a9005e00b81bf00e906a68bf81a8868745f40d44337a126246a194d1850dc90c8e3eb878a862715743c5428985121f92186c7d70fcd0bf63cd870085970d2487240ed859603b20d0c8c7034108e657b8312806f00dc11c41218d86048217cc9ef14b10bae45c8c2e84b719cc697416984b605a2172cc6f123d0a5600882948597048c41942c990c617cc6264235893e17dc20182a082430d140904151893e2b5451c40a39a66127c34180a313c22aac298839b15aa0a8426484c3098e05ac20a82a5046a014c0228079083e054438b4091862e34640a3809115a90af6646875085672e34633875485372b1c6e04299870217dc6028b0a851f19fc1c087f90bee2c2c56a80a085032f3444387fe834f34d466f81a684f334d45e48ccb0ff5038e69a8ad90d3218c421b80e30ed62d1443c426f8aca214c21b820d9a6a2b64070820c84db2a3469a82470d0e2c7c20d424d89ba2a82123ca8f1a6a2e1c5b887790afd08b63818d34841b02bc0718b450c39082669a8cdf15c634f2100c9e1093e18c20fec9e103cb127c1c941e38336361a0efc37d16150086010877483a7290c09241d187361e2420a84290549072638988b0838334cc1cd83730b6a0fa403241bd837a0472091c123049106f61178b048377289c26e41b987020c5c0748b48831b11345bb86db015206320c8c44d04ce0f5c58a839110ad063625e83671a09012e4468cf713fa07aa00dc04b0035062e373884c830f43bc26588f482bf27ec0af4115868e0cd408a87848303178c4dd415f99de24d4446879918a20fc44c9846e82a71e0c6b8413f961e04fa09bc79b1fbd01560af893500a9015e69a86f100ad042e6448a9e81c71a640578a9281bf0d0c0dd40d599022b0a066c82104ed031628c89c481871f8c5968b2510f102b61768286812f2c3c1a088cc80c743bc26582f880c307142f385c70c5d015e3d4876080ab22344fd83c880671ddc0f1402f90362b0a015c9fb021d009e7ba879b1f8203b2003c007150900960ba824d0ebd006e019889680273f5405640078026001c00d80251a6609440c6867b0c2e0e6c4ea80df00b619942694025800e004c3f58d2e8037006c3b68006803734cc00d8013000e185c572818d004a0e6c3f58a711a5e22543328a9100b619ec2a68699086e16cc5334025800e004c00d8c010fd634ba00dc007002634cc30b801b00aa2a4200dcd3507021a2404b80071a6a1a242a685b31a6616c401182a4800f001c0dc85f702fa19ec0158d330026094418b81b714922d9c11380cd03a60f1c5698025054a08a404e806300c2015c1be80d51b5a160c08580c500360ca427d80270a3a0b2200dc839009206dc18b825118021f0c5c38d710972061c67f86450d3a192c5f2818a800f00ac0a980131a6629ec0be85f7062e06dc1e7867b04a22b4c00d9089018643640dc838b0e1e00ac8b3909f000e1b2c1db852509660604017400784a20c5c1e3809d000e1f0c5c386c5107e2bfa003c67b04a205f418b8ad3026e455c88b8c0121de3bb43d78fc1018240041f387d10aba1f9458687f3170e0f1c04e87c315fe20fc42191851456004c06b80e3037a0dec0038190837b1b9416087330db245f46668b5f11ea11ac6548b650dda17b40918fd51e02098458785da830306043ef41b99a6a030e2fb83810cf605f42c18d3304a20c5c0618ad30e220eec01f841507f629ea0c8c37b170e1f0c5e988950a1a2b946788a8d166a2e5c5b884230322283a0a9c9f1065e25144a38b70800f2a345c387c317a633c42868b3508461cf42dc8705198e33040bf89ff124635040a98aff1192027414080068323110c4458705198e33040bf892313fe35044c58aff133a2a9a0c5c9b31045061e569809b006a1e1c5a7416d80c234220a9c78103722bfa04bcd35089a025c264848c815b0cdc1e090d909960fba015cd33002634bc298802b015904f60228317107502b66978d330026007418b85db01ce00960db831702fa17dc1e7802480d345d48bb86bd026e17040a8815280730c5c24b402b836e00aa00dc6c9003500be1528a5d1a66105415280c509d100ae33d85f702fa34bc002831704a223dc24f83cf04fe015c012c31702fa19ec1288b1514de2b4c358817b0e22161a00ecd2f068203841cf401b8aa60742009ca85003a004c503825100360e2c2fb817d0cf60c8c18b8431008a0e6c06f846509a62b54548853303f200bc212401b8026007450382511a5e17dc33d854d02fa162c1c58317093e0f1c2d08595039e1dac03182a080272a1400d86c90d961aec3618da30cf6281c53d801302fa0c5c524827f058602740128d350072300434e838b062e) (q (ReplayFast.packedGroup 6 0x1f0c5c38a8f151a2dc42db82ed1b1e1bd40f38877054e092c4b28961101e1ada000c0310d7240047768f7502ca1ebc3ce862916ca0b8c6ea90ef13f622347ea8c8921b234d43e18b87124a0dec5428d33213e2274387807522ae04fc2fb870f1a6a2e1c3e18c890f06056441f872f032a079c46b832b117e0bb4024819b03e2344c00088ff040a081c10181ff0ee636343ef862d222e2e5c332886b029104fe30083e1019a08dc47a83e502ae34d4300807522ae2a14699870f213e24945c38dd521de1e0c86c845f027e0a9c2b5824b0d16053c8b387f306520f7c3998343199a102c87b84a31376422453d4157a22e2dd45af8b9701722c1487b84a31376422453f85b702ae1f0c69a8783153a2a64631880d0f522b2a0abcc5b116a172a066ceed1eea27ec3868a2b1912400412889e7026e3c041758d030716054433d855b012e119433380cd172904fe4fd88771902094c6d240759a6a2e1c03a40b987c61fbc19483df00fb1ccc1a181a909da459c4d540758d7234d43c18cdf034e1b9c562824b02ce26f2018cc891a6a01f436587c3170e00c445881c900ea2b9c57188e3157101d669a8b870f86301c3c18aff05ca2c245d28815102201d40b082fa80eb34d43c18aff1032204440a884306c2229c64481ab19ae13bc484888c806334d40188ae315ce0bb45778075110602e454782e110ce1d5c498403180fa1b2c03a87c31a6a32245848a8f151a00c4416882b07ee363c3d282ed0b6e21ea018c07d0d9634d45c387c3151a2a3c5848b97174a01d40b0815d02ae300453d86bb0d861e0c09f803106560c5439086b7074e210439287270d9e1b8c1d685e10ece335c3d48b57057e3122018cd3500fa1b2c60090ef21b22a1484f8d330e1e29ec84490011dda1ebc7ba81650f3a002c1f387d114563c0417e8b65195211ac189911700ea055c09f9157161a2a440188a710bee05742b586bb0d86067c5af87e906520b043998343199a459c1cd81690c0a065c318419f8bee34d447a822f0d8a01140be81ec827f34d41c3407580fa1b2c3e18d35150a34cc60090ef14f6445c35d86c3191240040cf8ae515de2b9c57182ed00ea0cec05985310df2223409f833c80eb427c699870f21123bb43d78f7502ca1e7400583e70fa234d45c387c314561e0c86c8f0105fa2d94654846b062601d469a87c319121e0c5e08cdf00e62dc45f68bfb11121f7435789590d6e1a4411f8619183501d68ab8b0d0c32459c127832b032a2244300856b00e9093e2fb90d91a6a093c300822f14ea20fc0bc837f11ad093e77687af1eea05943ce800b07ce1f4451582fd16ca32a42358313161a23d45af8ccd0fee0ca41608733068606a48ba91771356170c61c8b050d22032c87b88d7094601244dd88d110763e1a0cfc07d0d961f0c69a8a851a66300412f8c8916122a340cf86f9103220b4415888d0d6e0cac1fb87a5176e0ab45878496833f34d403e86cb170e1f0c5488a85213e34cc3878a7b2112400477687af1eea05943ce800b07ce1f4460090ef222e28ac3c190d91e020bf45b28ca908d60c4c1279157161a00c41b1807d1a6a1b2c53d8c010f862e1c5428a91049e00c487790d9213e34cc387908920023bb43d78f7502ca1e7400583e70fa228ac78082fd16ca32a42358313222e455c5868b09172e2e942fb86bb0d861e0c19589db13a60fe419c91670fe60ca41608733068633345af88f50c021bf41178a75107e1cbc0cf875d02f20dfa1b1c195112218042b588f516be1fa419482c10e660d0c666833922cd04fe35b88451032205c2b88579055a04fa19ec2ed12b2259c2dc41e7907e1cbc46b819b1211064e6448bc100e62fb460d40319a6634d453885f7170e1e0c66780310c7a195c329876111ca301427181930562079a19ccd3514e217dc1cd81690c0a065c318424f9a6a0e1a03ec07d1a6a0d8c49b8c0080fb01f44eb88a70d3a322469a87c302a6238c62d8bd917a6129203ec69d04be34d43c187c3071a0e5c5c38ca30bee2bbc231846516ea2b5419c824f1b1a331440c807d169d0ce63e183971a6a2e1c12f838d0d3a328c5778a85213e2dd45cb8ba508ca118c56a83990e1e445c77687af1eea05943ce800b21de0cf48b38a2b20023c0417e8b6507da227419c8d35170e097c1c6869d19462bbc6448783178218941048c5b05da1ae219cd15702920e5419c88fa872b3dd48008d3519462bbc2fb8395087a065c58a43959f0e3bb43d781650f3a28ac78082fd00162d941f68d35170e2a1444e909f16ea2e5c5d2911722ce1e0c125839514f642221caceed0f5e05943ce8a2b1e020bf45b290d91a6a32a42358313161a0e7c0ae889f0c02276c4e983f907290e7e3d781650f3a0bf45b28ca908d615ac0cc87f311a20ca44dd83df09461ccc87b83430e9a2aca0a4c5f71a6a2e1c877878321b2055c41f871b032a2d3c84489db13a605e465483f914ea05221cccd3315090e5e1c68936872b3bb43d781650f3a28ac78082fd00162d941f688a907c22c343f9832907be1ccc1a18ccd16be23d42358ca9213e27ec359438d9a6a24921b9c54d08790cf619e83731a6a24dc6004385910630821b9c33d1a6a0d8e6678bd30a3e187c49f8b70867b1f0c34d825f1a6a1e0c1b9833d13ae0d845c386b7180e153421e843b08a2092c40a881105f6) (ReplayFast.packedGroup 6 0x2bc3ad80e506ae01bc10c8d350f06092c4f987cd0f9216dc644868705da1cb437a8a850bc205fc5198a550d4e1cdc1d7811a821743dc08e407586760d1c69a878304961f343e485b7111a1a1c1768d8f00ea2b7c37582a6811f17dc10085510b32073a00fc03102b20004697849f02ba02b403b86cb222e2234877853122ae34d45c3870f1dda1ebc7ba81650f3a002c3c190d9200229ec1d28a8f151a422484f83e70fa2007c345808f151a2a3c2fb8d3505e20b640858d2f1a6a127c15586311a2601244b5815282172dc42db82ed0dea2b6c4b280dd02a5023e0478d2f0d1603345468a8f111a14c469a8b8719121e0c37c80b316e216dc17682ad0dea01d4587896515ae26a410781951006212c02f8579054e240c4be88ea811f3f543148b65195211ac1898b0d02c6455c365911721b23bb43d78f7502ca1e74005900107ce1c3c3e88313161a1c3469785310bee34d45c3849f1e061e0c15583710c622c5405a81bf039e05cc2018587169e0df4047815502d60a9447a8af516be04dc085416396e216dc17682ad0dea01d421b863112ca0384057819506ae18043688166803f2a341d28d35161229ec2fb87830ec22b2c4f9824b0bc209a4472874b146605a435386e1003e05e41d7880914aa33dc2d885c50c21042e03e89e7099d02ce69786f901660334446849f015a14c42fb8d35170e1e0c155854f06e218c458a823515aa25ec4c08173036a161c1c18b4f0ece05540c4862703061f6a066c5f70402073c0b985a0815b0994133863080ef01dc5b48031000234bc0ac849f019a00c469a807715d2328c34e869919fe2b9c57182ed111a00046978b8719121e0c1a3834116e62edc0568bd91a0503365178d08815b0a1c54f81ad1b1e058c402407782b20004697815d1a6a00c45c3849f0f06067c0d580770d161f8c5ec855b0ab22c5404b8437161e0aac5178ca3068e33fc682827703921f3405687e317b232246518cff111a34bc3bf82eb050d02b63b38217021501de0008d2f006205640ae81ab1912067c4468d35170e127c3c18761159601dc3e287c90f9a23342db8347068202b42328d08815b328c67f8d050362085c0564077800200c40ac815d033e2a1469a8d2f170e27cc03b878304961d840d5849f037a03340008d2f0062056424f84651a1103366518cff03ca34d43c18761049627cc565888d1a5e0d1c6bb80cd03620a9c15d816883cb28bc684410b85da363c08541d1948a2abc29f41c9911a322460e83f1068e34bc06681eb12ae200c0d682870ec60a9c45e82ed0f46082c52287450752236a0dec88d0a6232241db80eb08be36846d282f91272233434a868d0362140c19a8341019a2894153842708420d9c02f81e911fd06ae2fb8d35170e1a641b982010a9a27cc0e781730b3216220cfcd2f0336156c3dc418386ce12da0b5d105220635346b284d906ae0114173416984961d8469785310bee34d453d8b090e961c245488269075a0ac451982a50d9e1b8415c84db16ae0a7c404415d84121b9c343888d1a6a337c5e08b8719121e0c0ae8cfb057a33b459e8b41164230840d5816882bb05640008d2f0a62082437386870e1a223469a8cdf178200c45c3849f0e1e3bb43d78f7502ca1e740058f0319121e0c86c900121de067c36586c30d76368c53d8a8f0ae2445c8448ac505c21fb45488a8507ce0aac2a78371159627cc125909f11ca1f44158816b22ce057405a85310d3a1be44c0874f15aa2eb4561836717ba000c3c48651054a060c4c8415d9faa18a45b28ca908d60c4c0de88bf0cc204dc4f389bb02b906f64468bc1191201cc5f4811b09ea10644bc8578833f34d40cf8ae71b8106ae6118ce682bb128c87b815d035343dc3a68b5f0bee06f41a2416b8a621a6414a81e502d607420d3cca317da16720cfcd35000234bc3c182511a6a2e1c175813e83371be466241699a6a337c3c18ced167a2b645e08c89056606542e98385088905763a6829282b334cc542411d960a01f61f187ef065201f416040b9a2ae02e2066cadf06d20652018cd351249000669a800108f60fdc5b840018062375487789fb111a322486c8d3520023bb43d78f7502ca1e74171862916ca00045728ae9019a1b2c6d18a7b222e42243e18b8707ee2b8c4548a8505da34cc84f81e71b821c3c654915708d60c4c586811d0e6a16dc6c788770ad6059c0a78600823b17dc1fb82ed13f6223464488fd121208ac0db811c819b000401889fb1a6a03340ac8ae305da057439a85b700ea0b820b3d0ef11ea2d7c3f4832905821ccc1a18ccd129e459a0b0cc5b151e16da0aec2ed0bee27ec4468c8911fa242411581b702390566499852a819b34d40008ae520023bb47ba816500621ebc3ce862916ca0b8c6ea90ef13f622347ea8c8921b21f0c5c383f715c60bb40f3860102b21cd439d85b705c22b146c78d33213e22745b58c5b0dea455c38780cd046e0f8488b88f5161a2d7c05c8b0521ee128c4dd9089153a054c2ba895d131905662fb83f705da27ec4468c8911fa242411581b70239000635c8001116a2dc20abcb870d6e235c19584328003000435c81570e6a16dc0a741578bee27ec4468c8911fa242411581b70239053e0a4886716e1052637a8b70827f1894039407590ce1bd2000c0310d7227ec4468c891a6a1e0c00086cb16f2)))) (q (q (ReplayFast.packedGroup 6 0x436c397873b213e1f441f08b0d00ea03145b28ca908d6061c5af8ccd0fee0ca416087330686150c3be856a807f0c5c0be83510371000e6978095019a17dc000867907021f0c644888d13f601542af80c30806035403e803f19fe341464083f1183a0d9c00182a7187605f452a403f836e19e42af8d2f13f617dc18f8031089a1f0c3508ca3030a094c13380ad092a1bfc01f805b05ba03a40f88b6709720894103856d016a096c43a842113321264512407d9f0e030c8ab8001012a34bc066805501ba445c5158f011dda1ebc091879d1eea0bf4005900116ca0fb438686790abe3f5409b89e70f2227ec4468c8922ce1c3c26590ef0f86038c67f82771a0a32041f882870f26066445e81fb03a20cdc84f82890cb62c34423818716be02e46668b050fee43dc19482cb0582095c399871b00f9038e00080cd00aa25c2001c5f7070211346978003107e1cbc511853307aa13242398ca10a0903564fd8679089a2d6429e80ad04ee0aa43b440c381862f0400086791a5e033402a855f111a32240718cff01a9038e00080cd00aa25c206ec3b7104e03bc078819119c9015669789fb111a32243e18bd319e2163c02a83f101ba053c1538a2316b6079a06ec58f116a2dc2066c00104a20342061cd2f13f620fc3978a111b8102ce547818a812b34cc542408197a634bc64489fb09aa057a03fc6cd120d01f62b5834280ef2d7c03b4075955a17e45e98aad151e31bc632807480ef333419483430e660b02033c4ff00cd018e8ab84cb21de018c08540758f862a3454889d7090212744a18b710eee056c42188410b521a7c16f406f84422162034cc89178227aa033c2210b79015e6998a8480a3103c5828035868a00d2025cd2f107a090a01ad15700f900c62ac8463121d00761868c5d0645006e3658251078a334425940018036000423d8ac716e1000600d847b16e200d4365801b000234d45c389d7114e32243c182ab0f922b9c1b883bf032a2c241d280b5152214cc699804b003a1804362890b068e055200ec0351a6a1b2c000801b1a5e24cc5c389d70f061f240ca803115ce0e94699870f213e02542b5868b14f6422488b801d1276455c8778c8921b2400477687af1f0e0f0c1a5800b07ce1f441f08b0d00a234cc0668d2e80a3459c3f9832905821ccc1a18ccd16be23d42358ca916ca18a419d80b2809734cc697834100ba23dc028819d026a039c40f82a4806b09440008d2f0036007444688a71912340c5ec855b0ab2316c5878917034100c669a8b870f062b9c3b0824b13ae1e0c499801f10e2264c4b6401f970e1f2425583be803b34d4492401b82ba17dc69a80011a5e00c40ac8b87093e32243c18531015a006c56c801f0d96007469a8ad90bee2e1c24f8c890f06223467d8ac716e6351c5928b370d161d9c1c18a8f151a100c0408d2a803b007469a8ad90f060ab42ad817301862c7c35a8cec803b18c404080150556007407080af043604cc02f803515b22c8c58f8b210aee030a01acced19ba335c44682bd02960bb45db807502c2240c4f4851104ea015a00fcd3515b21e0c03f88cd145e1f140758b1516ea1f8c58f89188037006c6448d35003e2b9c0188159000234bc24f815d015a01dc57182ed02c22da457486cb222e1aec361888d0a62455c5c38eed0f5e3dd40b2879d21b2400401a801f1a6a2b9c1568b70806b18c41008015003a0384057875b043604cc1ab806f00d2017c2bc890313fa09d401a82e30c522d9402580670b6e2a3a061c6cb03c22c22040c54d01c501fe4468cfb16e6030c59b8bd90a9a347a033d0ef0e1e32243968a852112427c44e8ca907c211ac586816680971e0c35288c10d8a339c0ca40358f4225f41b38d2b151d006e69a801f15ce2b8c176803102b20004697849f02ba02b403b86cb222e1aec361870d111a43bc29885f722ae3bb43d78f7502ca1e747818c8921b240041a3833b066a0bd417882d906822b7c2bc89051faa0b8c3148a8516ca427c44e801b21de17dc8ab870f1eea400477681cf02e6344c04080351aa21afc6b286d1026e0f844f38b0d046e23d45af807d0fd22c1419490f70582128c39989bb0686422466683f3011e459a00dc631040202bc8b3813b0036053436283e1161a1fcc19482c10e660d0c6668b5f11ea08dc4f3817d177204dc6a886be803f05640008d2f093e05742988d35170e1e0c00f87c500ce337466b807f000234bc0ac815d00ce1a2c0668d3519ae337400f849f015a01dc29885f7170e1e0c17882d900961f241568b70809718c40578a8d1a5e0d0419d83470f9a1f242db87c5111a322434382ed1b1e1bd456d8adf0af224144b280dd009604ec13a8d9a80ff01fc3e281bf062e11d203fc631003a02bc072813300be2a3403ac7cd0f9216dc4468c890d0e0bb43968bb70dea2b6c48189fd12ca09d40f185d50c1e1ff463d8729074d019e00f87c502b20004697849f02ba02b403b85310bee34d45c38acb13e6023c08d8d35170e27cc04788e515961e0c3b087cd0f9216dc3e286bb0d86223424f80ad0a6217dc644833500ce0b6417886bb0d8617dc15681cf02e6100c343807f14aa00d40fb86350c76085c2688c1b097602a439b4067886e18c4057875b00ea085c6828c1b0976019c5aa84d918923284512863305aa134208dc11b0bee1c7208dc4370c62) (q (ReplayFast.packedGroup 6 0xc032800b1a5e30045428d3314f605bc110844d109d008626f8d33005e000418b82510cfe1a0c4b7845b15aa026a005c00b0006019436580411a5e1e6467d8001000e2f043f082ff0d22273a005c0951a66000c032800b012a34cc0018065000219fc22a8251012e01ec20a86cb09fe33ec69780071782008402287c3173e29ec1fd85f90e2a01fc0174097800234bc0038ccb06a5025600184de811f0944292845f012901960478d3500ca34bc600845f0a4a2a1412886cb012b34bc5cf87c319f60f44017805f0736166c3a9408f800234bc0038d3519960d4a032c4df1a65006e64482b680070004003893b0005002e0028914800721f400d844d000219fc128800b00f6019400d800110fa002c33f8251089a01ec678800280cb02fc2b08cff0007000433f80071782322453d80bf0ff217dc14c8197000618c2017cd2f0002001c5e08c89111a27ec511802e801721f400d8a85000234bc18b82510f8619fc0058001000e2b946658a0f1669002e0058381017e1fe40f9817d0bee065c318851b002e2b5401382ad00ca173420a83330ae1006e0008007127634d400d808b800234bc0038bc1104a2a3c4468a8d117613945fe88f8804f094461a401ba1de3bb43d780011f82035c7808d2f1456048c376900116ca03041b2887d21b20204542889d213e3dd41ec8027046e0c4c387801b0d961aec361911700020c5c8778007191229ec44689fb211226ec25190f70f562d7c207803503522c140be85f7036e22fc3278d64803743bc77687af00023f0406b8f011a5e28ac09186ed20022d94060836510fa34d486c8081150a227484f8f7507b2009c11b83130e1e022c040825108be00040038bc1111a006a045d11714f601de00082512002427c87790891376128c87b87ab16be103c01a80510cf601dc3b78fd50522233200dc01b189e069c38a4081800234d45728007199633c45048b3480fb04f431881cb054901de12883170bee065c0b683c680eb33fc678850080df19fc1c085f70ff21a4c318403f96be00fa031c001000e2a2c5fe817d1a6a2e1c5e08a8f062e0c041e385fd013a201c31289b307a60b8202bc2ad048d01468778b05119e22142a04001800226da025cb5f00a100fe2078034800717dc0b981cf16623602000c0030002012c5638dc08007012c5638bd716e100060008381009619e42fb8403089a22346448ac70006018c0008381009619e42fb8403089a000c49280570a6200c424f8235165e29ec1eb80af157600fc33c844d0ca6192427184c108ee213a01fc097093e00c41eb89350bee100c4468c8919f600fc2298cc5068e052c120848280c718340a58d6f17360bb46998031093e08d41eb8b0f011629ec0a48a9102fe301407d404b8002012c1c0800300c619fc36a80310469012e49d804a80c72a14699404b80060004025888d00b718342fb8381089a1b540cb817d14de2c5457c8b310b39012e000831f089a000c5e9893519e2012c29883810bee00c433c80b3046a023c644888d165e307442e864d0c921a546618a2f0b760452025cd33150900fe517823480671a64699831f089a21b409080a28007000c0008033007e18346978799173e2b1c67d87c3191204ac4fd804b1446052c2db8d8f07e2077a01fc4df1a6611346978b9f0f86249453d8af11546124c0c7854d010100ce001829a80171b2c06e40038006002c00083811b6200041c0893b0cf217dc2018a7b08f6275c36988e315222dc4155803300de18c2005cd331509000e6978a2b1e021c3400090011dda3dd42fb83d9012a016c00189e706be3f54130869d027a089c03e40038002018c02d844d000600fc84440039a5e28ac7808eed0f5e048c3ce8f7505fa002c8008b6507da1e4400084cb21de018c86d83e1012a1c3c03a860d22ce000c36591170692061c5af840f006a2c1487b84a31376427c54240639a5e28ac7808eed0f5e048c3ce8f7505fa002c8008b6507da1e4402d81b7012a1c3c00080750c1a459c00186cb0d761b0c26590ef06f62a1484f89f70512018c88b8001070e29ec8ab9089161a0d243f9818700ed018e3e1917522ee03d461c8c3b186e170434886b702ae3404673405b812a3dd4000844d1a5e28ac780870d20023bb403189e7026e3f5434e80ab00b5018e00186cb000201d43068a85213e025438791671a5e28ac7808eed0f5e048c3ce8f7505fa002c8008b6507da445c26590ef0f2202b46978a2b1e023bb43d781230f3a3dd417e800b20022d941f6879113f63e1c04a870f000201d4306916700061b2c88b844d099643bc1bd87c3070e29ec54291572112427c654834913760a240c38b0d16be018c66682cb0fde095c19482c10e660d0c8ba917701ea30e42e18c3b186e1a4406586b703f6339c7ea8b970d3a02ac40d8bfe815b436c1f08237030e2d7c2078035160a43dc25189bb211229ea04acd33150901d60018d2f0b1e194c03a403f836e00fa03ec1970f6602c4318407597a617dc0008679070202cc2c2817f029222d45b8405b9a5e1f0c5158f011dda3e1c4fd834d11a1015601182a4800734bc04a80cd22ce17dc00189d70062000433c83810e1e113426590ef1dda1ebc7808a2b02461e74005837b0f864004644893b111a27ec45380d522ae100c62d879518e231bc47188d3222e42240a9890907ce) (ReplayFast.packedGroup 6 0x5e5218308802727f4238400780021b241288001000e34d44468c9f01a201d400085e50aa605f464484f316622f0c60e400784a2000464f800700022a146998553193e005c57289730f76004a003c925000d004e0098a0e802f000464f817d00020ee42f2867b038a018418b80a1124a0df42b14013929a2dc2001c3f700362b12000ca9100020944009867f0006001c503893b012211641ba80bf0c6d004e00182bb1a6a2e1c0098017003a089c3e78d35170e00040038bc1115e273428a83b30e0a2a3c1708b71048e2a3464283bf0ef2007c57d826b0496278c530401d8f9e0aec00080071782322449d888d150a2a2c33188b904a227bc5478a8d18c20c5c4cf88e9120a22ec0bb84050466175c4e38049125624b43a383a91026208440283551ad1005e00080070006005c49d8226802f00041288d35170e000c003893b062e005c56c867b004e22fc68c4017800634d400e90d9002e0004003893b140e004c365845f00ce20d200bd117150a005a00ec001000e33c45728ccb14122cd200bd0ef20023bb43d780011f82035c12487b50dda2d9437b8f87000e24ec7ba86e900721e4484f823706260c5c503870f04a229ec84489bb094643dc3d58b5f081e00bc8b380350cf603cc7ea8050802700040038013000624ec11340139a6a022c86c80031a6a008c3878d2f002e427c0008f871dda3c0437b8a2b000e24ec7ba80a5200204e432d84a31f8209f43d780d702461bb43358a0101820fb43c88337046e007453d8257103a1eac00986cb222e30040258021007e00bc8b34013800634bc00b8d35004600040038bc100263004020808e8027436469a80230e1e34bc00b909f00023e1c7768f010dee28ac003893b1eea029480081390cb6128c7e0827d0f5e035c09186ed0cd6280411b8a7b04ae20743d5908901820fb43c88337003a0c5c1288b7f21de202c4f2840f010200cc8b380350cf603cc00940338002001c49d802e804734cc5424017990e25dc3a0888d13f61cec45f88ff062e21ca001c001000e24ec54282510066011400b80010cfe33ec69980071782113403d841500060d9c1cd8d1e8007000c6998531111a005c0008007063610940298775004630ac2c984f4808b00040038a8f0006005c0198a8d049a223402d403380022a1444680031a6614c400b8007178206340198415008a33c459784f5084a30ac0298054808b223402d40178002001c49d8016807319ac02240178006005c01c8005062e0d0412881b700c60c4201cc0171a6a2e1c0008007151622e44f78a8f151a249c01c879715b22dc411c886917ea111201cc003140e00040038017150a22e4644888d13de15e424f8d35170e00e40018531033a0004003849b0d320e6c34b853b0f12015c21b4039917234d4206807f15de009a00bc00300020c5c00b825100720384503805d093e14c4542819d00f9012e000800719e22b946658a091669005e03791171dda1ebc0008fc101ae3dd40b286ed20022d943da8003140e1c3c69a8b87000e43645e08f870dd2005c67d870b18022b647818a8504f229ec84f889d211232a423586c7009601bc00b8a850006281c24f806c8097459c17f88a10d7e08b4076899b137604e425182570f8e2074025406d8002001c13c8d3504a22e1c001853104de1a6413682ad086e08343b582a107261a2c1c483830d2e169405484db1525009e18b8251078e027409f40179dda1ebc0008fc101ae3dd40b286ed20022d943da8003140e01bc542889d213e14c48778317093e001c69a82510e1e2e1c86c8a7b151e4224654846b062601dc35d86c3002e01dc0008003140e2a1469a802f0d3214c4572865705a62aac53380c70d2d005e036809508ca10dc328863b02e2005c013828504fe0a5c04f4095a2ce281c38790d91dda1ebc0008fc101ae3dd40b286ed16ca32240038a7b211232a42358a8f21de445c24f807f117e31145468a470556025447a89af1aca08bc16484151189025686c8eed0f5e00047e080d71eea05943768b65000e29ec8448ca908d62d7c20781a9162a128c111818080ff22346448bc100e601fc5f68c1c80ff223467f867b03261dac1b3821480db22346448d35178233c45728ccb0cae19245978c1d141212fc0368a7914da137203bd0ef1dda1ebc0008fc101ae3dd40b286ed20022d943da8003140e01bc542889d21b21c3c84f800714f64224654846b06262a3c7c386e9222e0c5c69a8251163206fc546819b0bc601fc8b3807719e22b9466584dd141101fe24f831704a22c640df84370a62278416981fd02a20dbc34b406f862e09440018a07125203ac36581bf08d22c4c033c001000e34d44768c89125222fc365825105f222342bc8bc10e2a0c5c0df8469021214b45428001000e0be44468a8f03822a340d3806589ba043a022c5af13960b12020cccb0ff5000e00080071276000a005cd33116a191a001c0010006459c0058a07005f0c5c1288031129e026c2328ad4804343bc58288cf135e358c405823b03a9002e697800b0006459c000800719e2008469a8683089a19fc18b825100e20a3a010c35d19962b944a58a08801734cc54240038006000449d80068007000c6978b9f0f860194000867f04a20c7c00586c314f6137c69987b1070201bc1ff82ad00cd002e697800300ca2e7c3e18cfb0042))) (q (q (ReplayFast.packedGroup 6 0x645e9800f19120b3a00dca8517a634cc53d8a91003607bc64482ce8037002403e8d2f04a2003c00080cf150a34cc0188a8d151e2a44024853117a6034c00d8069004a19ec004800100d600fc3298c2500c9009621f8ad7165e01941a38044803734bc00d88e7123900660058d2f00120004067800f00322f245038031009231ac6448c5a803315340048001001619ec2d98d2f01a601f418c8a9114f62a14699853103de1a5c0a081cb00b22442009c31904a219ec01f823d028d003e0008319002d002e009800f001633c40048001004601f418c82510cf600c400c809d012602343ea804915222a145478b3516e20cfc03782ad0c62247401589fb025e221c2a685b302fe0d6c4c58415149a161c16882c7009e16b402d849a803301f433d82510012000418c827f02fe004c5478019166a2b94490401996e20cfc6be40138012000418c8016801f34cc542400b806e002403e800100260c6453d8017003219ec0358251082a003c5488009000201f453d867b04a2002c0ba81110065002e0048a7b000201f433d8319002e00640358415005a1904005803d005228c401285f902510096004801314f62a14000807d003219ec0358415004607bc15284210a1604340838b1b00f20abc15a8101005d002e004800114f601f418c8017003219ec0358415005a002c150400f801e0024000808d006a2c6a007c0391aaa2a440168051063219ec007855b00ea0094025828b01f211e2028cabf0542013c14e81ef0bf204a201cc033152100de6998a84806b0024000831901b2197c23a828d0c1500ce004807d00020c6400b80190cf601ac20a82511126010c5e98c89053a0b3c0f7402f956e0cc4361847e805b002400083770a8a1bea00bc001117e229c181401395ca002403e800113ea01544a4832f00c5002600486c90aa6101a004c00919e21b2400b8007005a014400182510632032401c888d0066309402b8035005e00dc57e894d130606bc4c581a50346004c003802d006a00c401740139a66277c23e8c9500260e7438f81eb147e148c6578c17074a129c13d8221152e1abc2bd8379142d00de0168017000e00d401780090006032412886c900660c6402b8c25007200dc0188d32806f22346788a8708fa32544e48974806b00b412886c9002e001c18c8033060e07640eb80030192015c23f8009184a34bc2cf8071086e19ec2a98631191201ea019c039002e19ec003800301920c6412885530012034c06d80d91a5e27ec2cf807101ee00cc04e809301f200d401f8036806b34d4572859f19e229f45c1846d04c629dc2cf846d13f6223467888a509ba0a8c22081af020500ce33d8031009500b601c88b9001227bc4a4810e802f001c02e80170912001a00bc007081a0c6401c8bc304a200243dd8cf10d92154c64488a707e2112c1b38033005e01dc697897f1a5e27ec18c888d00fa09446658ae519e206c400b80610fb226940d98a2705061d9200bcd2f13f60c644468251199633c40d7806103621e340d989a5039a0a0c39186af0e6a06ea00ac0f904fd00461bb86fa8013001c36480090ace15a4320800b1486005c01687f0801300d403f8d3500121b2400a801108c61aa2004c00b0d92290c004801680ff1b242754035800a00d406c80db0d92118c354403581a60c6412886c911e600d2005c0d9001501f60018006807300e45428d32806b00d403b40398cf60944364846108ca118c01c400980121fc203dc31904a2000c0468147002a34bc1a380850cda2c1c20a888d095e12a45ae81f511f901c66998d2f0b562a0201ac071006a036401c83b90d92036c06c863f05de09440168035175e000c2f2867b02ea286c317802505ae02f4041811f069d01c65428d32806b17941dc80db01b218fc17786c90bba29ec01a405d86320714181402d800e2a1469983b9001234d433f82db05ee09440018117071e143c04c8283017a113402e82cd00e212442188113005a108408f85fe8013014400488651a6500261798347000e000c0048ae50d92252402a80c9024a049c457810e80ef0ba418281d70c81005e18c801680eb09142b7406f999620a202acccb19e20152036c3190afa16041bb8941082e0a82031c04100c5019e33b867100b5018e1c5804880c322344fd878d1309017669a867f089a123a02dc5210a5d015e0e388a3060d01564a48a0880a3001c6528d331509013600185d115a900fe01f817b0b0d012e4a08a730541012618c8ad5060501166998d2f0a62013448682a4808319ec044403f814e02ea01cc6c903a500d62f283b906ee00cc20486fa8067118c1bb836c805f1b2464580cf1485000e4db80028047144c2fa86bb064100760df80228007000c53d82711521002e23288308007237c0058d35003a0824001401d9a5e00bc6e985f7032e033c3188a851a65002e69a803307ee237c4fd802f0bee374c18e8c89001600c43208303032e22fc56a8437003a00d404682590292097405a896303b9002e6998741001500ce0178d2f063a0c0c067838b15a900be0178d351a5e11ec01a40278286009a017c02f0062034c46f88a7191222340678032806b0fdc5b840338dba2b541a3802113b900be6998a84804f010c21888c28047073c0b9888f03f200864898904803f34bc0a0830b121900761fb8bf90b6d006e69780d309cd) (ReplayFast.packedGroup 5 0x34cc0198001000a08441098a851a66008c2108a9080132a146998001000a0034003800300c6094400f801b000232243618a7b15a2008c2fc8b71055a125400880fe800f007c003813116e1001e000800701b2001449d81b7008e2f0400f8c8905da12b43158359040617645478238800f001449d81b70002011c00f8a8519122a445478a8d16e2291c2fc862b06b2080c14088fb0d86011c0db862b040a081c1148325001e089c699801d0842019c1618415012600aa002ca851a6600241da80030002002c0008319002e2234644893b0032001406980071a5d002e02080488013000c12880010632007c5428d33111a322433d8031002e002c031800902c231c42fc81ef0042010c449801502ea19040148003000232245428d330632005c00580630012010c48980271a5e2e5402f810700f100a62df895b005100860008319002e002c5428d33111a322401080db00310056021888d04fe005408280291226009c6ac8078805316fc4828903068e0462010c3190006004c15281cb122100260008319002e2234644800b150a34cc01880230d8600242ad86410031007e5428d33111a322400082ab0632094400f8017005232244468a851a6601f400f803114f60082014c01b001a036c00c402180021b0c0118319002e094415583c702fa011c2fb8ad5012607e4548889303de03e441b8018803f24ec00082ab150a34cc0188048803b34cc006882f04aa0a841c887d28033000c33d825106320e2c031804d13ba244c482834713de11d2005ca07000224ec03985f9105e01f400580410929002e49d800100e617e4417800b0e8234bc0678a0b0c61002e6448d9d000201cc02385f91276223403e8019006232245ca805f00e6000449d85f9105e01f4020800a803320bc12883191a5e033c29880d314160a8400f8391003205dc01a81ed120a240c11880b7068e309402f85eb0d8605141b54019882a10941fe805306de0a92003c88d13f6000c000804104a2006436185f714f60074503893b032e001a00ec2510002000c020867b02fa322418c85f7008e005c1c58063009a008400e82a08043000418c803b005a07e445380208033006400d855b0ab2070c5d74023804619ec161802903b600aa003cdd30bee00bc0118dd30082001c023849505860ff200ac0fd002900d60bb8a5280671b0c30d80de803b0c5c00e400b808e002a017c00300d900b618c827280130024681402b80062c6a014c0031435001e52480038006001a012c00914d1006e0048d08803300243dc400f8d760cb2005c49515aa2afa004c07d001600240008d3504a20c9a005c00b00120004007801b0012)) (q (ReplayFast.packedGroup 1 0x418c82510006001400480d9000e19ec223817f00162a14699800d0026021c20a8a8d003e2a145b8812d04720c3c548821d043e1082005c005150a) (ReplayFast.packedGroup 0 0x4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008000800008080002000000000080020008020000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008000800008080002000000000080020008020000820200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000800008080002000000000080020008020000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 77, 87, 101, 115, 157, 175, 183, 203, 219, 231, 235, 250] 0x400088008000800008080002000000000080020008020000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
