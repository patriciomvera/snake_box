import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1da1b43584d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x122814)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc728e3)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1422744a88d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe75c738c)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61ec39863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e638c69873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x6a054)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12d82a)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1aa25449815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124818)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc3785f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb7d68236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x14227c4d897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xee5d53a8)) (leaf 0x10e1d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac568ab)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762744d893) (leaf 0x146685508))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe2dbe24e)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc7d8830e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x19222424809)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23646b8c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3945686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x140850))) (.fork (.fork (leaf 0xb615429813) (leaf 0x123816)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x104a07) (leaf 0x138840))) (.fork (.fork (leaf 0x104147) (leaf 0x11a804)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ba2744681d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xeadce252)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b454831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22844c889) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xdfdb836e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1962ac45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xc4581300)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12e8ac)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61d439863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e2644b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12589a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3a4738c7)) (.fork (leaf 0x18624c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xbcd722e2)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xf25dd256)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c678c7)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x128820)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f63ac5586b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcbd9031e)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7a0d40e815)) (.fork (leaf 0x15629c51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xffdf825e)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1ca2b452825) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a22c448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd1d9c244)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb1d5c2b6)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1298a2)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e61cc31833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xdedb624c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc2d7e23c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f89d) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xf85e925a)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61dc3a873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xba16c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd8daa248)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb9d6c236)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f81f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xf05d9256)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21dc39867) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x17e2ec5b8b3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762744d81b) (leaf 0x148689510))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe3dc024e)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19e2444788b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc9d8c240)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xda1341680d)) (.fork (leaf 0x1822844e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfedf625e)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1722a453889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd55a3246)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb5d64234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xecdd2254)) (leaf 0x1e234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21d439855) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c456831) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2744d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe0dba372)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63b4758cb)) (.fork (leaf 0x15a2744688b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc658523e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x18620c21803)) (.fork (leaf 0x14227c48821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xfbdf025c)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 10 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142854))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c63867)) (.fork (leaf 0x19224444809) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11d88a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x4e01c)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x10a163) (leaf 0xf45e1258)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x106a0b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744d895) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe65c5388)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcdd94242)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13e25c0f817)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1308b0)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b42682d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd0d9a244)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d639c718c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1378be))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb0d5a2b2)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe7dc838e)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x1e61ec39833) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e634c59873)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12681c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19623445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xda13425845) (leaf 0x11e80c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x79072)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xf75e725a)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437851) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd7da8248)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x20220438841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8d6a236)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10218428821) (leaf 0x12b826)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21d42a835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe35bf24e)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1de3ac6586b)) (.fork (leaf 0x11318d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x120810)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xba1340e80d)) (.fork (leaf 0x1c22844e891) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12f8ae)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac1782b)) (.fork (leaf 0x10d1a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1161ed)) (.fork (leaf 0x13a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd45a1246)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021f43a85d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb4d62234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x12a824)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c456831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144e82502))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xe05b9370)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13a2444688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xfb5ef25c)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c23746d89d)) (.fork (leaf 0xea1cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023c4688b1)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbdd742e6)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12c8a8)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de3ac678cb)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe5dc4250)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x11018f) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x121892)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xea1541a815)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1005f93f0)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16625c49883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd259d338)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe9dcc252)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110619268))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xdf5b736c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15626c45883) (leaf 0x13c848))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc357f2fc)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf95eb25a)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f636c6585b)) (.fork (leaf 0xee1d439853) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd9dac248)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18622c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbbd702de)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be27c4d897) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xf15db256)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21dc33837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b627c4d893) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe45c124e)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d638c5586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcad8e240)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14e29451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646b859)) (.fork (leaf 0xde19c2782f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a452889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd5da4346)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb6d66234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xeddd4254)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1d439855) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16e2d4598a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12789e)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3ac658ab)) (.fork (leaf 0x15a2744680d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc758723e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1322240c809)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfc5f13e0)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61dc39863) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f45688d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdcdb224a)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbfd782ee)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xf55e3258)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d239c728e3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13a26c4681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe6dc638a)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214426849) (leaf 0xced96242)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xba16c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd260)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe21b42682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc214426811) (leaf 0x122894)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13783e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1de3ac738e3)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61ec39853) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdd5b3364)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12d8aa)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c43786d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1d22e454889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16a2744c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x124898)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb8569236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x10ea1b)) (.fork (leaf 0x17e2844f897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xeedd63aa)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x116a2b)) (.fork (leaf 0x1ea1d439835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63ac5d8ab)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62744d893) (leaf 0x144858))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe2dbe37a)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x10f18d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc8589310)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12f82e)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646b899)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x620bc1682b)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x123896)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021f43d86d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xeb5cf252)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c456891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22e44c889) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c72869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc4d82302)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xfadee25c)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x18628c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbd5732e4)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x85)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12c828)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1288a0)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d632c5586b)) (.fork (leaf 0x10d18f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x121812)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x13a2540e815)) (.fork (leaf 0x16629c51883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xffdf83ee)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x15a29416825)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16625449883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd1d9c336)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb255d2b8)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3ec758db)) (.fork (leaf 0x17a2844e81d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xdf5b724c)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19623c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc357f23c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xf8dea25a)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1d439863) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2744a815) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd95ab248)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba56d236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149862))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xf0dda256)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x202384688a1)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc5d8b3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xe3dc037e)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d638c6586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xca58d240)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xfedf63ea)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1bc3382f) (leaf 0x107607262))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d22a453889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd5da4246)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb6565234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xed5d3254)) (leaf 0x1e234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be35c6785f)) (.fork (leaf 0xf21d439835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12781e)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63b47586b)) (.fork (leaf 0x15a2744888d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc6d8623e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x12222408809)) (.fork (leaf 0x1c22844f821) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee1cc31853) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf61cc35863)) (.fork (leaf 0x15a2944682d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f63d479873)) (.fork (leaf 0x16e27c4b893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239c53867)) (.fork (leaf 0x15226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbf57723a)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x4f01e)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xf4de2258)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021e43b875) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe6dc6250)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xce595242)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x101dfc260)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd159b244)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb155b2b4)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1422744681d) (leaf 0x14685c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x129822)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1141dd)) (.fork (leaf 0x1e61cc31853) (leaf 0x134838))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1722644b889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x12689c)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba14426845) (leaf 0x11e88c)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf7de825a)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xa213c2684b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd85a9248)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x20220430841) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb956b236)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023f4768dd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12b8a6)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1d42a835) (leaf 0x114621440))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe35bf37c)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1de3ac5586b)) (.fork (leaf 0x13e2444788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x120890)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x13a2340e80d)) (.fork (leaf 0x14227448821) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 11 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106605262))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622a453889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd4da2246)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb5563234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x10915f) (leaf 0x12a8a4)) (leaf 0x1c234467851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11161b434))) (.fork (.fork (leaf 0x10213d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e2744d893) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xe0dba24c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3b47586b)) (.fork (leaf 0x15a2444688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xfb5ef3dc)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x20238440861)) (.fork (leaf 0x17a2b45288d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1ee3a473867)) (.fork (leaf 0x15224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11d80a)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x87)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14a864))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xf3de0258)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1dc33837) (leaf 0x11762726c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac6d8cb)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe65c5250)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcd593242)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x130830)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c17827)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a626c49883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd2d9e33a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x102a03) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x101147) (leaf 0xb355f2bc)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x13a2544681d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xea5cd252)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x110619430))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x143856))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xdfdb824c)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x19626c45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc3d802fe)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12e82c)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62b45588b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e2644b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12581a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbc5712e0)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e27c4b88f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xf1ddc256)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1dc39867) (leaf 0x115623444))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1be35c678c7)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe45c1380)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xcb58f240)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xde13c1780f)) (.fork (leaf 0x16629451883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xff5f73ec)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1722d41c835)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd65a5348)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x139842))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11b806)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148860))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xee5d5254)) (leaf 0x3a03c0700d119832048050))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1d439835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2ec568ab)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe25bd24e)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc758730c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x15222414809)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfcdf225c)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 17 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61dc39853) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e440879)) (.fork (leaf 0x1da2b44682d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1922a444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xa213425845) (leaf 0xc05792f0)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5702e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf5de4258)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e6394718c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11862926c))) (.fork (.fork (leaf 0x102145) (leaf 0x1da3ac728e3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe75c7250)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x14224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcf597242)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd3f8)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ac47e44ad82b6090a255c883059112a63de8242836306c44df44a782ea094a252c7350f0107c60f882528453311c1148c48887f10fc4e044a18f86090a24fc44f13890a9e15382a104790206040852d138112764df81530826069a155c2b30555126e13085fd0c4e17d224cc7390ff112564008a730ffd06ae0d589be892700244c8892512e626ba248c88b111a090a247c75f123e1e0223fc977138911f62cc89b888f70ea423cc473089510de404843688ef0dd41ae846d86320c6c11e443f83d21f9c21bc80d04a510be2ce89b885570aac11e442b88e61096044820c88470424085824e883f287c33d44158e46233c45244118f4a1ea4121440f842e284410941e993821f8c0f487e687f326e41fc837f047a09dc16a43fd86220c3411e43f993720dfc03980d487eb0ab414b43e3862e0c5411e43e185e60be412743df9c9a3972145c28b19550f6e1458ca887970a2c65343c9851632921dfc28b1945046e08d8bbe8777046c5de43ab82362eea1d3c11b17710e9608d8bb684ff09fc5d843a384fe2eba1d0c27f17590e7e13f8baa873b09fc5d4428185022e4a1cdc28117210e3e1408b8e86f70a045c6436f85022e2a1a7c00b17050d2e14d8b2a86570a6c594432985362c9a193c29b16490c861468b0885270a4c57c431f85262bda14ac29515d50a7614a8ae8850f2b6c14e828715990b8e14e8ac885c326cc39342df936e13c2168c9b309c10b3e4d984de85971c944e142c992ee0ad639d88bc852f0db41ae429184ae147c3d78512851f04044dd428b993e000465041a7834e26fa013c2d5004e0b72141cb011606020e295808313810a065c38261171109fe5d28ba702ab05544df427d972a282c5cb411b976609a45da40eb96e62dc45a28a05168d002e0058b6d16b9002e15a80eb05362cb414c8b1f052e2c3c1498aff023609fc1408283051609f40058e5b1cb22a3a005c00b153909f613e8aaa85170a3c55a428385162b0a140c28315a509fe13f8ae282370a4457840eb85360a641468293052a2d045a18b2f16622cac58d8b1d16222c2c57c8aeb01d60a1c1408acb159a2b1c55d811b157103ae56d8ad501d626ea15ac29b05320a345ab8b59168a2d1c14f8b3d16562c745848b0113e62c0a14fcb47168a2cbc4ff8b30853b0a7455b825515710a761408aba85372c841338b2285330a3414b8b0c851b0a6414d828d050e0a0456e8adf15ae2b2c5668ac71576046455c429b852a2bb214cc29315f50a5e14b829505222bba14bc29315f90a56572800315cd0a4e579825715e90a4613f828d15c109fe141827f15a10a0e145828315810a2e147828b15650a3e14782911cb2395c546429180162a6a147c27d15510a3613f8287159d09fe141827f157d0a0e145828315610a2e145828d1cae3954545428d80162a62145c27d154d0a1e13f8281157909fe141827f155d0a0e14182871caa394c544428780162a5a141c27d15490a0613f8aad05020a0c7288e4f15090a0e0058a92850309f4550427f84fe0a047298e51150d0a060058a9484ff2a8c13ec9b5153d002e4d88a9080130024521800a84eb0024520800a84e3002451f800a84df002451e800a84db002451b800a800f0024511800a800b00144f0800684d300144ef800684cf00144ee8006800700144ed8006800300044ec800284c300044eb800284af00044ea800284ab00044e9800284a726dc4d989cc849f26d44d889ca848726cc4db89c8847b26c44da89c6847326b4005422b934e002a113c98700150896498800a841724bc0054209925a002a103c86900150816433800a8407219400541f18ea2001a0f7c74f000d07ae3a6800683d31d2400341c78e8e001a0e1c717000506fe388800283431c2c005419f8e0e002a0ccc623000d061630d800683031864003417b8be6000a0bcc5ed000505de2a9800682eb154400341618a92001a0afc547000d0576288800282b7143c00141598a1a000a0abc50b000505062848006827f141c00341378a06001a098c4ff000d04be27e8006825b13ec003412b89f2001a094c4f7000d049e2678002824b133400141238992000a090c4c70005046e26180028233130400140fb800e12fc00240f9800e12f400240f7800e12ec00240f5800e12e400240f3800e12dc00240ef800e12d400240ed800612cc00040e9800612c400040e7800612bc00040e3800612b400040e1800612ac00040d1800612a400040cf89420022066c49f0011032e24e80088193126c00440c789320022062c4950011030e2498008818311f400440bf88f6002205ec425001102ee2118008816f0e9400440b587460022054c3a10011027e1cf8008813b0e74004409b8736002204cc29d0009025e14d8004812b0a640024093852e0012048c2950009023e1388000811b09bc000406b84d20022034c15b0009019e0ac800480cb055c0024063813e0012030c09d0009017e04d800480bb0264002405b812e001202cc0950009015e049800480ab02440024049811a0012020c061000900a602f8004804f016c002402580aa0012011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x9ce6c483771b0d024600082dd004e0244139454988ea152229dc257011214ea099c26102e20534099451980021d5439b87188a27095c28c85128a43095c29085128a9b1a0433e88bc89e30dd4278406d84ae028c044806c8a8b095c2b84541843a04ec2a2854089bf098426f45158a9a2712286c1470a29142e46588cd0a1a142a2cbc84f10b614d41b144fd9372158427e447b88f62712148c5730cc60a42229c9b90b2e292c217444f831e28240c84105938a114c51a844e8203040408240a184ce02822f9c4531389112e22589c488ab11544e245f1800e1c3a196c32d138117be0008718892f22944e1427184e22622002c0050ea509d613a849681b303644dc45958b2a26e22c9c593137117b62cb89b88aab099c2aa45eb8fd227022f4c7e51381124e42984928bc705544db86128bbf000413945db8fce27022ecc26d10d9175e1308132865f0cbc4e043318662270219ac33513810cce19989c08bab095c03640d581aa26e206bc0d71371036e06d89b8884f095401541ad835a26fa0b1c26902c509be1378426835306a44df45d384c217d2135c00704d5174645389c28b9f22a44e145cd9156270a2e5c275135117264a589c48b8f253c4e24009801226ba2e2c9471389170e45089c28b8325444e245bf929a2712251c949138903fe07f89ba81fb03f44dd444d889a27121c7c2570a250ca600484a2852b0e3c1948b7b16fa2dcc5b880eb0b7e0ca45bd80eb16fa2d745b08b4b052a2cbc2b48b308b7f26e40888b5b16c22d2c14a8b2f015e2cc2194c32916b913ee6b184fb1ac916f605980b1047916ee4dc86e70a5211f22dcc9bf02e205340d345b7937e051c0da81b08207040c4dd45a98b522b62194c32916c9118e2318e208b6b118c70f428385062c122c7c58f162916ce48b88fc8b6300e402082d68b5f37ec4908dfc8b5b344417d8d128b13095c18885888b57311c34e8c488aef358c4078d64812b0b5404a82d689a7001412744c1990a0994641447998aa315c6238c4918762884619438786b627f41b240d3937203544fd80d286d30b744f282d880a7014c4dd434f921216020d7c1af137d0cae1b08a2906b50c8629b88f4853f202c40389d0853711e44e2429984360852146c369070e0d92140c41902d20fda132c9bb04ca26fa13fc4c1138909f619f880f1381046e31886330485037e12a84d281731ebc3d68242801709f42d5811b04fe0a4c5d1828106560c84005828d05320a6c5c18b85053e037c5988b2f16e62dc45808b03017215dc4dc40df96122c741a78b2f16e22c4406f89ba869f2cac58c8b29167e2d4c5ae8b6886430c8459c834f01d62d3a195c34f01d60cac5a98b6b00162e122d5c59b179909f65f08bdf0b5609f45e845ab85262e7c1d183bb0737166c5e54293873616ac1948b6b05260cac5aa45ab97020ca45b28b5c86530a4c5a88b4f053e0a561438b3485270a1c1908b3a850f0ca42d585ad05260a542d482868b5b0a0c58345ab8b1e2c5a2d4c9bb15aa014c56b45a79922001c64945a5999a001466745a399b60ac466e43939376364c1c98d948b4337c42038df288c7270c70e84631c35167671e82751c7d0d2e72280091c8d0cae1908b3f0696163c14c8b1a86430cac2ce8283064116762c78b1885072c0414189b900fe2c0a2cdcbc10c6a2f0a2ccccbf0e7a33022c8c9bf037201140d5423f988e08fc624458f9622022c589458d96e22dcc2f385e104a5162e6858d1f1a4234446898d05145e33f22c4c07500d9161e26c85948b0b094c133824e8b07155c49c84548afb1e3c2be458191fa29d447b457f8a4619ea278c9b906ee0db4278847c8afb1e54129457b921223ea2bcc3750ad915c63d9851d0a2515be0aa808b0d1e08322b6c7590ebe0d722b5c9c3114e29b4454455f8fc227022aec30b0602093a2adc407004d156601c830b05ad155e23189c288a311444e24553938a25dc44189468aa321ec43e824288c7257423189c48a9f07240e5823c8a9b2564438895081230244127454b939e096c10d82128a931cec40145478b3626e22a2c9f503fd150e09d81b50325150610e813b040114f60a8820c8a77072c03645378eae1d741214535814e26ea029c053137d14c61da83b3047914be4e087e714da1fa2296c3e105ad14ae3f189c08a2f228c4e141f1900607c43fc4515843a0852032c20d04260194288c21f049d143e03e80d48a1b178c2f289d08a17234446688cb119e094c2ee85df13a114266eb88d31bb1141e410882504a514160fd89f103fd140e424885313a114066238231189113fe2f485eb13a113f628e859489431f1425044fb903e206412944f9941a06b227bc887110a090a278c525138113be5fe8c1289db311c1118c48820b04144dd44eb8fd62702273c80314a22002272c9bf0362283c0d544e1918229c446244df8bfe17d226bce0504de381a0f8c16103e1041e08389ba820326ec4fb810089a3252c53589508117022c4dd44cf9a6a352a266cd9f04da3682263ce27098d132e51984528993159c4cd86d6896f12dc71844c7896e38ba262c8cd11962742261c97312d62742260c4551436112a25cc977097112fe3018252897b11840e684508977118422844b98e761fe225bce2b04e238b225aca3506c512ce3398671048512a63df84a889631b5453586da895f) (ReplayFast.packedGroup 6 0x1e2620983f68f0b1cec4644225922e0894463477b8512177a1c0c3811086270214ec033084d07ae43885c880df021403741618ff207ac401816104a507165fb81c517f10a1e600877081d70a1c075829c8eef01e4355477399e234123b8cbf7037a2fe23b6cdbd1b951da61cd83ba8ecb307c61345079ac6141c6b2475f823a093a3a9c08701411d463c28a6f0f0d1d3e40181610ff11a6e34a869a8e9b181446885c28103020429480d48d371a6c4e8474b9ab635ba037c06f0ba91cbe656827b195d013e02786bc83d71cbc40181eb0f151d261b8835c8e8f37043a2cdcf1bb91d0e39d891f0f1509f613e824e8e831a742b884b70c320e6c26383ba8e7f0bac17683868e5b1a64129472b86c228b41ae4729984e30ea393c51f071d1c9628d838e8e43118422646f5937214a437a85948bd7270412984370a4e17aa38ec0ab015a08f213dc2cb04f6270238dc05f00b6036a38cc919120623fa38bc7210a311c561ff803b05a91c4e1088a0d04251c4605580ad0d611c3e49180088e1b0254355818e8e1725644e28557039a1142384c71d0e5617ba383c23d0a9e1892382c1390e07053c2eb46ff937202ac3594625827205942eb44df8c4a137a37ec60504a51be6439887504851676439859c8def08f42a781328de3233c46882528ddf020c4dc46eb84ca1b5a374c1b90072113a27cc9bf09f206aa370c62b121224022cec71f0a31143e4dc82470a1d097e12c825f139d0b864e0827b12260b842ce89148d8f09dc2ef46bd805e02b40b384268d7327042308075065912f625e89c48d6f112c35ac1d703aa08f2359c9b9048e01c406a46b187620ebc11e418b8316284c0c646af832a1aae0da81b9049d0d3e315834e8d4f091c09c818c8d4b00c40b9842685770aec15e823c8d4721fc350c7350bdd187e41d838113810e8641d883913720ffc01d82d6864f16a431a8c530bf60a2c63283270b4618ec61f83a119e617f43218c550982347430484cf18d234c46a2837b074e33d46848d1f1a66351c3258d5d0caa35bc32b8d7f0cce0f2c34e8db3096e37041d18dcf0696377426385710c31186e6dd8dcc879336bc6c583c88c2f359c6bc46139a7e3562305cd3f1aa5182668b8d2c8bfb33b468044c199da341a1d0c4c10741168e26085a28bf7313463045f7989a319a2fac54b186d16a66118c368b43308c61e436f86de304a026c04d17dd16665ea8bee877f01345f4439f97aa2fa218fc31f0c26346218fc31f0c16340a18fc599063e0e7c1df8cb48b331664677431f8b420c7c3048c788b4316842fe8c628b43166c2fd8c4e8b37152c2fb8c388a97152c2fa8c248a970dbc2d48c14874b286c22f845b0a950dbe153859b17fd0a9e02683a517d501361ce836f17ad00ae007800d04aa0134153802a872b216c1ca458586161e4c3ce83010b091676431872889eb269427a439993461e821cbc399072d0a1e143861e853b0a1c5b0829d0b422de21cec287073a16745b144638c2e118a26bc4d70c351a7630b861a8d2337546f146799ba6378a33acdd51bc1199e6e98de08cb336d46e346579b6a371232acd8307b519466b08d748c9f357c6ba464b9ac235ca324cd5f1ae5191e69a8d4c8c8b34dc6a546439a1a348a320cd0f1a4518f66878d248c770eac67c428b98da0a2a31ccc6f051518de6228c588c6b310c62c462f988a316a316cc1b185d188e60e8c308017002c60546218016302230fcb6107390a1e30f8287166d187e5998b4c869738d41a543bb9c660d2a1d1ce351c710e6e7198e3885270a4c5f942e385262fc2005c29300162fd214ac2e317b10a4e30f839b07760e8c14a82931741187e1718bdc8c3b0b8c5ed434b9c6e0d2a25bce29096d118e70c84628c37385c23145b59c2a16d230cce130b69135e6f784d68c2f37b426b458f9bd6163a2b8cde90b1d13366f3857087b736441ed43cb9b1e0f2a1c9cd8d099a0e4c6cc44cd899a3692309ccff0c17166467543ab997a0eaa1d3ccbb074d0e8665c83a08b4b32dc1d045a399660e7a2ccc3bf0b4616946588599198516962d28cd08b47168c66f428b99020a2a1bdcc7f06f50c9e63e83268b4f31ec19344c198ee0c7a1dfc609077e169c63a84c1190d169e2d38c948c13317c2fecc4b0bf730d42fbcc210beb30442d4cbfb0b372f9c1d2c36f17a50e765bb829c86df16842cd83a5073a2e645ba836e8b37166c5e245a196be16765998b4885072b1c14143df958a0a0a1a5c3df06961674721434b8696392a1efc3df0b42167472045a18696392226bc4d71c0616846fc44d789ae38322c7c58f1c0216846fb458f89ae382a2b8c5711bfe16846fa457189ae38221edc3db072636721edc4cd1b510f2e1e583931b350f2e2668da687930f241c98d96879313346d143ab87560f242cc8cca8793169466c43ab8b46339a1d3c3a70756166466443ab8b4a335a1d3c5a319c90e861d083a70b32331a1d3c5a519a90e862d18ce2873f0e7c1d0859919890e862d28cd2873f168c670428b85160e7c2608c8e873f169c64e437b87b60dec2608c8c86f7169c64d432787960c9c2608c8a864f169c64c431f87920c7c2608c88863f169c64b42e385c60eac14a8b9d07410b8e2cd8bc8853b0a741d3839f06f62e6a14ec59b178d0a0e193858f05060c7c14e82e30b51137626e803d1371))) (q (ReplayFast.packedGroup 6 0x1d224a6c8d113821bc4292843e929707241d687de83ef01f412381f9143207da142c2850bbd25264dc837f0076034a4a3c9bf02d2069a0ddc1bb036e273a49dc8790966254a49cc51d071d24de3fc8a790ff524d642d884f06c920b641682b106b924ce02c805f11ce0282498c8ff14c223d2497cd471bba356c6e78d6f123221623f1c2a30fc524b63de849887eb1f041fa492b8aee35aa494c03f01bd249e03e81f880871c8c02148ad86e6273a3f1c36d06c91ec63d888ac8e5f376c2c7465993820ccc4fa83348c6f346c2d687f68c5f18dc3178c47189230fc5108c328caf1d8c47b44b189621b5424689c487b70f6c32c45a787b6195a2d2c5a70b490b8e1718c0485270a4c60346598fc619621d5c7e31b850e9e1d3872f075633ea48ac3a719ed1a8e1d38cf4879736041e541bf837e1a8a487c0f312291dee00a877a915b03a4456486d81ce21b2447c0ed111e14dc13d85ee8ea7007c3a9417181d2243a080c5570201053e0b8814e8e2f21cc38b47ad8f7a1a8a382c1650e091a9615986a4882b10544e1449b81da126a017c04b005d0a861d782a08f431e4c2ae879d0f411c0e1d687028b3b1eb42ce45998c3a166218ac65f062924963b187610485248e4bb85c08b7f257c2df492192f616fa48dc0bd139d07ae4e287a712ee07aa48ccd7f0795245648a89c28ef71ac43bd49158de2181424b49138c02174a488c8831389243e07187a50e7222b2486c883123e0b2243bc8771385242e26a80de862b147c18a4569871a0d9a24dc0e701c2197424d40af815e15a44dc427384e6195a017c0a502ce00ba476c8ab115e273a1a1c3430aee2702475c8391381040e4dd810313da041a473c04900aa07f2472c86f123e1b823f2cd6b07271f946bd839291af1bb44584113822626ea02fc05d00c607f202cc05900be07f246ac9b908fa29142a348c18c561bb436e88b98cd619a412143439ac60d0c6b247d396e62dc408989ba8f33270c6db8dbd1ba21a4434e84b70f32131c30c87d30ae122de4b285ca9167092c458c6d514d21b4a457cd110612344a456c5510e3e17ba455cd13060a344230bcd11145e344a1e4c617079122a63b0811a850f18745f28bed050e26fa453c5750ae613da452c6fb0dc61b5a451c631110e23d2450c8391061123e39d848e911b06544f481928db31b4452a86d8822304442f089b89103197c29f8724856b247c15a487f8ac6146c32f831481b303644dc48778c0e242428b486d88221c9a435c099049d21a661d8c50873b26e45a3839c8e8f1f8c3a348678a0208a44e7475388461d4a288c21d0a212196187846108ad218e4e28473039a04123dac7b50f72090a18ac7b90a7e0e3a150c31504ee0a843bd486189b2037a354cc470d52312242fc2d9144a0b5a051c0a3014a08f22d8c0950b62093a42ecd6f1bba35fc6e783cb10b31f8c6e04855944a0cc2429c52504a521462ba85730485213607e89fb01fd1c0e0b887028b8704f42e148498cda25ec4a9410193820dfc03e8330808f011c08046ef8dce14a42ca407f80fe1bba423c3ff10752116332895f12a5210e336897912a520ee01d818c8a5b0a9429648378e7217ba419c95b12a5084610a89f7042106b64df81ad13d606ba415c139048e07e2413c24f006f0c1c1bf803705ad209639987fc904709740d3482190e225dc4a9480390e2200a40cc6d704ca06c2408c2770479203e03d8330895b122c1fa41c3824e070c256480392ee12a44a947f799fa347467485fc8feb00ec20182d48fd7035402c80d680cf0634033818e80d307e403481fc821f09e416e410d821a043c4e7439d81d60e743cb8b5a8fd3118419647e7937e05240da81ac8f4309a41294741891a1b622d7c0a7137215a436d40439382010c2f443df938616bc6e886910fa61d0214ac3df17ca26fc5e88771052a2fb460046558b5e1d02231c5af08c509ce139865487931e8413983c8899b16bc266439384e60e4a30ec3df0c39168e39785a28b4b1cbc2d243a78e5e0e9a31dc72f0c750b8e1ef82e285070f7c14a404d85060f7c026429387be0a4a2fac3df050617d22cdc3df0506166a18fc28307be1cbc18f8d2c877f0a0c1ef83be86df0f7c141836e854f0f7c14182a6873b0f7c141839c81d70f7c14180ea864f1e8439785af04e60c9a2a5c3df0506152c61e462d801618b2311c00b0c451a762d7869c89af16bc26b458f8b5e163a2b8c5af0ae119663d086588caf1e8432b43cb84e60f2a1edc2731b0a0f6a3f2c7a11b611f8e3d08db28fc315842b282428fbf05442eb47dd82a608523d9c4ed18a91ab6481890713a11aa635686a904a5036e12986f10e62230a06cc0db13c603623d8c7b10f66090a0a7c413029e069a0f5c95903d51f6e68885851a251f6615482af04791f5e4e2866d12f617123e9c5091bb91f3e14183df17ca0dba3e6c2f505ee273a3e4c84f10611f1e4dc80d713e2036a100c077043e0802287c9b900760dfc28747c3896e186426387988f5f046c47a4621891a26644e2400b87be18840058be30ee1002e171800a8f4336ac4448dac87bf2e5409e8b9685070f7c01f82828f370e044dc47999c760d2a3cbcb7302222dc224dc24309ee184424d402f805e109a041c0830a520cca3caca490bd90b2e4e082cb0a5214aa021ca4b09d500b60168043084d) (q (ReplayFast.packedGroup 6 0x26fa054c9c30152055c0bd81cf07ca0f9c4e2831d089602bc48f852502b905ee1f383e5039e1c844e189c501520c740ab86bb08950576437815d0f4a11d439d82b5118e05ec37884110a6e1da235dc86f02ba0c7405783dd07d20f9c48f87a30f4a29e423a873b056a046c463817b0a6e26ec0538a310702157c44a8901132a263435d850b1455055e20989be815326fc1f383e5039e02a43908a4b02ae271405789c307ba0fa41f5891f0f12242c4dbc3dd07d20c6c18c8347136e008c16a49b788da04e453046f786320c6c23681390ded242e4e281cf089621bc5298475056a05ec29b817104861da6274811b1216090a270c6f1118e1384398860f04a5176e045821683bf356c5268d6f1a861da20bac1390bad02a61f489c507ce26ec0588a01016602a41c0883906ca0c64236813914c226fa054c9bf07ce0f940e787210bb607a405983e91442271405789c307ba0fac3c48409082e21bc0ba8a09027211b4226844b08b6077c22f8a570dda02a40c1803f0a8e21bc48f825d0f92294c52c8a0a82eb270c1ee83e507d20fac1f3886f016628840e780af136e05d44de85950dda290c5274a6187ca1bda52fc983056929662f3826a94af02bc515859502ea26f64e1803f026202a412986f10c7e26f2529c73b08ea29464a688c681530b542278373036e271416a8347089a112c22d80cb01511c864e2830f0e41293e20b8409138a0f941ee83e907ce04cc236844d08b6117c3e48a0a8297052c0b14a2b88a600fc515847c917b22f412147918f26094a34cc6990d2e1a6c3c882528ed3355c48c8d6b10b20e4c6e78dbd1bba372c26b8ddb096e163c3b486198c32131a505c91b115a0b7248dc0bd141502a616a82d90152246a503c0bd140d282e45689cf013a0d92503c8ad139e02741af49fd8a6e1eb24eac88312ee254a1cec9d5073919165038a0b0c891a4650586908517281c505828a8f33282c3cc43df94160f7a3e7c9fd13aa1f3a32aca0b0ca9182650386088c8f281c32344cf940e133a026c9d5009917d64ea89fd0be9166e4ea89fd0b350c7e4ea8a0713fa0c7a1dfc9d5077d0dbe4ea89fd06dd0a9e4ea82a681d7275407543279416281c19344ef93fa13ba2a5c9fd13aa152a316c9fd0c59002e4fe800b183630c225bca0b096d131e50584c6949b281c6984a4993fa3062523c9fd182d29165038d32948709040db8192945b266433886730a6e046c48049eb93d60b723e4c7590f91289629486e711e204c42ca48f18dce16ec5168452917b13dc30888bc8b5f289447885ae948309842364a3f930621bc51ec73b118d11564e28455143a113251bc985126d28ce4dd838d06b528c61ae8a0106c927ae1c089ea8e5b1a5c3964a2f810e03fa516c03f14570e0416a4a27806602cc0154a25815e1b5a213c033084d288e2de835a8f9320e44cf85670f9106664cf85670db906060c08199118528861ba87148f87282c26b87c28b8704f424b8a7f0b85287e484862b11ed20ee20389091075286e4ac807d138128664fe89d5077e13bc3b84a158bee0dea448c6711122258a508ca2705a50516030802910d504d60a281350bad283630b8cfc9417388c4c28e24940f349c5038d270f5634a2503c9c1062634a2311c9fd1832188a23ccc4108f128164e289991106171a501c48d0da527fe0b589be93fb30340e78c0e8f6730cc61f87b293f700e416b49cd93820e1c1b289b906ee27324a8cdcb1ad625424fcc37513c127de01c82f910bd27d642c8dce93e71d543ad824293e3270c46785cc93db17ec2d149eb807e16524f3cc47045a31224f2cc1f09da309c43449e3871a029c1af49e1871a029c1b149df93aa26ec5ae8797054d277612187b50bdd276e29b875093b30c741ad426f84de273a4ebc511042d27264e489d5965e02bc598498b985230ec4c549d38d4634224e6c5290abd0d861b880a706c1272e3308663048508d61f082350f9927260758b5c8ba718c42e948c5918629cc46249c782de05b423649bd8c0615aa4dbc54708fa235401f824b031922b61b588ac936b34442ae8d1293670dec6288c64936334443d08d1292a30e4c6de492f85d60b9c16c4637898218da2d2c05305d21e0202ec32d00ba0cd21bdc9510b490a2e4a8862f18820a2c62a863b18d2190c1bd84cf0d46192468482731a3e199c699892f0ca9168e4a885a2935f25441bd463992a218e24d6c95105150c7e4a8831e864f254419349ab86fe27024d4c883134f247c47f46919b920eac6e783df0d2236f432a8db90a1237724d2c30f06da15b2213c0b30096109a4d1c47505691dde19a833104f21dda4afc45908ba06ea13ac45d04e91d1e4e2895f0f4e1722322ccf11a16162c31e8d330c8a351c3248d5b04e635bc33389190e8e19524d0c9c513361edc2e2499d90fa244a11fcc47047e01ac4e7476598aa11e42d58764932721f41a74991930614fc49b498f9a221e74689498b89da31424c4c45f04e922fe45e8a7d117d261e4ac8820846308c410a480990122702429c07701b9164e29485929013214c21f404393822024021497f9336210a4bac2210436273a4b9c017002211b2081c0870205144e299851292db18442e9496b8ae6046a4b3c91f07ba23f24b1c9c50f8217124aec9990db12546639824b18e10a4e1498be517d9253e2458749861e) (ReplayFast.packedGroup 6 0x2a7632d8a9c956f1bc44634ab5909e1d0a559c91f11ea259c15882d49563353c6ad482593061cb421b88248dc337244e18db70a121b82557c4ef0b412ab66a48d5b1ade24641ed875f13852aae2fa84ed0bf51d7e6e485090cce36dc3af47e3861e1f8a275c89309d5259e20389670e6721bc4e140058e661c8c0024aa9852a291a553cd1d14992a963ae8757139516ae2d58c5095470db41b14aa18fb20a722f0cb73022a2dc218fc31f0c122dcc5b887d31a22344c2f087a0953f1b9c3f08a028db71b6c36b4a9d8dce0dcc36dca630db52a6e49c82429533266442145ab8b5630ca54bc8cf0e62231a37ec86f0b6a29a2280c6fd0ad508b612e80fc84530a8c1148501045a1a8206dc0fb01ea03e406d422f8c0a15aa116cc47189208bc11683e094d323f45348a74952b267c3ac8a74831f06dc0c74a938756373a16fc05305bd183632e860c94c33444689898f0f2118de6748636817f02fc2ca47f797a226fc5f2877114c1185e52686170fed2a4653a89c2951f13b46284a8d888a10cc0fc4a8b815e1b42544c25905311bfe4dc803b06ea1bfc53e4a8798d226ba542c6b104fd1bfe37f87d886e7196c37386d68493120c1b9824894ff1ac44314a7d80761bda435c11b0aa223f2020c04110d529de6008a4694eb23e453f88f494e70bcc0874a7182721f7a536c2b10ded29ae68d8a4c94d30ac420386f685fb0bf44ba4a61873e13ba52cc1d103a608f21bec37d05b9295e47d8a6311fd282669c8644858316f419541919a221f6c16082c3036a06424c4cd1f0c9229141398d470cce356c4c441fb83f628240fe4a5389de30a2527c19b041922b604587128d4322b416e45b58c621a8408d44cd89de16a2263c4cd0b6a131a525c5fd13621822521ccf31a0928ce1c98cf11ad63414515cd571433346c5268d4294171bc446149d5880a273a4c4c85d0ca9261e6ab87e4929731941bd475f90b2373c6ee87458ae21f0a124c24913110b7616e89e905b51b8633388590e8a1952275c89509d51a966eb88d31bb109164cc88790dc1063e122818e8c1b184448943e9804626e41f48a208097012c05286a4822f045c3af45f990b60e1c4dd85c1805e11b227ac73b134611d42e044e38bf218342e9438589ea138a018c96f118d00ae018802a849b09341c28988927f1ec43054845910626644bb8844909b11ac22d85f28f6317f430446f786ea0b5237ac84d13751a8629b85ee8b83061446343eb811624da1eec7310f261e0a1b3c66b06cd02ce1c0885b126a0d1c4dd80b308d906fe52e89bc817f04c423e409b87120dac1af402381361e9c04d8999138621e44ac80230b8225dc04d4023813626644e189590d42008c2b287a713aa19c425981bf0f61008e4e1809b12b2008c3d3899913a9008e35089c3013621e41f283eb123e073c4a28023015212cc12a846d027205d44a586f48047026c4a286a1127e270c04d83e707d2008c05f836d08f6256443c891f0f9202a41ad83dd0966216c37b8413137d1bde39d8781118e13a44a646f582aa0b221eec3e907ca0f741f38281137d1a8648f809b138621e446f8757145a26644ac87a713a91a3e2b287e1082202a223dc38110720d72062c8390b29026e4e2809b0189102629b819686cf14fc49c40c5937e0f941f483eb0dee109c4dd409b813607344e240bf86ce15b41ae885b1072267c418409b87ca0f9c226844b017e008c4e289c307d211ec3e4835b06ba216c04d80c510de268c39d8475126e1a3c0458155019626fc204825f12ea085a2d7c4370a4a14ba26ec56714650d96334866b0a6e22e42a880a8868f0e0441c835e832f1c7c43d86a081531c7c3504023832e02a44e180230f8225644cc89d4804726fc0cb89c5068e0f941ee83e90dee008c16a41979386065c054899903bd0a1e030824e83e707440ba41df8f4e261a0cbc9bf16ba03ac1438a47137631741f380a706ca2f9420c840907ca09fc1e88dc9138a270c284886f015202bc6db83dd07d20fac48f8d4f0aee11d439d82b5118e233c468858d0f9228c41c0819703be26544c6850b14861bec37185ae83bf1cec36c86d3114a1c0434286f3145613120cbcd770ee20b8c3118a49185a18bc4d68b45143230a423c8c69135e0e9c67e827f019638444e28c33039a13b422a846b13161c8422f8c651a720dec48a8d090c7a133c32482730cce077c2d185fb0b5217d460f8bd103da07cc37a84dd141606dc0cb4a439196234439d84c5053e212c2ec89370a7215f2515c84b126d1f263d187c893e3131446349bd81ea03e427041df99fa33cc2c58d05148a1fdc6a381de86cb10241f383e504fe0f4406589c5138602a405783e911e626ec50083648a07140c41843658c6218cc437817108ea0ad4208811b02aa1f2449c8365011614fc0e6846b04ba085c10d88ac8e5f37746e5872f0f8526de07980f709c1242e4e1872313e117be38f87370bdd02a605489be8f5b010c404417b8e3e14aa054c0a90ce219cc29b8a6b02f6270c4ac8879015e0fa41f3891f0f4e1f2439d897702e2145446384b3136e26ec518838106da1da44a646bb8ce219cc29b84b30e6e1ec20bdc413137d057609c894a82af1c7c3d640a987ca073c4e283e70152155c2f9844d02ae11d44df89c310de0d1c1f283dd07d20ad40aa862508da008c16a41578826)))) (q (q (ReplayFast.packedGroup 6 0x30b423c8c6b135e1a8c2c58a451a9215dc311862f0c7218ec684863d0c8e192c39d875d0eae04c435d8e1119fa1f246bb8de518661dc42bb8b5d18ba0c7c6a28d5d1ade24641ed875e819705c4206891f14ae101c1248c1f0f9235dc67485771bca26644ca848d069a30cc27681cd0b5224bc2fb85a306f633cc31b85fd0b1629345228d490c8e192c2108d431a8a34e4304830f097a344468988ab115e032c23584f506a61612206cad501a20d9c6198c5d09da16a44978c650b460dec67986370b1629345228d490c8e192c6db82730cce1d146e78859123235bc6a78d5a86a7273c1208540869b241c48181710e76260c52f8a3f06ce04c44db8611119a224c44a850b0ed213843f684370a4a14e42aa883f0d3e2742175cd6f12321d7a0f0c841116d06862bb8de50842350c6a28d390c120c3c1b684bd131e24d427a84370a91065646288c7130a15ba098c98315a102ce11489bf123e02cc0ca873b1372295c0b884070262241c481822f0dce14a442281cd0342198c3308677139616d456a8769132a12344dd825d05d609740e689b90a521cec16181e1039a26e4468850b0de210dc22985550232022c3a88213043a1612175c2d3007e24a421780530a1623144638155130a25bc10884ff03ce11441a9834d051d06864dc822f039a1cec52b8171080e04c448386e70a520bac4ca81a1039a101c39d82c3137609740f0890712d226e437385290a16225c2dd867b107e13140cf86da83430b4c01f86ef085e20fc0d042eb94ae25a456a86eb04ae1c9c3ec808b029a10320cac91f0e7626e411480b314ae05c4203813119d22f44141829314920a545238c2d13921fdc6148479045e30cc4c58c6b135e1a8c37385290c4618bc31c863b0f9226fc6e4802711e20b6416a803f0dde20fc0ca88451c2214246bb85771bca198c56a848d18ba26ec6328a3106f60c3c6a782ea832b247c52b8907045e1b9c39d8195132a06820cac91f14ae101c56a88f50dd61c9c4ff808b03291086708869083c323144638155130a084456581e10315103610b820d083e11d444b88c685d734e43c841a18a16231c4b786ad03421b6a098c96913721b9c294837714520db4377852f0a56289421b889f112a0604463867b0fde272c08c8780816726e4373875d0eae272c05988d911ba1b4a059c2b1123e04c416e89b90e7626fc175898d14c62654246840d123e26e4117891f02621d743ab89cb056225a44dc86e70a521cec0e681dd0a6e098430089130ad6145c20f88b50a1616ec05987d1100a1524456440d91e2142c46288c7130a07343ae875713961084393840d1375108629b86010ad50bae3ae875713960ac448f89b9045e1b9c39d89bf0dd621ac2c0872713fe022c17582dd0842022c2c089ff0eae1d744e589b90dce1bac05d4421804e0652206c25d0add07763e482570e4e26ec045825d146202ec18c819b82ce059411e41318eba1d5c4e5896913721cec1bb836d05d61bbc2dd8725026214dc27187ac832b02f412481cd042607740f082fd111a032c52740bb93d2101405d81cd042607740f081950372066c17e80cb0419084e109821702aa268a175c969137214a41bb836d0dde16ec29781310fe22942117c9690dce14a439d898314be28fc32d89bd110218442da853711f605c444b88bd0cf61da43964229938626e417582e705ba0db469c8ce917a20a0c149862314920a545238c2d0c5e27243fb8c2908f218e431d85ad045e307c2d08a8f18d626bc3518641099e0ddc4df840d08421f246bb8577123e37942758c33045216a42fb837b19e2162c5228d470c9624bc2d18637149a350c6ae8d6f12320f6c4a6857713720bac17382dd06da34e46748bd105060a4c3118a49052a291c616862f13921fdc61484790c7218ec2d6822f183e16845478c6b135e1a8c32084cf137e1034210891f06ee13ac1148c330b5217dc1bd8cf10b1629146a3864b125e168c31b8a4d0f9237943ae86bb156218843ab875d0aee26e417582e705ba0db469c8ce917a20a0c149862314920a545238c2d0c5e27243fb8c2908f218e431d85ad045e307c2d08a8f18d626bc3518641099e26fc2068421123e0ddc2758229186616a42fb837b19e2162c5228d470c9614243e48d771b9237946a78d5b1ade24641ed86670e8a373c6db8858929b25344cc848d156125360b88de515aa03444f5492f98ba17ea275c73b1306297c51f8367136e18442da853711f605c427588bd0ed210da117c9b905d60b9c16e836d06ee1bbc29486e70b7624bc0988407138625a43d6894d045d27e6151837513f228d44f14ad591ea28be0b8811a884f059c21342d985b226e2504cd4f1411044e4dd8113145d2b4e302841e95a30d9c45e47458a122af46ee8e110e892b3e4cf875911e92b3617582e706ea0b72565c1cd03ba085235dc9990d76077a564cce91bca259c6db8999091a38441454ac7841a015410a44b586ee12d41a347919b6e1912002c791000927ae55e8e110ebd0b664f582d8925f26e417389eb125d2b161878aa28b5716ac4c54ac39a720c9a348cd5d0d211fb621b86f10a4a1fb217ec2fd0a212ac67088d771562350c348cd6f12320f6c3488ac1872635ac55fcd4f1aad001621b86f1000a094a55ec4b303bd2aee4cc81de957304f40fc4297861e0a5a377c6ef1371) (q (ReplayFast.packedGroup 6 0x2cc43789c2816f092c36940b3816627144bb89990a2a270a059c131042e267c1ba80b318ba2664708848d14c605641ce87f7159a33f401d80af052a291c4df891f048e143c3e387eb1a7208a44e185091b6e33a45e88283052629246168c2908f231a44d786a306ea35dc311862f0c7218ec01d873b1b9215dc6f282b114da1fd416e835f080a02dc6a7885b019e08fc56486451a260dec3d08c65101a262c2738c328453295c203831f0dfd085e6748bd105060a4c3118a49052a291c616862f02b20e743fb8c2908f218e431d80b3026200ec48f8acd06ea2acc62e8c69135e1a8c67e8d090c7a18cc5a380af17ca26fc3b88dc90aee379428789c31b6e34e428486fd099e03a42b989bb16ba35dc3cb854b151e31941bd8cf10b1629146a3864b04e6199c3a28dcf10b224646b78d4f1ab5056609880b3052a291c4df891f16ba03ac3fb82171332123462e8ce917a20a0c1498a49185a30a423c8c69135e1a8c311862f0c7218ec4dd81dd007602bc0ac89c314ae1a3c20382610dee1f6423680710a75085e05981310ac200ec48f86fd138507761578426826333a45e882830526188c5248295148e30b431789c90fee30a423c86390c7602cc4dc87c9137e37940988999091a317463489af0d4605640ee80d30d1e270a0eecc33131631946a7837b138615dc6748e11137635dc0578dc90a121a3c13081dd1a7236dc322413193921fdc05989b90aca247c10b86cb11ea1d5c45c89cb1866307c27685a9125e168c09889c2842f02cc4dc8561123e08a44e487f7016626e44dd8a550ac21f2405789bf05621d5c29b811b0b02034c61984ed045e034c0e6842704c211b439d8529138609744b486011226107c33d8155042e084404584750ffa1fe4405880710b6215c356835b033e1d02117cc1f0b5224bc2d18131138508a656a89c283bb0c3c14b87d902e301d429d41599c2226ec3e48d770ac202bc67485771bca0ac429b89a5084e09840698d3908da353c61984dd131633f46328d0906f618f467884cf0b1619245228d471ab635bc48c83db0dc104c62bb8ce917a20a0c149862314920a545238c2d0c5e27243fb8c2908f218e431d80b31372158429b80d31866262c63589af0d4613b42d485f706f633c4685863d0b1629143238637149a352432587c90aca379435d8e111aee15dc6a78aac81a7184452f40bb83aa075c3ec40b381660dd45668cfd00762f44141829314920a545238c2d137e33a448f89c31b6e142409889bf016600ec48f80bb05620abc52b8407063e1f6423681d300e201b44dd40bb937e02cc123837500761cec48f8a7d080e295c3ac875d0eae272c069891f016629f42038a570eba1d5c4e5875906ea0b744df89c312d21cec29486e7045e073436d82650176298c24681dd0a6e098430089130bf215ac20f88b502e102ee48f80b314fa101c52b875d0eae272c37389bf138608bc36d826506ea0b7401d8a690dfa27fc393808b0175034e11481cd02b212344dd80a701a609743e3835f03ca03941094159923e1cec0598a7d080e295c3ae8757139608a41ba82dd137e270c01d8a690dfa27fc39389bb0116097405d4131983e309c23c81311866279462e8c6b18ca26bc1bd86a306a60ac453687590eba0c9c3fa82dd080a1aec708834d018e188451a86fd02b20dd42cb8d7718ba0a545238c27186630ec0e684ed138614246db824700761cec5e88283052629246168dc90aee188c6f289bb16ba029c12e80eb06c61fdc04e89751002084c406808701ca1e8406e8d1300fa2b0a193cce917a20a0c149862314920a545238c2d0c5e307c61384790c7218ec0988c3313ca31ac4d786a31a1218f462e8c6506f633c42c58a450c8e13b44e185091b6e37242bb8de505621d643ae87571aee1aec1a6862107d6270c3ae86bb1c221d646bb803b14da10141ba82b105ba1fd40988c5d052a291c6138c331876073427685091b6e1cec5e88283052629246168ce91b9215dc3118de50dfa24e4045853313762d74053825d01d6065410987f711a21bc45308003064e0bf469c848713490fae1ce87f70b5217ec2d18637149a352432582730cce1d146e78859123235bc6a78d5a86a7073401d8a57080e1bdc18f82af0fb211b4038806d13750d367088d7719d22f4414182930c46292414a8a47185a18bc61384790c7218ec6e485771bca26ec0538749141104c64e1824706ea00ec52f8611069a1d741b2873b0eba1d5c29b81310a7e148406989ba869b270c01d8a57080e1bdc18f87d90dfe095c1a689950df90c7e0b286a68453260c45e81a18a7e1c9a0b8c3eb042502ce05989c28197274442b8782816708a467e8ce917a20a0c149862314920a545238c2d0c5e27243fb8c2908f218e431d89b90f9235dc6e48577123e379428480b3183e16845478c6b135e1a8c684863d019633a45e882830526188c5248295148e30b431789c90fee30a423c86390c7602cc60f85a1151e31ac4d786a3045233f4684863d13721f246bb873b0aee247c158875d0eae1aec0988c3309da16a42fb892f06f6168c67886370bfa162c5268a451a92191c32581a10c42247c4df89b901661d7439d8757026233a41148cfd17ca2d1461984ed13921fdc60f85a9125e168c2fe8295148e30a42d08a8f0bee0dec6788637149a2f4414182931492) (ReplayFast.packedGroup 6 0xb2a03bc0771265023e245808f076a1bf23a8c75911c91d2604b85108e8b11cc0a9820c8e7b11cc3ee47338dca1c9e4e586d28e3f309c388c86912950fee1ff8280849b0fec126470f892220da081c9bb0212040a383c38d14451bfe43c88488dfb1c7423b46ef891a26644e246eb92d2180448985290dce055420f82148d5f1b9c2b386d289eb314427a46a18c2225b444b88c88c1325a4300860913391a7e203873314ad1a660758b5c8d23231c52e88c2870b0e1416f43cf81e618141e7468b90de036a08ac115049d1a0e08d8a948cff27143368979140919de4dc8b4713bd0fa668f854081670fa40594669848e211a323c78f0d3119161ba8a308c771f8454e43a381de141a0a8c3fd02a10d2e1d1834a8c731ffc53787fc83331b9c0cc4637809611da2fdc1cd10c915a605385688be7245468441d783ae01b2128c25104e917064bb847502ad15562de85688a8b2dcc27f8b7082bb05b40ae409d87d20272293c5490419137e2ba857310a21be425dc71f106d102e1568a20879f196c396867a8777355c2d38d6b079d0e6e4bb8a3c837f0e6c1dd40db837e036a1e7c3cb0dc10f1629385390aa90ebe3908a3902ad0e961e883c708950a7e51c844c850b0a8c2b4426b85520abc31b425b8d7a11da11fc87b01510886075839e83e7347c28a409d839a02720cbcd4f0c1505f6187815186da28c204ec09d1375031e236829a813b031c059809d02a20ebc1d885bd078a28e44cc89bf04ba0774358846d02f9054606389990166027414d8319063605444df417d811214ec11f845082af0c3c25d4151941e0774383410d814e17041ae40d780760dd406a40c78442247c01d80c70a8a055c4ac80d112ee1382063c91f044200ec2a280c70166027412b815113fe26fc205841b141e035c056871103e61c7423687d90219054601d891f10de29a2086c5df079e09fa06bc0a5048e095c1ba803b01ae0a144dd810d03ba11a422d846d0d6207442f940cf88c201f40fe40c78166065c110803b123e02cc04e87c90a8a095c1b389bb018e0ebc1e283b106fa26fa063c0a7039a02941ba891f0536218c2108319018e29d44ff84df137e1f64017823c818f11cc123803b056229b43fa835f0136033c4e783a5053e031c086825b01e20544135823d02fa0a722a2c409033908864dc80b30bf6065e0ab895910f2212423980a5039a18e4318863302361f8425989bf0a8a102c20d8a0f1512065c04582210e2518e64ac8157123e29d43ae897709c1088611082fd0d410d562be835482af1d5c0ab45fb8bf626ea306ca6b154e263c2fe86a913d917ee05983c7013a02cc306809d016626e448f83670bf626fc29b81dd04c211b41e8827e8c1b11cc0e6827f063226fc507870506f902761f3809c8bf3260c39d88be8b43307c61385a1151d17966ae8d6e8bb311cc0e6886303ce0842215cc1f0b3613b44f6437d83ba08f41b2c1d708550d562f285d886932604387430388c2218a0ceca7514d21d742a840c7839a0a7c108409d813a26e405980c71386091c18189ff137e283c205840904ae120c51a819d013a26e418180b3137e270c20480e9146a120c2058a0f13fe18cc06385f9050a029c4dd419d88e6065c0e6829f042a06740d2888d0d7a04e4358823d07a6177a142c9b906ea095c123803b0fd603543e389bb021a077435881f3017a1f6411e81db050a1aba181c09d1372247c2468a910562259c53e429f85fa0df44ba40bd88d2116c082409d813a02cc06389c3017a26fc507840b0812120c1aa834906ce0b7423981cd05fa08444dd40bd813a247c05980c7091a2a44158848306920b7405e829f08e607344df8a0f05fa08444dd42fd92ea0c0c17e429f946a247c24680b315220ac44e1809d015e0d9c3ae87570a6e0d942a8886b04c22a2c45289bb120e240c38085bd053e0ebc2ef873d09ce212c356896112e21ff4342867f0ba6225c1384235846a08cc3e644098c62102408d442b84ba10aa04ec0b30c1a11cc51a8483018e270c0e687c9137e283c2058639032e02744ba8211137518e62398a0f039a102c51a8483123e031c2468a91056202744ba82111375065e15882af0552065c08d82570c6f1ac4383409d86d60d8c04e82dc8c4703dc07788088c1b0d9c48f848d138617ec3ae875706ca14dc2a8886b0236241c48186d90df61a1c34187010d1a1a2c2e9829f113a225c13886ad10961ffa304c67d0cf50d9e2b083668bf72a44318819702361f841b345f992b225ec27045f792a2376a2f7c46d0655170e12984370aa916d62b280d10ed116a64e0837f0eed12d641c84b489c7221c33084e2874f18e41d345a3935a0e9a2c5c6390c7512de4d6863a874712dc1d1439b896e0e6a2a0ca450c8d14865228d488a2b29146a342e385c62922149c293149113d663589ae89d7300c52344e1933224ea26ec0af09b9137e0e48a70884f21cc2f740a98f4a02a2210c84d1389103644889c487d711cc4d143b781ee243a1cec0d110d90dee008877a86c303a44474353803a1d4a1a6c889076d092643a860c814b1014124402b814a00aa193c5c31385053e0a789be852b19a443a861109bd08fe0f18218845f2aac2d14229861e0d82023c9bb0216011a0fbc46103ed07e60e9807103f1085e038806c82b30c3c1b8872a826323140bc856a8167))) (q (q (ReplayFast.packedGroup 6 0x6d402048f784f20b723a6c74d138913be3b884ee91e314dc113488f923e2b3a3fbc05102251ade4c289770d6e2712306cd0514d6183468946998d321fda16dcdcf0cea223a159c27905b5083e6e7820e853b1b9c4e58a0282df05bc159829c90ef270c4378876878b1cb421b83c504a5201629c880d100906be4df81af13de06c2282c1cd0a092156315899f10a9219648f853711f51f76121873513b91d3643c874c8f8f247c54b478989f6000c13e475b93321f723a6c95b09451b4615e802e8cab0ed4236461587fe00ec04a45e396e604545b84575923e0e6a06fc7b7109e1d6c2ba80df132e20c206fc99701bd12ae6a18d5d0ca209cc33389330ca908ae05387c681bf18cc06f42279106081648f88f481bf15d43ad8845055a038430f873b109e220c48f89010802037c02984e9137626fc48f8883120208ac20082ad109e05a4102841902d21d3412e8947095508163a182050416178c3db87d70cda09044bf848b0da2099437d878913a2089c1cd45e38e9a0974255839b0b6e06142f181ef0b0a18541cc879e81bf1e043c680df05f62682422c0e301a21ebe441891f0f5d1e264df84130f121fc61e681a68f2725dc4918a670b891836535860d0f263442375cd431275065e1c981971ad908fe3ab823e853f271414f845081b326e421180d9049d1a8601f842e8cbb27142548552894f05a43c4417782ee1bc2171c08b094d0b461718bf705260a0c5e88a1717f10b3e01f82ce807b26e401e82d0864b19843754323864a0c8a304c8750d4117ee32e860884d7054c13545d991e226e217cc2a305f1137e2ec89c4881f1e8c26f4213881e084a2a5c3a90bf50dbe1b7854a8ef7038443244e786de139a1e7c8830fe103ee07d83ce8e1f03a438745b581c616d23a6c77b137d0c1e18389ba838b074c0e2469f91ee26fa1fdc2a507f50e0e1ff869e84a30e0c12841a18f5206820abc15713890ebe1d789c48c471d344e140bd817a27122e3c0f90c450c0e18189c489a31e9c42244cb938a132c22544a3938a171c53d84a2857313444e24073862e01ca07ec26501f9013e15c804e842f072c10b43678f520d9a13ec27d1ac5248e49189c493af122c156817c937b008400e81c0935f153c4eb49ad80761a9a2c1c55712b6286c415447588ea160a4bdc97b1381259643889228e6718ac399496184d213ea4a7c96112ca2742426c84d13890c8e13d83231572145a15dc2bb129d251e0aa89468e5f270403e832d138621e440e420f938636dc397404980b60124107405780c6015c107421d843a06d40b145fb891611cc2fd427d9aca0d0c13e472f9b7a1cba4d1c66512b6171a4d0c03f05ad262e13b85bc821f270413c810f1303026432c472f9b921424397497b84ee0cb2407c9c108ca0d04407497587fe217a47cc9c108c20c3c19647d1871a1f42453c91f114e2b3a36ac6d514ca1b4242ac85511f125c63bb8967942606a24a8c9830a7224da4a6c0af0ace0d8a3f6c37113c10cd605785670a1d010602e8041066917264e2899b0f6e1fb454087d683af19944ad85c880e701cc0eb494b909e25dc39d87b70e9d08d61f08235129301ec0fd493b9aba194413986670d3a0d2c30c8571126737746e78859123220ce55f8d70903b155c23085c68bdb114c21785ed00fe0de41964815902a20744e844e78a96252a25cc84f09cd129e42784b8894b213c25243699ada0e4a197c66510650c1e12e810280cb0cbc1968097049e006402b806485ff02fc25342d986d20b6217ec21d043e0bf417f8307049d224603d889103f5249e1238926925f26fc355824f029206b210cc15304ba0862494c0530f012486248824309421462487c05b1121036603c80d891ef06d40a381ae91ab256c249c7b710410906380849283ff09040ff48c9848e144403b813b0a091ffe4df841900a21ffa45bc24b0dce252242aca8311ed0cbe4e08855065d22464e0806310aa2242456c61d137e2f945f687528ecb309c3d98c410ec911f64dc8529107211f2452c84f0eb21cec3c0489180c6016c19747eb815e0d6a0a5c24f0a22052a2d5c9b900761fac386454b939218745f68a771852152c2d584ee911f37742eac5710ba915a61b885689103198c1c7422d9376022411647c387220e240dd479b93762d743cb83be8bab135c3e186190dde06fa1bcc3790f35071600683e300ea17520e0cbf717f226fc0e281c081fb022c07e4873938a25dc4d0486d8e7628da2d0c30f12c5166e4dc807d048e2522277c9c90c3a2fb453b839f09de168460f859b09da2852434c15511850e061c08a3090cb12444b6477784ca1dda428c46d0e0d213625984a281af26e412380d68c07270c484886f0c05210626786488903147446a424d8902093217cc37508da15a211ac2f305f208d2131c2630651200638e835c8c07270c30188d10ad508d611b82348fff09742dc44bb90e612ea3fac155118912fe4e186f10b9e242c25f40778a2201dc12741159376044c08a47f1923e28b23f7c6ed0fb91fb64e2866d12411f763f086d283830704127442584ba10923e8c5bd06c516fe4e286650b7d1e461c98a2b1ad51e3e38e83628ef7097424e43158ae60c523bbc155034d08ee30885d2846f08ec11b824e8ed314c41fb475f84ba1d12382c1d10e091d4e3b88a768ea3267c3a846fd92d2) (ReplayFast.packedGroup 6 0x25c648c885907260cf24b3cc3309da30ec27a496585620dd43ac8a308e2333a40f985150fb634144de89e719e2294c38840eb81d613ac5f2822092a7294c533449f8c5a127a367c825115a18bc3d986ce898721c4261404d8c12013228acd210a29148669085208a8334842a049159a3e148231ec9150c7924ce48a8d0a8d471a8c31e490f8d46342a168c2d1185524061688c2c80170b440054293852630aa456c29318592096149800a8f9f1f3c61445999392166230ec9c90c3903ae07585988fbb196c4f2436f86de24ca34bc69710491dee52489c482eb27cc3ee416d82da05d23a2c96513891c0e51589ba8b5716ac4e2469993462712337c959141d197e4418a988c6f19bc3bd45b581c216d2289c7a90a25049e05881268a8f151c4dc40d181a227122d1c1c9121d12ee3d284ba8343197c0d044ad855a122c31b443999d210e21a9c6ab09f10cd65f282d115520cd462e85a3150e1a64256405780ae0d4a24fc62f093d1b3e54385a2893f127c2d1443988722f9416846bb986613b431a460981d61872256cc2d185211e2248c99910f20d3a21ccc5d096e0cd445680eb16b9100661984ed14410cd60058c2d0c5d0cbe4dd8b5d0f2e01320efc42301b907161688c1f001630ac31741a982ca05340d8417194d617f43ed89bd045d049e1888170812326ec12e8a4c80db01b44dc8561024e0714057806d1372159c04886cb0d9e06a44e0830f0959071629b8703138506a60ef89c2824f18c404840f180260712048c9c3015e25dc03689b90ace15842b28a550122247c4cc89bb0d76049c4e089d714e9024648f89990e7612444dd848b088a110c2208439044e160447882b1080e0984338874104ca024435d89c281232704562836d138618244df81dd065e26fc1b6874502a603c4043837d0d8e09dc04883d3036a06a2197c8bf02aa08345638089047a09dc2868090857726fc132815512e1070e1518ac482c30dd4156835e82b727ac0b0406d933201b44e1412580fa1184415406d90e2056c245806d12ee02bc48f8127024a26fc0ad848b024e2394200803b12ce270435d80e10385049648086cb024a18c40ef84a913820cbc4a98557143620ac19a82ba92cf056c03680af066a0c7c15d4127815e049c4d286bb1381070e484803b02b6237c200848b015e1aec207825500e205b4353415b82b626fa0cec8970f09056e48f89bb133201b44bb80af138600ec38182b1024e1d5c01786bb13820c3c4d2844508662414270815b0386046c0ce82611021241650d8583104608f2381c91f1332220c4bb80af114623d44d48845120a12a436589c112a6226c38187e10a1d20ae0e8882a80e30ab423b406d937600540068a5900e20c6c03649058f4e12ec55e45e1937601441164035924e091c09d824f084600d22d9c9050b65134e3e985e109a6163245ac9c31226180445a85ce82bf057c3784795937e10740a9879504ba01444b3470f84f6102a381c0ed09521c3a2ebc7030bae05542fc49eb93d61e02115c22b1371299e3b889be8c2f185c53541ad937e06ec0b481ac91d71f044e247bb8eb21eec18788eb1061115e230848b0752115a2feca6b154e28342fe4a5b94b627024d5c9c114b62962411c9ab12f51e564df8051083a208a2bdc62b0f290f7e437857a83af25dc0eb433d9b6e36f43cc86ef07bd0ce619e83390375235e156848b07ed05d61da81748f2b159c46b45478f2a151a532c0730a61132e4c28977099504465b98b710fa604444d845bf938a1e9c2df4a5d92ce069a4d3c6b1018d0cce4e284730dde07340ab42db90b20b6a107cdc90cce083a031c759134d016e031805b066514f6239853c8a0b04ec2824a5b86fe255a085c10b006b00d406e4a5184f614aa4f1c3750546278a527c8790b01214e0848852947700ec1ff8375055a025224fc765150d03164dc8567018903462288a3b093d028607180d1014129364dd8a2b12521bd2524c6b50535291e2ab84610cfd27864f089be93bb1ce44ee496192c209f235cc871065d0c5e4e083170d711c161d887048c830dc4400463d8c7a19045068d08873f27241cf40fb8dce14a44b480fa948b073c24686d6947b120c24389ce946f261413f45ef83ba17ba516c99f0d5d28ae028838d0de9208e4df81531045262635186431a12133c4c448a18f462282514cbed14ed28963ec8a2386ea2002439c7d90e3a0a5a2e6c5cd138512064dc88390ac612022d5c87110e50fe62d5816502ce0fe2062c0c5137128566b18d650686350c40f8a14944330fc62a4a178a620fea50ac9b114d51c5613b87149427050c0d8459f8a52167a508c63110de092419244ef97ca26fc5e884ee941f155c50d832c8fe30f1c3f844c3898627444aa895294131bc43484a05923e1d6452b44af921212ba304c9790c1127860a381b5035d1e4e01d840713c11bce3c989c483c3263437981e093df26644e249eb825e1e2a4f4c871152d1bfe4cc86fe93cb21fc08d819893c328444bf49df938a11cc26540c7818e2712487c14d0c49028608d888e80bf270402f807b121e02824d0c40712121ba2159c2f3056525fe203803b05a9255e4e0807d08c225ea2e5c99b120e1bcc41e89570b9517464e2867110e517362e68a5b0ba1251e303864c926717d42768a14849318c41244055841a085402a86aa91f7)) (q (ReplayFast.packedGroup 6 0xb5c15d81ab04ee00cc1f5895f0d6a1142181ccfd1a0a11ec3f8830288f718c43628d771bca0994373847b0a5225a411f8411137624e40be808b09730ac405d821314ae065444b841e88f737247088ce919e2353c69d85151ab619446db827309561b845358919136a0d0c6b7446f8c560d3c4c9887b0fdd063e4e1809b0ace267c0c786fb0e0221fc23d87c90eb2213c3dd846f024618c408d85510f6a05d439a871906da20c425c827b107a205432c446f933e1aba131c46f0722098a23dc567138225a43d1883901f6010c53d880888eb09f46b543cb9306131439c891f118d063e4cf85671386026c029847b08ea1a043dd851718661dc45ae8be50c122fb44f3847b08ea222404d899f13860d3c5e8822114a630ec3e48d3b0ace1eec3ac826500a61a042db800b120218bc67488170b1637946a785ad0efe29fc52b840711aa317445f8e11150e18f4678836d099e14541518a731ab627dc127865104fa1f4c6b78db70b4e1b841e58d6b1aae350c53584c1045e2d1401d818f04a213c442f45179112267c427875904ca235448f873b01421fc431f89eb0f6a05dc4c284bc89e3288425e447b8f92270223ac9c3133e159c3dd88d508c2115222bc36d054615521fbc96d02fa26ea1e2c1f3122a34e4535817d1a0a0a8c67e438199e2145212dc3810b2908c648f859883db176c436418d8afa1d0a09eca5508ed026e24581690136267c15683c504ca014c24e873b0b6e0ffc4e1809b133e0ab447488e30d9226344ca86e70a5204f41f2847b0eee06ac46289210a16099c2788230827b04f44e1896907fe026c15688db11d21b244c689950c0e15ac28b850b04f6176209ec9c312d214a402983ff0136267c15688db11d21b244c68999132a1b9c1fb802304f6096c13d89690a52145c2e6813d0a16280c0f6818c84b7115418e830f063227943118517086e04f439884571376029c12d43c5938205f44dd41eb947e1a2c28583c4813705a404d89c103d6275c4dd4231940616c2107c9191a8621646ab87e5041d07ae04d89c11386014c18781eb11120ea41f2877711aa0ad44c284bc83d7026c4e0836d055a0ffc4278759061e270c132805307f6129c48f886f0e7623543a189eb0d5e048c31888e10f6a05dc23a85b70b9e18142c2897505ba00cc13b86b68137270c3e486e700a608fc04d81eb11120f9423d87770e76247c490851302361b4a0f5c05313861f2411f809b07fe0ab44b485290dce0fdc011827b0da6048c318841106de26ec51881dd063207ac0b7c13908ad026e15689690a52099437380af0d8a1f840b789bb0bf618044ce87eb01360e4433d8155014a07340d88231037505be05787e102de2902487ca53121d164e5298aae88f70ed41d982ad025604a44dd81dd13ae16f432a8477138211ec2c9474f94de2b1a0c0c1810cf505de3a78ab682bf057c0bb4a378de22922398c12b0e61173e2e788d1146e07c2541c3b7086d2a064ad8802940700ec35049318c620d9c2088408910b01b450145d994fa176224dc91f09161bbc315849b153e22143ab893094ff054c20e8a5c844f05ac0b48226927f24fc1e44a139a76229467885150c1a12aa489c119122514564998514917f3174452485d836a284a346c66710b912ae69d84aa8d131a3434388be8d0b1a2434288be8c7f247c45142cf823218fc1674325839a0c9253dc12b0252152a062c03b007e0312489c129059d1cc6094842e8d33271443886988d0305ac357467d8cfa1a02167c385059d1a06340872d0e6222fa43ac875122529c643788a9023623fc44a883694df05544904a0f87a60f6452e4a0b81fa2a724bece1100da383a4b6c2b1123e23d249cc11b0d7e24e24a5ca7f1389041e4dd80870212041a3ddc84f0f750fc644489ff07e223d22c3c0e101c6161a421c871108524861d48a0b13850a16187836d05091c7e276871e84e309c44e8485d90ba1752487cc3b114b13b44d942db9ab6192c6b7827312320b6a445cc1f141d1fa603e87e88eab247c452459f99e2243a2a5c6e70b3d0ebe4e28a59075d14ae121811b12d9002648e897d001108c62358230884f109c4e14457801e1ad40994427884e26ec22b89d6884f27043ab842686df0de41b6852a82e333a46198bd10ee208bc0b8836f092733cc26044578926073c427894b0b3a270418787370eaa222c48f89eb0de20e6c5248456892703b4071859d138203a4490888b132e124c44c854b123e0e6a536c2ad06ea29b2213c7a7084d29b6245880083d711b40f54a69855a191246bc16907fe1ba23ebc3ff11ad1ef64e287bd0fad25261f48a690a81133611084cc843f087c4a4451583e61454534ca0d1a09011e4dd838d008d1bae28a86ea8a5f270405c852e8b3314dc49844eb8b3213ac5f2839e83eb216c2cb8a3506bd03560f681f501a9297652e89be94cf22540ba4a558fb20abc2368217137505de4c28a4902ee1fea0afc15f1491293631583de9493261423988c694571bbc24584ae944311ac23887cc941f2abc27689b2924712a449149e794ee1dc2421c9590f4e210a0e0ccfd038226c411787b093cb27044b485e893931ad43af481b9a8624aa29ec1d50a79161e3f086ed0b0d205e45687b284e309c440d881704a5268e23981cd08ad25c61cf84cc925736dc3098d71125625c2323c6470e59) (ReplayFast.packedGroup 6 0x151a082c4c504da257c52c8104831f092448f8983109e0d641a8887f0d061ed45058498828b247c0aa81530bf1045615087d081ff1bbc53a8757153d03f654f887d0649020e4e18be500162d743048bed13ce24043178ce9102e162c619808d0dde026c6f28d4f04ca1b9c029886f0a120d3c5e887710442294c61d89670d4607ac45f8e1119e224cc4a4826b17ca002c5ae860917da279c480862f19d2205c2c5809b011a1bbc4e1886f069e1dc45e8822114a6259c3518c331876247c45f8cf11266252437381eb1c2228d439d85091bca353c132805306da020c6bb80fd0a5215dc4b4823f0c92063c36281230c6205ac08d84110b6e095c44089bb1226022c0ee8db704e605144dd836d00a61de415189f9071a0e0c22980ff14e604520a2ccfd1a0a08e450787f10a7a27243ec86c681fb026c04686ef1386247c1b680831aee2f940058b5d0c122fb44f389010c5e33a440b858b10de0d3c3b88bd10442294c4b386a3186630ec45f8cf11266252437381eb1c2228d439d85091bca353c13280531a7614546ad86511b6e09cc181816b0b6e03f467e8d0500ca350c4198d57127624646e4885909ca0cf40dc81448607014c37382650136023437789c3123e28d46db8be516ba21bc1a78bd1044230cc3048bed13ce1dc45298c3b117e33a4678881712ce34ec28a836d010635dc00589010c5e162c3518933129207ac70885091bca1b4c53a896d0ac226ec3b387790a6e344c67e8261133a34140aa82bb14d6350c49d8dc9141e0df41e386c684d7270469c85770f92063c28a86491aee05ac6ad8d6f137624641ed8db710b219d42ea8ddd1b9e37240a987f109bd08e66e486670baa37746e78859123235bc6ad852114d61f6c0c0c6050301063e11f89690a521bbc48f886f0dce29d454f87750c02107c0e682131422022c436414588ea0e4a032ca6b1a22344c3ed89b5061623445248461039a01ec03240fd82d6142453f818f1b921a32041c08d01361bbc4e1891f146a21bc1a7873b04ca1b9c02985670eb2213c1ab835906a2018c05086810c7e0e0c38c89070b6e1ed4489828f01fa1c943fc8683047225bc38b84ff14fa0b742178145010507ae377895b110a208409186310951063e2db8a7f10de358c6b283430f120cfc35588d1123e1fd40d8408d811a09ac4e08367138603ec29489bb0e02063c04d82650dce014c12484d103ba08fc48f853702361f841218a75023213a44c681eb0e0a11b412d82a914b20e9452e83cd07ae09fa12dc64504b50bb626e825a831b241c39d891f130621bc4db8a3f0a9a225c26288930afe212c0c6426b831e02344dd817d13861a1c4378a5f024e09aa046cd4f05da27042bb8be500162d743048bed13ce24043178ce9102e162c0468c5d150e1a8c69c84cf0c92270c4b489991c221b245318c33031e35dc04d8de504ca014c437877106062f441108a531876229467885151ab635bc48c83db06de1eac18d8319033616dc1f5815314fe297467e809d1a0a09ec6db83b710b21f6c3c8833c87d727042bb8d6f12321b821b7cd4f05da27042bb8be500162d743048bed13ce24043178ce9102e162c0468c5d150e1a8c69c84cf0c92099404d89c314c61b243b8830317a208846198a531876229467885151ab635bc0c78d7712320f6c4cc805306de054c2398a5d078e09fa1b7c9c10aee35bc48c89991c2237943704303923e21bc4b485290dce242430383df083e07343ba8213011621b41ce832510c90bb60c7830f17ca002c5ae860917da279c480862f19d2205c2c5808d18ba2a1c35189991c22298c6198d771386026c6f28d4f04ca014c48f8771060615dc17683df056205f44dd42ed97a208845298c3b114a33c449989490c9236dc13989bb02fa0b0c05d8d5b1ade246417686e086072f945ae860917da279c04d89c3031e023400589010c5e33a440b858b18ba2a1c351899914c630cc69d84cf066634ec3b885091c2235dc6f28ce91a9e2d745f2860917da279c6e48303123e0f7c158817d13750c0e5e8822114a630ec4528cf10a2a356c3288db7095609cc37089191ade358c6b28343103e26c45358d0519fa0a8c0be89ba85db054c1d28a5c858733a43b88bd1044218245f689e714a630ec4528cf102fa0f141588d11141a04441c182c31a0a148430685f5168a0c7c52a408d93860bb44e0823f12d214a469c82650136063c6bb8ce900a621bc48f84d1069e0c0c0a98a5d06de1b14091808c86df2d743048be517da279c40b8771069e2f441108a5312ce014c1328a7f19fa274c6a7857700162404317858b0d46133c3248c33187638446f28a750ece344c0f98d5b1ade24641ed8db710b20cf41c98d6b1aae350c5358d05117e33c2181cd4f05da27042bb8d3917ca002c5ae860917da279c480862f19d2205c2c5809b13861dc4437834f17a2088452989670d46133c3248c3318761344708818f1aee379445f8cf10a2a356c6b7891907b61b82046c63102361044392809d1376022c13d81dd0ebe27241b780bb011a28c2176cbe500162d743048bed13ce24043178ce9102e162c132809b13861dc42378bd10442294c4b386a3186630ec0c7805310de142448f873b07ee048c318816b117e2a042db8cf112662524181891f061e0db413280530ef20a8c3f1828d07060b94176838b05ba))))) (q (q (q (ReplayFast.packedGroup 6 0x444535400981061b9c00489c50cca266436e8123045900e60e786da801330cc0038d7719d2372404186e700a6353c004848b0962379462e86db024618ac318811b0cca13dc5f2833517a22aa429b8e110ee205ac14188ad0f662a1c351803901e626ec5ae825d044216dc5298789187622fc6788933129219244e18509047e34ec1c08d5b1ade24641ed86670baa37746e78db710b100e63738083096218ac377833519d231745e88283155222b43d98a870d4605ac48f838309161b6c3328e110002121c2418a451a9e001c02989c31b6e08fc69d84cf137634ec6f2873b061e0db46bb8ce904ba07742db803903ba09741b682a313ee29cc046824f0162099c51b8054807333f44e9803911a213ec3ed864903e609cc0424039949223140aa84250362015413c83390cb10026003800913ae26ea004c0410cc214dc3328e11007233f439d891f1866001c6bb8ce91b9237944e18db70a1221bc52b890917a21dc41418c5d001203cc07a84e9131e27ac4dd858d17ca2aa45ae89cb10b6088445687b30d9e08fc1148a53029e190c69d8b451876133c2fa8a12801326ec48f80410cc214dc4e1886f18ba295c6db8de50cca38440e7803919fa1cec187800702fa097415480d1000e05f4154825d123e010433089c310de19940e7873b061e014c1c4839102de247c39d85370072216c3c5825d10de295c483836d000e020c37380530de2099c2918009132a142c0be840700a600fc21782ce8013234448f886f14ae241c20386e70daa00240b5850b0b6e280c2c282d304f2016a0b7ca49118a11440aa895f084a066c0d840d1865608a42de80d1029a24240038d770dce1bc446888cf04ce148c27d86a917a20a0c27588ad02ca20943b885091a9e33a46e4805317ca217452e81b1073e1f6c3558a53051609e469d80b30f96244c2ca40d18b82231a042cd5b05d500fe1c8838905520974187807314aa09440cd814d007e06c202dc9a1049d010604186e70db500fe4af81bb08d6114201cc007054605f44dd4007800e159c0418a9c800f010410181c3138a159c04180d102461b9c029803913861b6c33189cb091621bc50289070b3a1cdc3ac899f0e32121c241835706da05ac48f83830ace1eec42787b5001229c44188717118e20d416e8a7d05aa25bc01f89d1000e016c17387cd09f2116447d405b8e860c141848a3d08b201742f685dd0f4100e62b380830dce00e433186da80831f244e040398f92080c091808301a2090c39b800109ee0db45f2800b0c562f441418aa9115a18bc67487b30b1605ac3b88759123e0e0c0e189c5133e159c3dd8c331c22014c69d8041055a0a8c1578de5140a33f46a7884f0f6a05d43a189eb106209ec0e3820b107a083c35482e1187629c427a8a490d46133c62e89b319e20e046828d5b0ca200e41858301060a0c2402d40399b6e34441698a6b0072350c0b7404186da1d6448f838300a6270c042891f0eb20e0c27b836d138a010413d817480830b7416a82e705ca0bd417b84f9036a06dc0c3804104ea11644af8a2104b505be4b08833077502161218737000213dc3ac891f109e1ed43a189eb0e2e156416e82d506020c14184803300b626140b7405b938a1ad4228845908ba097c2db8055049e021402d821284b7097c194420f873e294a101c99f0106159c36a41c38106199437384c88333012c53241778cca266c46a416f8f6a1be40bb414f94a6259a068c6610c620662041c05304ca020c0e7866504da03440a7849d02e627141d4848b018d0346068826d010619944e286c10d86198c330848b055a070c10189cb03d6095418c846d0caa05ba101c23f138507ae29486e71396046412d89ba8387213c4f988a08357344c4da87db0ede2b1c468886881a3270413680830cca1b0c0e78b5d04ca014c0f581690b6e083c12a89bb138a122c02981c302d22714187848b04ca014c4c284cb01a20ecc1da853107ca116422e82030355070e0e18720841f19944e2848b07fe0ab448f89c310de1dc44e0836d061e24d432d8d4f1c22198c33081cf17ca18245f689e713960a846bb8537041d0a8639d89f30f6a27ac3c5871702ee0b744c284cb0aba099c3a7420f9b6e142467e873b0c1231743678817150e33a43518d3b099e27046198be5123e2394437874317a21564110827d14a6192461d8273117e33c428a8d051ab601946b7820e83d7270413680830cca2714132805308320a942dc848b061e0db41ff81eb076615544dd428198762292136c0830cc61b0c35f86610a6e247c53a89c284d726ec053810680ab08f40cd814d00aa06c211cc5650ac21542116c6310cb9080e02987c30b7a08b20f5c2b70501070e44483e505760ad20dcc017002a1f640a8418f8afe094a0c6ca6b0a41056638e8158820b02bc3694083810627144cc874d1385026e156896c811b0e340e140838106023404d891f1386092407f812312622704029809b011a020c4e1891f049203fc0b589bb03ba1cec51a8265020a095c3448a0f0fe20514382823c828b0aa436341059386026c046891f0106092407f8123090e126c132805302d626ec37381eb028a06c4362818f14ba21bc0ee891313061c0437d85370486295c0008907031a1fc41e881050d0e1e120c6c90710de1cec48f8983031a28fc34283cb0efa27e428587fb0406) (q (ReplayFast.packedGroup 6 0x344c4d8876b0a66203424a403f8a3e198c01d84d10e76247c43780a712d233a46f2803f0dca181c526867b083e0ac43ba822b02be031c389403f937226ec2bb8d4f13f233f462e8b470c3a0cbc5ae89e7102e2a1c4e984390d460fa4324877117a219dc0328cf1007d00f65f2803d0f36019467889490c9214dc2db81b1070626d40de85b1030e0ab46f2803e82070dd452a810c818f03941af403f937227e467e8d05186631743b885771a9e1e5c6bb83c514d6356c6b7891907b62f945e88b47045e0462002c055137226ec39d891f10de07ac11f82491306040c002812b025a13a40c78411048614fc4c8863910961dd442b880b024100164dc81eb00aa26ec4fc891f0206379412484d11c2221bc62e81dd0ee215dc5a3861d065e2d744f388ad1a9e33f43cb8d77087233a40028643018e196c39d81a10f5214fc4c8803f0eea1b143648a74818f14dc5f28a4d0f362f4452984e708f233c4543893312920f143248d5b1ade24641ed86e104ba014c0a98a5d078e1c1406341218d5a295a002c9830e763444689876b12a20014378860f0f09046670887b11a8a355c6b5839307560cf2081c1dd014e29a425681690caa04e42eb40d58d6603544a540559372015409089bb04ba04bc0298759156a029c0f383fb0bc2040c1a28118824326e402a81eb137609744cf812f09d21d642ce863f04860a4455a808b0e0501560f589b900aa080c0f5405593760974437899f00a61d6448f859d07061e8c39d884f014e041c02a825d0cc60a442b9851301161bc40ca405583e21a0c0b485b70412048420789cb09c601544ce4209909e1e8c3ac803b06ea20c4156852d0742157455a4055886e01520cac75f0329080e437891f0b3a1e8c18a89830e76213c3418805038e28220f8c8a9145d07be13b897e830f24240c341eb9382166c4dd41e78096285a08cc16907de0f9430a8352807b04641c2803c838f104c1d48184838702a461d41b7923e28fa0d5c65b13320924540418f8dbe1bec34a85f0830f1b943158946830b05a43eb416f94aa20020a7c1dd08d904ce0e6814f000e26ec12e84730266270c508823f0fc1053e003814f0cb6054c23981cf026613444e1823f139609544dd84250d62137a0a7c0830dce1b6a099c9c10266001c239866513820c3c25e41338266001c187806d137609742b380af02a6014c14b80bb074a2972099c0830dce1b6a091c9c512ee1d1a07ac5fd1a85036e5f689e681a326643a6400983ba14c2003c0091382001c26889c4800f1b9c00386630106158436d40078dce020c00380410012270406887e1047e270a068c4b1023608fc4e140659866243a003c007001227044e18249010608fc31d403f93061ff434b84370c1e1a4a003c009138214a400386e7007e02bc2b289bb09ee09744e18969047e1f8408d89cb04c2180443a841f02aa07341098211011621b442d85ee80ab12542a4856e807f26ec37380830db6198462e806519fa00244e084d11c2215dc69c80071aee33a46e4805304ba270c6db8509047e077408d82430daa2f945ae8119132a26343048bed13ce01541358d4f01a20c6c18c846d0336053442e81b1136a1aac01f8a3b1bc9034612e8d771b9219145348a551bca059401f885d1369015600489c116ba2f943048bed13ce0774437850904ba1cec48f84d11c2215dc3738083007214a469c80071aee33a46e48053085e142c4618a4902aa10941088a5d1a9e034418c846d00aa00840d5803f1bca0f9404240d183ce1142059c73b123e231c0c282b481531dc45294085827204ca032c73b123e1b9c041803900122704294800700a61de43be82a3138621bc4b480a9023626ec4fc825d0e621b6c36a89cb03d626544c6825502320c6c18c831d08da10bc0cd814d0ffe142c0d383df032a02cc24a827b150500fe40b86cf150e2622004c6e70012198c2b080830db50026004865b010a002432d800701061b9c01f86ef09161d041b980410246046c05789bb09ee023448f853700ca295a042c9c5133203442b2808481a327144cc865b01061b9c36e8123045902164e2888301a61972032c91f0e6e1a441048a5f0c1e270c06d8907112e224c02d812b025a27ac42588570d3617c4262405b8e5a063a01fc30f00120db4003803f015e159414b872b065613dc158885b0e76260c3a18a5f01a6247c348812f044a183c0f782df03e2094c27984110a720e643fd881f10261e7c15f8658807f00240418a9c8013020c004856500b600244dd856509ee001c04186e713ae00fc3778041046214dc4dd8007015e023467e8ce9007e31745e88b5d0dde275c5f282210ee230cc0758a53187622946788d05066a182445687b3150e1a8c4e9894904ba014c48f88f502d616dc373808300823794187897d06da35dc6e4873b138636dc284868f00ca34ec375405b938a2664332822d12b9010633086310e8100fe4dd8007015e247c4eb89a5007e1b2c36688f4807f001c4dd89d7015e023448f89a518ba0db4187835d01761b9c036873b0656216c4f589c3149a14246db8a57080e33f412e8b5d12fa014c01f85290d1e25a43008a1102be19ea01fc609104a2f4407588ad0c5e33a43d9858b150e1a8c69d84cf13a61dc405d89d71bca30cc6bb8dc917ca00fc11082c3168a294c2558c3b114a284c67885f51a0a) (ReplayFast.packedGroup 6 0x6c4432828b0116083421d8624807f0214068862114c6247c01d838307be26ec08181650d4d001600280a71375001601f89c1010a0344183800480931824115403f807e000c02480a71375000e042803b123e00ac373886f01a21d542b387590142000c13683830c7e1ed41ab86d70dee1c5c4e54049810a21bc01f834f17a20a0c06889c100920ac43ab802b0eba272c55488ad17ca31744d28db71aee10e4674891f19fa34ec28487711bca26ec5ae81dd0442353c5298479150e1a8c267804d0e76247c12481ab0c761a240ee825a809b01946788d05009a18c40f28d3b02422704708825b1b9224ec50a81ea809b0dc407f858104c207544bf4049810a247c01f8a7502d60e0c01d873b01a227041878371005626ec0478483090e0974024808501a221bc01f834f123e29d40b5838300761a9c52a40498b2e0d8c04a82d70f0216941c4805509ca001a01fc9c1007e029c4dd403f81a218841878371105a023c4dd402b810a00fc024802b009a00ec1ba8969056203444dd80a704ba27e448f87030f4620a441787610ec6022c4e5839d03e221ac05b879300f20204528404d809218844cf89e31375011e0268a76805700ac04280d113820c3c1b88049007e0ac443789bb014e097402882110ad2011c48f882f0ec21d8c51589cb00760acc06c8057080e23740c3405790de23f40b585b6805703444e0830f0c42012401f83710562267c1c3838b051a00ac08680d1061e1884024803f06e220b4055899f05620e1c39f82e505de0b7413b819b09f1012602480a713750126042809109a238442bb8969168e18744378057069e2f4427588ad007e0ac40688375050a00ec21c87570eba272c3ac8d7719d21cec67e8c5d0a121dc46f289bb16ba19dc3cb825d03ba294c6a78479150e1a8c4e98db70a1e34e4267864904e60354203897f012a09ec1db8107048606c4208851f186601942f4871119e207ac4068d5b1a0a3724530847302a629ac5f280491a86070449540d59b6e353c30e886f069e2f4427588ad0cee294c23c8a871c22247c2848de510d6264403281eb01aa3722083cdb710de142430085d30492125c03288bb041d024628789c080af00fc1ba80d10c4215b43ac89a5138226ec08182610362053402b843b0b4500fe01f80a7137500fe042886f020e267c50f809106ea00ec151891f070629d40b58307007d041e068809113f226ea048c22909760214068891f0e76041c3aa884f0d06000c148835101160242083c08510de247c52b890900760dd41c1873b01a209ac2468a7502d626ec22780a704ba06d4083803b063e2952083c28505ae16c42d2810684d70214437891f14ae242401d83830e760344001878110b626ec053831f0bdd08ae53b8be517d9043608689c0845327044dd859a800b26ec108899f04ba029c028838d051e0dc401d82a305660014211816b13c1084618782a30fd907963328a8083630ac439d83750a6e0a144c8419990de240c48b8a56811f1cec48f80d10006023c3c041338cb609aa06bc02914aa0b5a02bc1cd01ae0794108404980921c6c02b4119899e192a086c05512be0432047c85b109e08a2042c08509160342042c9bb01a206c438786d112d2029c2058375055a00ec1ff822b02660b5c08c873b033221bc48f82850f060f743c0879d010a023c1db87a3105217aa042c0850eb2040a142c84f03e906c64e081b102320afc05382850eaa275a15fc9c502521f040bb8a688457071c06841b181a2270418789a28267013c1fd83b505f1000e09980028353054c1b241098362247c4944079807603441bf8005021201e445b810501b9001601d837f056621bc002805104ba1aac0d481d50f26247c47e41d580e620420ccc04b033208ac042c1d501090aee377848b0d310a861518aa2851715841ce428186da23da018cb730a8a142c0184275858e0bc20c7c05b0282063a135c6e70a520d9c11f811b0da61b642fd87e084b7271409384611295094631488608233001c08c423180161aea115c07306fe0aac38a823c815318745f68753077e02a41404225938625a448586f10a01088e088822e841f37240f5420b96e6179c5b8420982ca2172101c86f069d07ae31e8121099e0b6a0f3c689153904d61d8813483af27b45ad84cc837b19843188a2c837306e41d7403f807e113a0d0c8350a0506566798d050c2d061e05b83f882e331241118c46825f008400f89b481e703bc0798a608257006400d89b48253271443881d6824333a41c04119800603464e2866501a1043619c85a8818f27040e883e31355000e0e6800280ab27040dd895f0d5601e41a08330807f0254355403d9332293a015c40504a100160b3802a800726e402a8d7703d610e46748b470c3a014c4dd8b5d065e1e5c4fc89e719fa353c2bb877118ba134470880051866205c12e8a8704d61a8c4e9810304c205940a68db7007a03cc001812d0252263c274818707d22f942db81a708222f443248171049e02741178273122a28ec13c87b11ab6379469c881a807b26e402a8375137627e40028103029a05941308ce919fa31745a3861d065e2d744f38817150e274c21c86a300a6097413581eb09a2247c01d87710aee353c01e89bb00aa07744dc80a704ae00fc2568531010900fe0f589b900aa0dd44dd8053000a0974135803f0f52))) (q (ReplayFast.packedGroup 6 0xd9219fc577067d0bfe3a58919050905164fa81c10289088e5a2819504462862148c9b91072158c17f848085170dcc07b8290832b33f40ca4145828a0d6414543739a7227043f283a3052333f41484285938636dc284828486df274c3b9818d03620dbc1398d3b0cce15dc1b9436f94320d2417a836e860f33a418341ed87b607b2108c18d14320d2417a8210871335dc5608a9286a734ec50c42fd8a220bf44fd41c3808e070a1a8c3511bb60d4c1a543639bb60d8a1a4cd4f06910e1e4cf857a86df09cc1b742858cce0a121b7c66706dd07b633c81ec86f718f41c088410e960846139891904210da63a5836884d726fc5f2837a84a32a4c33c810d0696041c128826a870b1d2c086836992320da41a5437b8ee210aa108c9f5038204241ac821086e71d2c1b7c10d123206fc1b4c9f506cb0d6408342298c3a08a44df40db937e182406d426b9bbe09aa1b1cddf0b1d04266ee810886b3377413543559b7a186a1a9cde5098d04366f2810c828b37940a243519bca118a0d8c3e903610d262a081b0868b133c0d843438a8219221a0c3e90c950cfe2a0864a805700ac23c43078bfa1482176c2ed13710bc617889c082df0dd40b742f7867e0c1a172c2f71389039e45c80e684570b944e240d5845626fa007c00f01a9024620d8090867f011c4a9433d874e07aa19cca87093e07aa161c38d0fc5082622184330cda0ca4161897a830706a417b4081891618ac2468993069e21ec54f87e10cc6272c36a85370106020207ec759137e213c0d481dd0d621e540a9825d039e198c4e5855100021cd42528a5706fa03f402984070fbe08240c185b085b718cc49842a18806273a11cc2db04720d3a03fc6330c6226e42b3807f0aa2090c0ba800104f60a8203fc2570a7e1ee4335823d00fe25ea197c7a313b105ee4e0896902f5083e6ee820e865b27044dc88390f46159c05f87ac85bf1d8c4e08839124a147429742bf857e2702144c38d05460b7c5188275883a01441bd828904e9086614f829b0d62078e239853b0112078c10c43298f4e21e44ac899910910c96403884b107e0d52116c99504590c7e20887e115350c5e0e381dd029e124454242f180ea072c178415182a2049c3ec4047808e26fa18ac8d7049d08b642b822c851f0a3c4e2430d8c1e260c185c8d1123e21bc3c24305937e2f9418243099332256c1708802860f222c3b843058ee225c210ec14704390c0e4e2897710e225643d382b8846f04bc11b430181161d7a17cc2490fc10bde35889de832f184c0cb42f5957e06e210ec13b04390bc60fd83310e920cb2177c0b10b1101362ff804c829f1c140a740b7933e02da175c85b071a056a11bc12b046e23b2026c62700990b9633987bf0b890b864cc86710c621b4a16fc2a303ba214206cc63301b107fe4da88ed046607fa16dc6ed0c5622c2167c1cf039a154a150c3170479092e1c682a08417082c1df41878526061a0c9c24b0dda064a161c53f00fd0afe2d7825284c7022c1094171950e04840b889b2832b06546a14005938a00140be420f84c6083a0eacdbf03a90ace28481c0852f0ab414b42918fca0da41a18a4b0c150a3e4cc8552851b27143db899711061bca145c13306950a164fa81ed9bca07b2136c88701a509ae6f28570840b1d64102420f8b1e083a131c6a512c217da128cdb70ed9083e084820e8007000c4e1422d8e020d22115c41d0fcd08a63b88a288423041c1a5420f820e06fa106cd5701e62862023c771008d07b60868ddd037e15c408341bd9b7a06f20f5cce90d4507961d5867483ab0eac6e841c190b219d20dec8591ba106e66ae8d708363356c32741af9ab635c20d5c8250c69061e412862e8017002c317416d8c5a18ba0a2ce0f0d3904ce7078618821b384434e41099c22135a083ce110c3101fe03f838e820721ec1e540ff8aae256448240fd835e0422075c9dd0485039e27b852a81b3298c11640d5801a2a8205bc5670f75017e49189c480b3239c02c805e8123121c131408f8fd22702042ca7f137d02062b2825080f30c340a240578b0e26e202ac1d102d901360738636807f1d742da402b89d61f3a002c2af0371000e042886f0056001401f899f000606f44dd838d00a2097437a808b052207c4492891f11e900fe068803f13f226ea01fc43919d2021462e8d77000a13447088577005621bc3b88de519fa08fc01f8133069e2f445ae828301d622b43d98d4f150e1a8c4e9804d0eba272c5f2822100ca33c468289490c92015431888dd02361f842898057010a247c1ba80d10056001401f89bb014e013415882850e761b9c11f875d1396015431887e10db609b43c1811b0516022c289841111ba09740ee813310de089409f879d026e0b742a5827703aa1f5435a814d0a4d015e69c81211ab635bc48c83db1b6e089442c80f30f221e6202ac005047e01343ae89cb06ea0344015803f1376029c15882850266097437386d30fc20984300899d02060554373852912d203f420f8a1d03d90136042891f01a200ac002803f137609740ee80a7026608fc39d83750a5225a4373863f14ea1f84319811b13960a2c36d808b04da1e0414282a91392022c39d891f10de12e201fc03f014e26ea01fc03f11b2188453189bb010a03441ba856d0632001411f875d139600ac43781dd04ba040c35a8261029a) (q (ReplayFast.packedGroup 6 0x2a462e8d7713721b9c284886f0332295c6748909120e2f443b884eb102e2a1c19e89d3010226644bb806d05c2211425486b88103060c3c0885b10ae2d7402182e51b6e37240188d4f054e01941b7812b01e625841a18273050a24643a5830717ca04fa024c6650611010602089c28087004c05885ee808326e402089bb137e02044e080430aca1b9c31988b1131a0384071863b137203ec38082650c66196c07080e3153e14a448f873b007e012433e868b036e1a1428585c2810301044df89b90086159437386331162263407080e30c76020c38086fb13820d9c48f873b0eba00fc4ed87810c8e212c4e18983137203ec4b48199098a09c2021c0410086270a024c1dd00a2107452e814d08da0a22021c9b913820d9c1248537070901064dd8089137e01444dc86e7008218cc2b2804309620994377861d015231744e08ce9096e13442bb8d391aee270c6db85090ee22f9404282291b92205c54386a30092317430e8229102e2a1c4dc838100ca0e7c0408bd0809304641398667021a0d2c083835913ea24646a7874a80872d7404489bb071a27040208ce91372159412a82a309a214a462e8d770dce270c4b489bf04ba01443b880430f5629e419782ed1462273405884d509b20de413d872300922f442dd8113013a270c43789b90a5203dc134819f0449027604e8dc904ea1ac43bd409d968a187405484b7102e2a1c3518b5d138213442bb8d39137216341538065070206aa021c9bb011226fc028825d008226e44e189c112d221bc1c6856504aa0a8c05f8377096a28c4058831908da066c0a68043007e26e2021c043076e180c13d809d034d010e0a689b91382270c4b480430a5210dc12989e504ce09ec16e82f30d560b9c0d941ab9a9e04da05fc9c1138625a44dc85290dce16ec05f843f0596044c1288269033f0f8420382d8815330cc27681aa808327042688577137214a469c8c5d1aee1b9c5a2861d138636dc284886f12d233a40cf86ef0386138c3308601008226fc5f281cd082a107c1328b5d0452353c2c6873d102e1b3c6e48a8701520dea0e1c19f0dde02244dd8d771372070c4e1823f1381070e3f08243138633a462e861d17ca08a43678817150e1a8c4df89c10a1236dc26885771a7203a43998bd10f2a1dc41cf8dc900ca0e0408c82730cce04341a5810706b227d448c8d4f0e95067e4dc89c319d227044b4886f137630cc26885770a5234e462e8d770dce2d1430e89bf04ba070c27186610c022f9427681cd082a107c1148d4f0b1a1cf440b86cf1b922a1c3518137070226cc5ae819e838726e40e189c3047e27020e1c7e10486270c6748c5d0c3a2f9411486cf102e2a1c35189c1137626fc12e808909a215dc69c8d7701d2198c5ae87710f2a37246a7813707022d14114886f13720734032820b06a1067e1df81c2827f30cc5e88771045d02a661980a8826f36dc08c82b28113247c04486330eba04dc3778a75138504de0448b5d138233a43ae863304aa2f94118861d0452205c62e8a87067a26fc4dd891f19fa30cc26885771a7235dc4e18db707be1dc45e8839f00ca04843b98119044609cc2f28919050a37240a981a90d62137a044c9c3026e02bc4e0813f082209843d484f70f4a046c4e58a790f5626ec4df825d0e76247c4dc85290dce25a4300841f039a284410989851492022c04489370fb2216c19584b50dde157c44a88fc826f26fc4dd89c1027e1eac4dc87a90f4a046c14e86e704ba14a448f873b026e270c3d487a5023626e437389cb0da626344ca86db09ee104439d891f0a5225a4300838f083e19ec0e6884b0fe61cf40cf89f0827f04fc3778be504621874114881718ba2a1c19e89bb137e247c67e8c33138213442bb8d391aee270c6db850910de28ac6748bd10ee20e7c5ae806507021dcc08c822304e6179448c81c1021a0d2c0838359037a1f946a78d5685831b343658661064104de3988136827f2f941188b450c3a08a440b8c5d150e0cf44dd89bf04ba33f461989c109a215dc4dc85291a7235dc37389c31b6e25a411f804319d2272c4e9813f0fc22d746a784e30c0221042c681cd083e09cc1df873d0e22372417f413f9382270c11f89cb10de26ec4df825d13721b9c36d8083027e0b046db8d7717ca08c430e8229102e3174543833d138215dc69c8d4f108209cc18c8cfd1372270c67489d3047e272c4df89bb09a203cc0f981dd0e9611b435a891904c20a1418f83011b910b060ee8319138208fc4e5846d0d6a09841a8413f938208fc4e5886f0e76247c4dc85290dce04dc09f82a90176123c1a8885b04c20b0209fc9c1047e272c4b4886f137228c41bc81cd0f5a138c1a84137817e0ddc51882b10f0e04dc09f8452871f13dc39d891f13721b9c11f824313961b6c0e6826502bd0e1612484bb0485057e4dc85290dce25a43008a1102be19ea0c1c183000d0d464e089690a521b9c208831f0486010c045851304a62b4c1094251938226e44e1838f12d2171a0f5c3db04a100ae67e8b450c3a13ac45681eb0c862a1c088802a868733f41a18ce90ee50c1e67e8a43060d0ace13982fe828b09cc48c814483ab07544e18db70a120acc1a843558166056a0d8c18d036208441398d3b0cce15dc1c2435186b20d541a840f5892603d21c7c9c310de08921c5c10d06e71f941a58365837a) (ReplayFast.packedGroup 6 0x1d743ab853710d612cc130840d080e128c40e823d021e224c4bd82770aea156c054805d03b61aac0a583bd07861b1a054c51102a6087c12782150782087202fc9c5133221bc4bb822b123e18fc52b88450f5e12a402f889b106d01164df89bb03ba012401584ed0c3a307c149840118662f44275872909ea061c1d38ce90d4635dc4e18509039a118418780a5043e31744d9804513321bbc19982c3097a05446e48d4f19fa11ac2388db7027207fc1b74045805626fc02489bb008a353c09381dd08c2252c6e48ce909da187460f8293080230cc5e884eb0e5213d462e89b30b3e073410f825d030e0e9c3518d77138621bc284891f0e7602744da8db70362124c18289ec808b26fc01584ed183e30cc5e884eb0e5226ec62e89b3009211840e6821f04ba1874149840109ea061c1d38ce90d4635dc4e1886f123e01144e187a70105011669d83811a9e25dc39d8345013a26d4022802b183e0c12022c9ed01ea0bd46ab89190152270c43789bf04ba247c39d809d03ba0124093827d0f12011418580b302aa1c143588a0f00f20df2054c7e501520f6c0ea8cfd127d02a6187836d04960a8c16183e108820b742d1898a813b073405840499382021c0244089923207aa043c7c9137101264e189c100920c0a02dcd39051501266748089009234e44e0857718ba1bbc30e802b183e0a4c20081870b1630cc276809d0d4635dc4e1886f0a120d3c5e884eb0e5226cc1c081191a9e1d2c48c83db00b61f946ab80a901e90126024802b09da30cc60f8c5d13661ca45f28228809300ac04489bb19d201246a7838d0c3a307c1498401030e162c04e86a3138215dc69c8381010d02ee5f28228815331742768c33183e02a2058c50d043a234c52440a9860a27b2043c1cd1aee26fc0ee8043026e372438289a6809318740158c1f052610040c3858b137e0274351825d138215dc0e68d39138621bc67e891f0e76274c02480a903e604bc09585110426021c4da850d1492234c10e40498c3a00ac60f82930802061c2c589bf013a1a8c12e81cd1aee34e43b9838100922864097812b0a22353c39e8dc9026d012669c802b0c3a307c1498401013a0e040c3858b0d46274c4e08773067e35dc4e185090bca353c48c8048815327046a7802b0aee34e42768c33183e02a46bb89bf138613ac0588bd1035211cc18b40b19b9204da054c72918ba26ca020cd7712320f6c020409d98ba2a1a024cd5707b60122044c9c113861e9c041cabb0ce619c44cc840911e102066bb89d303e61d2c48c83db1466016e0f2810d069636dc1b240498fca01060f2810d037e041c1ac8db7037900e630583c903a900ae4e18039137e0104437802b133e26e42b386e7123e1d64427873b140a0814050863f06da101c4ff82a313ee29cc4dd879500a20e3412e80070b6e1e3412782fb05ba0b5c13d80eb0a36044c3504039937e21bc015899f13721b9c3aa891f0eb2213c39d8a050142020c31f89eb0f6a00e432d87dd061a1464384889b113e016a01cc02b051a26e443780a1133e26fc3aa80071376077410289ff0082159c1b68083123e1b9c0bb81a904ba00e40a9847305ca1b6c563835701f9010601589b90f922702015c02b01a2270a015c9b9005626ec0208049015e02344df81dd123e15942b084f700da270c12482f90a6e295c040825b000d0206124853703ba1cec48f89db0f02212c12d8907061a08b448f865b13721b9c0db868b0206225c2858893031d01264dc802b153a01244cc86ef131a270c02089b9005626ec16189bf010605f4247884b0e021bec2628005036d012601589b9153a26e437389c3009200ac4df89bb03ba0104343886f04b6297a015c0810dde26fc30e80a9008231744dc86e7138636dc28480490162158405789bb16ba02341018ce917a212dc3b881dd09d600ac40b8a870112046c5f2823f073e34ec0328d4f0139022602080b1015e26e44dd808d19fa270c6748c5d0c3a0204377820317a213ac40b8a8713a602a425b8b5d005626fc0ee877110de158448f82c10e761b9c02485091b6e120c243830f06da35dc04d858111ea1d044a684070a6e020c6a7885b0f062f942ac839f00ca1dcc05d8b450dde080c5e884eb0ee22f941cf806509c633f4674861d102e2a1c4e980a9096e00ac39d891f04ba21bc2848c3301e6044427d813f0bea0d0c1838273011234ec0e6815e817706c412d8dc8816326e437380810dde270c02485091b6e26fc0208c5d0c3a1dc405d89bb04ba02c431589ff17ca1e545e88335155227846e4839f102e0194543863d16ba0e34028825d054616b46bb8b4519d2167c6a781b1092604fc3e985e307c20a02058c9b90dce020437789c310de247c05840bb9a9e26e437380810dde270c437891f016218cc67e8ce904062f442758c5d137e1dc402089bb17ca0e7c032877303ba187440b8a8713a602a419e873b009214246db8d77013a34ec2948969047e046c4e58513017637240d8818114c102ee0ee825a813b33f44e98121013902c63698aa511e902766bb8cfd0ee60d24139825b1b920844333812b01e604344b08368811322ac45780f310ce25844f6874b032a24646ab81c107150126332806d009218cc36940818082020416189ba810b0e0409b4081938601044dd817d01760abc158873b123e33f44df8b450c3a)))) (q (q (ReplayFast.packedGroup 6 0x6c01c808500a2014a03fc045138626e41b381f080a3270c43780451372159c4df8051003a00841c386ab0276267c230891f0eb2281405b80a1111e021c31f838313fe0db40ee819301aa01fc0db8143112a2064335817480a7267c4e1886f008a26e42b38387003a00844df86ab0276118448f8759140a02dc050888f010e228c1c189ff089e064c019875506da014c03f8143026a20640db866b14cd02464e1886f140a241c4cf8759123e228c38c80a11372159c022866d09420904026865f012225540d04091933e270c4dc85cb0985021600d80390042007413489c1137e021409d86ab010f270c43789b9123e1d642ce888f07061a0c4ff851d0326031422740859372159c4cf89c1107201144e1886f121218ac376829510aa12bc2d986570172249416f8761123a120428e82911182081c0f486fb129d006e00d8085137600e402289bf0152270c0db88d30439021602289c310de26e44e08367010a2424315829510c902164e080850dde0232042c9bf007231745e889bb1382270c022808700360e3469c8d77012201266e48d4f168a18740158c1f052613ac3b28a87093e26e402285771386021c4de8269123e1a2c5ae8be519d2163435184e70109006e6bb8039137a008400e80450056270c43785090c3a307c1498cfd137e247c67489bb009205f462e86ef090e120c51580bb17a21d945f286ab02762a1c19c839f13a602743b9801b011a34ec03a8dc90bf206dc0aa88d302c608cc11b8db7042101d64df81dd04b5006e4e18039008a26fc05989bb009205f4222806d008a25e401589bf03ba1bbc187836d08c200e43828075088201b437780390042007400d80451386000436383d3125e05ac04187bf041101d611e85bd04ae0bbc03a8ac5011601a442d892d023622ca059c1b711a60872024c9c3008a21bc4dc89c100922424315829506ce2192024c02b138601144e080871a7233a448f8cfd1aee00e41348509168a187460f829313722f442758c5d0eca2a1c19c89d31a9e02342bb8b5d0dde210402489bf0072270404686ef008a270c4dd81dd010e053c0488a01039a0862024cdc90d16163413584ef060e0122048c14f14620dac3828149012202940ee813b003a0084355835b008616f4358827f08d20f041e883d502c6177c11982cd058e09ba058c19b1119021e4cc8842807300e402289c3010e172203dc07b112225ec52c4087816602c44df80870056011452380391376270c43789b9123e1d6405b888f070607741b689f714e601fc12781d1112102ce01c899f011902c602289830072267c4e1886f123e1d64050863f109e0c3439d87b502b502762c988a4810f00e44dc87c9138100e64dd8045138626e401c89c5010e02740be86ef047102764e089c3010e2424022886f137218ac14a836710c9021e01589bb00722714043809d137e02a46e487710b5a2d1430e8c1f05262f44275876518ba2a1c24f817d0dde01146bb89c30a1226e4186808d09a62f946748d3b073e1a8c6db8593117e167c108849308562d72054c30f06da1c1408a409d8c3a00ac60f829317a213ac3b289bb007227140438c5d150e05f43778d77008a270c2848cfd137e0ce4186808d0ee21e243ed8be519d234ec1cf89d31b6e164c45f81f3068209cc3b98a1905ea24640e08d4f021a355c1b9408797a200e44e28d771376270469c8087137e3174054848d013a016a054c08d1381016e6e48b450c3a00ac60f829309d61d94543849f137201146a7857713860c342698b5d19d20a9c17b86a300b502760a78705051102364dc804506ce270c11f82db0105021e4e085771a722d1430e802b183e0a4c5e884eb0eca00e44e28d77137601144e18509137233f4186823f09a61f6c62e836705b62a1c19c8ce913a607cc1a08083091a353c3a58b5d123213bc1ed87731432355c3f281e5021a06fc08383591b6e06f2041c91f130621bc47e88f50eba14dc04380e6809b1bec37186da807301144e1886f137200e4026862b0dda266433686d30eb601b43de4039808a25e44e1886f133219b404e89bb010627041b689990056270c437804512f219b42d08a31137e291c0528487088a110401c808d046a0db416e82770b7a05343124039968a18740158c1f05262f44275876518ba2a1c67e8999138633a44e9886f008a25e44dd8083138219b42d08a4706da28c42228891136a0ce418687891a7626e44df877117ca0e7c2c98171068235dc6db827309a6353c3a58b5d12320bdc13580f50f62065c01c409d8cfe0364115866d133221bc01e88f1113a08ea043c6110339020e02289c30f4e256437f406393fe268202dc121026d012669c81951aae06e402d8919152607b2022c045133e00ac04189c5039a0124230821f137e26ec12e89c310de247c3ac884f040a018c39d830f010e028431f838313fe268404e87b506da093c0ee810f04b60a8c1ab85c106a9020e02289970f6e0b3c4bb89bf1376097402489c310de247c3ac884f00c6089c39d82e306da101c4d0808300be084c187875f0a220d54151810e80bb1d2c17a857706a5011602e89c513861244022405d93860114484804910de017424689bb02fa0ac448f8a5680bb01144e1886f069d01164df802b008a27144cc89bb03ba0124093825d06da270c437891f060625dc115805f0562) (q (ReplayFast.packedGroup 6 0x19cc2e240438eca0ce2001c003000d00fe12384070076062a01cc2bd02e600b2018c0a710a500ae123803b07fe26b40338051089d008e4e781bb0806113a005c9c106e2023a004c005001226fc0e34009937e00144e1800b137600244bb887103ba247c164839b13d20554468805508da00ac2248329004500ae4e189590f4e25dc00282ad13720fec21387c909c2275c518803f06f20afa011c43d007100264dc800b00120d9c4c18007138621bc4dd85771b92001462e8509168a187460f829302da1cec48f823f0f92034c0db822d061a1f1c45e8d7713ae2f943f0858d007e34e41148a090eca1494543802b17a2235c3b8808d073e0cf404e8b5d024209ac08c8195008a24641ed86671aee270c1c48d4f1b6e00c2004c9bb001200140ee8655004500c66ab804c8057270c4dc86ed121213640f0850b085d008e2d1846c801336dc4dd80091a72317430e8007183e0a4c2008a8709da30cc4e1800b0aee372400282ad0a1205b44dc87c91aee28c41bc8d4f011a0cf442082730cce00ac4e1823f123e1cec43789b90dda18ac484860303c2008c0778325007e136c27e82430bfe04c432688cb119a0504329812d0195008e5ae8603000e270c48489b90a1237246db87c91aee15dc69c8b450c3a307c149816d08023174543833d108209cc3338cfd123e1cec2768c3310de008c07c85250b1a0afc02b804708221ca409889b311a6048410e874b0fb624644fa80850eda1f946ab8a1919d21dca015cbd109d61ca44d981210e9624644fa80850eda1f946ab8195060a27b2011c9c3097e1bc4524870a8017002c4dd80051382275c00389c310e21184187836d055a15d43a888d311ae0ffc0ee810f00f60874127400b93762704004c461061e115400440078046270401889bf000a002c00381c68017008c4e080050dde122c4e289770b7d001e01189c1006226fc01589b90046270c00585650ac2270439d80071306247c11f88bc800f26e400580051376008c4e185650ac21be44e08969000e1b9c29480870e7609740e6891f047e1e043f0811b1396010c46f88b48057002c4dc89c3004626ec057800501220ab442d89d9005609842f74043926e022c15a821302f2107a011c9c3004627144bb800b015e0244002812905760fd2011c00b015e0244002848b052d002e00589c509a2002c4e2866513721b9c01186ef01b21b4a011c09113820db400589c50cca001415689bb14620c4c147400b937e00140e389c3000a1dc405089c109a2021c11f886f123e2f944b489b9000e3724048848b0dce1cec62e89bb16ba0774054878110b6010c2988185004609ec1db8db710ee353c5e881e7073e08a40058ce90a1227042bb8d39012235dc0438cfd0c3a30cc40b8a87067a210413980650cce1dcc024822300d902a647788f30eba1c9a050c0050122275c4dd409181220a32004c005024e0022048c9bf010e00144dc8755038e001a046c38d000a122c1fd81dd008614c2043c005010e023424589bf07f60ecc1da8091137501b66ab89190fca27d4036408d938626e43738567011a270423e87a3107214a400283ff054a25a437e89bf065a0b6413483e1137609741c687f6811b021c002848b000a26fc04383fb07660ed404689ba81230014152870710a2271c513408d861e115a043c9bb010e271433289b90dce25dc441828d01b226644b181050495021e4e284d1138101b6084876d00d90216084806d86c601b203fc003137d01d608c85e504e6246433389f5021a0d64036c10700bb06fc377834a80b7216c427816080a706341a4805d0289014615585b0809b1a9410740499a720e043b98d3913821d2c0d7820d0a0d01162bb85e4807310942984031938a220c33281228057270429480af0fc20d1c0bd40218a6e091200dc6f1064d002e005822912010016002801b06ae006c151800500360ac44e1886f133e00840228983123e213c39d80910c7e028415782a9075e1ed41aa4021800a006c4e1886f1382267c03f809a800b006c15889c300be011400d82a30056270c186891f137e33f46bb82b110de142430e8c1f0526295c674802112122f443b884eb18ba1d94543833913a6353c002862101362f944ff839f013a1dcc01889bb0072008403a40319b9236dc0d887db02760642002c0311a7600e46a7802b183e1874149801b0546270c437891f056226fc4dd8a5712122f442758c5d0eca0ce45438771004233a467e8d770a1200146e48be5073e36dc04e836f024204ac0798961026d00c601c8d4f00360a8c67e802b13860ac448f89bb19d221bc52b890918ba2d1430e8c1f05262f442758765150e274c19c8021120e011411681990e7635dc4dc8577011a2d7437780051b9200c4277826b068636dc18382b28073006c4df89bb138621bc48f82b114ae242462e8bd1004235dc4e08d39011a1bbc01c801b137e26ec15482af14b2270404686ef00421c140a787d90b7a078c14f40398092016a010c9c310de006c151891f0562295c4838045045a066439d830d130626e4336806d133218fc42284a9009a056c42584c28037011400d89c512f2270c43789990cda1ef411580d90105006e01c801b010a01444e1886f008a26e41c3801d004226fc355813b08c2247c3ac80b7111e021c1c189ff089e223401981d914b20db44bd40519376) (ReplayFast.packedGroup 6 0x11400f8889000a091c02c807d06fe013c12789c3007a26fc0928017123e1c742bc8094808b00144e0800700fa091c00b812500760dfc230803f009e016412789bf00aa249c0678029014a1c7424380dd023e01ac011818900c900fe18789c0807b001400389c1024a005c230824700fa00f403486ef000a001c4e08125002e1184123807d06fe00ec4cf8159061e031438e808500e20cc4195805101ba02d4023403d8dde00140e9899f10e500a64df8167000e00144e189ff048e00a409d803f01a600f2014c16502ce001c00280cb138627041fe89ff048e01f41bf803b019a27bc015809b01a203042a7823d0e3a19043c78055008a0374064824f0052027c08e885f01860a82069c9c100fa1184063806881a3270413c8981050103064e189c113fe0054060803c819b27041fe800706fe1184063892702fe0192065c16702ca00144e0806307c6031c0028007138201f4123806306fe1184027806900b2093c00640c182ca00141bf819b0fb207ba04aca5707e2268201cc0c100c6267c3ac80cb0f46213c00c88310c3e00e443789c28073270c1238039007602542038a048197018c062c9c100fa11841878371009d030606280c1138503164dd862b048e26fc4ff803b0eb2247c1ba83830a86093c053885280c7270c3ac801900bd003600687590032017c4e1400d839a00344e1899f137e1d6448f80c110de018c47f40c1923e267c3ac8a75003102fe0ee85a308d9023e0e6800c80af04f4004405381d203b44fe89c4802f004400b80568017014c00581b080730ab401c408b811e022a05ec70506f9004e0098015063605ba006c00d0011013602680088177295400440b7839a002c21040b193de1032004c0090009017633380b106b202dc02e40b997ca26fc00181c480ff2f944df8003183e0b42003c07f000d02de099800b020d0036005800c816726644e24075801601d2044c00b011102c6005810c8083002c020408180160202057c90d138902a60058136807b00f44e240a38016252a050c4911389025e07f89c4812319bc4e2408d8b062712045c72f1389021e1e789c4810b002c0ab407b8736271203bc00b017901c6005872080df002c431406d80160a6a02dc7bf138900de33989c4806721c44e2402b90f2271200fc00b0899007633889c4801b27142458019001a28ec03f89bf006e00ac1d9853102de007421a801e80572714015848b006626fc01b82ad138621bc1ff837500760b5c51d801900fe09343908421030a270420b82fd00b60c64236871d0d7a007450381a3034a007c216829880b72714225891b10da09641314037876a168a015c9c509160064006824700760dd44dd80a713ae29a442989c1138e00ac39d89c5091600cc1568375003226444dd80a714d20d7c4df831d1306247c39d804b08da098429b860305d500ce29a805a805f26d450c806680370c0c4e1400b938600bc4cc800b0ce219cc478802f133201b400589430072001433886730a6e25141ba811b005e266400289a90e6e0d844bf400b805e001403f89bf005e00144e1800b12b22704187810106ea286c248803b00da00cc2ab882b0e3a037403088f904f21aac00d813b03f202c200dc02f000a0dd44e1800b12b2286c4e0830f020200ec03680330aae20ac38e80dd00c202d452a801b005e00141ba8491007601b4019882b0e3a037447c89c104f2093c08e80a5061e288c2228487151a01540118a3d02fe00da01cc0050562295409c891f0071002e00589c313322082005c02f000a1e9c4e0812514aa00bc00287a7138201f400d831d06ea1184198806d127a2504005803b0066049438e80dd00c202d413c835d088a07ec02a832300d201ac51e8407104d01b60178005048d00e600288ff11ea27fc41d401b8072270400d89c280cf353c2bb8986807300e400d89c2807300bc0028371039a00bc3ac89c310f200e4203891f14ad00e601c802f000a0c3c032c07d08c2091c034882b009e208c448803b049e1c7406b80dc80a3028c0ef404f80a20cc2017c9bb055a00bc00c800907660ed42238a6c805f26fc0048019014e122c2d1802f08ed013618d8216807301fc003400d8012003400980ab00e100ce4b98956804f12cc4e2401f8a22091c2828076803300644df401d815a00e200cc9c30032073c0e685aa803716744cd80df157900664e18759133e006401388e5048e05a400d813b108d006e51d83148033213c0138003048e006400e801f04ce080403b89c30aae1cec019870f123e1d644f5801a8067155c20c8027009e0adc001824702d2080409c804507fe267c019848b0ed10116055806f062211b418189c0806701344e24027800e270c1568009138a21c44bb87b7137e0c0c2d582b91382073c2ab836d043e009c20c81690f6e0ffc06f84b314e61c5c35582dd05d213e2013c9c30012271443889770f6e0ae42ab83031382001c2d581cf0b92087c1b689bf07fe0ab406f84b300021c5c01382d5006601944e18009060627041b683ff055a27143db85ab01be12cc38b82d5006621c44bb899b008a17444f9873b109e0ff448f815d06a90196087824f1376051c12e82e3135d00262458008807f242401f405793820f8c52d4055938211940fe80c10661014604b808e809b1edc3a24047947203341a68395072e0ee2022c9c50f8a))) (q (q (ReplayFast.packedGroup 5 0x23c03f8765150e010c00584310dde33a45f289bf039a000c69c8cfd001a35dc00080090a12080c5e88771003e07741108db70d6202746e485770051002e0478009001a004c03f8be5137e000c69c8007183e35dc0008c5d13762d7406d8d4f00861d942bb8a870016023c315800906ea00344dd873b014e247c44480011386180c284890907be0ac44b281f50876004414a899110c9004662e8007183e023c03f8be516ba036c3b28a87000200344dd8577000634e46a78043108226fc12e8ce9039a33f46bb802b001e14343b980490049002e5e8877103ba088404e86b10242008a001c00900fa1184047802b061e0dc448f80071376029c00182b105520abc52c89c310de295c01d8407006a09e419b809905a5000e005808f001a0c3c00489bb014e092c4df891f0002000c562885b0e7609b44a889910a6e27ac00889c2801726ec0478007183e2f944df8ce9123e11840068c5d001230cc27681cd138636dc284886f001626ec0048073137e118400182af0145002e6e4800b001202ec092400b82fa1bbc5158d4f17a21dc400f800a802321bc504400380060024092801103ba26ea008c009061e0dd40e38247007600340088015015603c43c7801701ca26ea008c4610145002e141829314521d9454387291366167c24f86a31aee00440058cfd092627e40eb400d9386000411f800d12d6229a006c005001a00e2015c02b137500462f980108057001401d824706ea00c2014c7731432048403a4027801e0202012c02f0081008e6e480a8803f04bc09588c8802f01f41bf80dc80231dcc005400f98661c7a000c9c3002e02cc00088eb001e1d743ab80270aa5003e00b805e800326fc0038017000a270c0508029001e02cc00082af0022270c4e0837f0aae024404b82f1058a1ba2000c007002e00144e180a100022704031824706fe01f40078055005202cc01d80110aae02340fd80590e3a1e3c320821b0e1a037404f80c9005900464e1802b0946007401b853700bd000600b80051386270400780b300560dfc00a8001002209dc154809712fe1604319811b00b62132007c017000a270c01589c106fe073c4f7800f04ee0244251400f9382001400b837f00c607240e587d901a2270c050801f005201f401d854f0e3a28943c7803d001e027c0648117004a093c4df8061101e0cc42338022807b0014123803b015a0372016c40313a9007e01480170276001412389bf036a223405089c2802f001400389c1002e04ec0fb401793820c3c003801f000a031c0e989bf1382049400b84610052091c03e837f00760cc4027871d0fb203740168286803f00fc00389c108c2) (ReplayFast.packedGroup 4 0xa3a00bc00306050056001822a8027000c15c40118006021a007c00300f5003600180b08017000c4754009800600ca003c01d0007000c047800d001227e44dd40039386000c4df800b011e00340008009047e1cec4dd8375014e168c0ee80bb03ea015c4c886ef0236020a001c08f0056001c0e689bf001e11cc0088483001601dc00989c30dde00042bb80031a72353c05c8c5d00fe1004543833d1082307c67e800d002a14246748026801f004424186ef011e00042bb80031a72353c05c8c5d00fe001c2008a87067a21044df81cd183e33f40068d77005600246e48ce9002a003c09087730e9602240338a19002e10a422d8012802f001c00f4015811e2aa410189c28023270c04780010aee000c69c8d4f0172317403f8401150e0cf4420800d1aee00443a589190a1200540478001001a35dc2bb80031a72353c05c8c5d00fe001c2008a87067a2104008874b0a120104033800b016e2f944df81cd183e33f40158dc908e601bc0a9806d08be0c64674801314321dcc00780db16b602f200ac3db00ba36dc4fa4013915622bc4da825f0a19004662e807f000e10045438be5137e002c0018d39183e023c0048121001e247c55480db0c560f7c5ad8965017d002e444891f001600445548a2b138500464e18007137601345ae8c5d183e)) (q (ReplayFast.packedGroup 3 0x984003800d047a09dc0454005800626ec4e08001001201f41b8824702d2042c15680048017009c00a40098006029c4dd400580060dd40538669048e185401d813b10a6093a001c9bf13760774002800907e60fb41f38489090a006c4e0836d024e09742d1869f0b2208f41fe827700f21964049824f101e0cec0d6815507b2000c0574009800a26ec4df801b13820db415683ff0032077451883fd00120eb42534009800a0ab400c891f1376270c0048027003627041b68a310016004c0078899112600740108010804f000c23f401b8006006a012c00313dd008e00189108043000c029401f800600844e2401d8006) (ReplayFast.packedGroup 1 0x9c3002e26fc00189c106e2000401389bb024e00140128023123e002c02589c3003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x880008090000800400040000000000000100840200004a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x880008090000800400040000000000000100840200004a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x880008090000800400040000000000000100840200004a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 58, 77, 86, 91, 100, 158, 174, 187, 204, 207, 215, 231, 235] 0x880008090000800400040000000000000100840200004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j15.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
