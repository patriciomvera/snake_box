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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12f63df84bc898326e4376855b0b2912fe31588fc897b1ef40f241b1836226fa25dc96d12ea274225cc7350f0112de4008a7b0ff511f623e89c0896b1f0c0f2447f849e11fa259c44f13890a9e15382a103c112c64df81530826069a21fc2b3087d12be39c87f8895b200453987fe835706ac4df44ab84ae24944b989ae89531e145388788894f222c44681e4894b25dc4e2449b8b3226e224cc473089511e64048478892720dc41989d089230dd41ae848f86320c6c0f0447d87e61f9c23cc80d03d111be2ce89b8887f0aac0f0443988e61096044820c8217042408581e68847287c33d44118e46233c452440f8f4a1ea40f243f5842e284410943f393821f8c0df87e687c726e41ed837f03c209dc16a43e186220c340f043db93720dfc1ebc07301a90f561568292879f0c5c18a81e087770bcc17c81e6874f393472e428f851e32aa1d1c28f19510e861478ca6873f0a3c652439d851e328a132c265177d0e4e1328bbc86fb09945dd437984ca2ee21a9c265176d09b61368bb0869b09b45d7434b84da2eb21a4c26d17550d161368ba884e309c45c9432984e22e4218fc271171d0b861388b8c85a309c45c542cf82522e0a166c28716550b2e1438b2885930a1c59342c7850e2c9215fc26f161109fe13f8af8853f09fc57b428185022baa145c28115d109a656d828b04d22b3214ec28b15910a6e4d9872685331c944e1429792ee0a5639d88bc85270db41ae42918baa175c4e8428f993e000465041a7834e26fa141c07300d9014e16a805305b909f65808b03010714ac04189c084e32e1c1038b8884db2e945d3815582aa26fa133cb9514162e5a132cbb304162ed2131cb7316e22d145028b4684b72d6c071412982522db45ad826102520a141438b6d04b62c6c5958b3d02520a1c1378b6d04b62dbc5a98b55168a2d1c59c8b29051e2c62130cb2f14062cc212dcb5b162227e45894129852204a41438b2d050a2c7c1418b0f04fe2bfc132826304ce09b4138826104b6396c72c8a8e84b7096c54e426184c22aaa138c271156909b61368ac284cf099c569426384c62b8a132c27d15e104a6143828504de09fc1408b4116862cc45958b1b163a2c4c5858af915d60a4c134826515962b345638abb02522ae2149cadb15ae16aa148c287050a09bc5ab8b59168a2d1c1468b3d16562c74147cb09160227cc581428d968e2d1459789ff16610a2e1458ab703e62ae2145c26515750a1e590820916450a161378283161909be142828704de09a41328add15be2b5c5658acd158e2aec0938ab8850f0a04576428584fe2bea141c283050209f4577428384fe2bf2140cae500062b9a13fcaf303ea2bd213ec26304de2b82131c26704c62b42133c26d04ce2b02136c27104da2aca138c27104fa396472b8a8c84fb096c54d427184c22aa2137c26304d22b3a131c26704c62afa133c26d04ce2ac2136c26d04de395c72a8a8a84df096c54c426d84c22a9a134c26304ca2af2131c26704c62aba133c26704d239547298a8884d3096c54b426784c22a92132c263155a09941338e511c9e2a12133c25b152509961308aa084c7098c1328e531ca22a1a132c25b1529098e5518261936a2a7a12dc9b11521095e0048a43001509560048a410015093e0048a3f001508f60048a3d001508e60048a370015083e0048a230015001600289e1000d082e00289df000d082600289dd000d000e00289db000d000600089d90005081e00089d7000507d600089d5000507ce00089d3000507a64db89b31399079e4da89b1139507964d989b7139107864d889b5138d077e4d6800a83bb24bc00541c790ce002a0e1c74d000d06fe3a4800683671d1c00341a18e82001a0cfc7170005067638a800283371c4c00141998c46001a0cbc61b000d060630c800682fb17bc001417b8bda000a0bcc553000d05de2a8800682eb152400341618a8e001a0afc545000d0576285800282b7142400341598a0e001a0abc503000d05162808006828313fc003413f89fa001a09bc4f9000d04c627b8006825f1344001412d8996000a095c4c9000504a62618002824f13040014125800e12fc0024123800e12f40024119800e12ec0024113800e12e4002410f800e12dc002410d800e12d40024107800612cc0004105800612c40004103800612bc0004101800612b400040ff800612ac00040fd800612a400040f789360022079c493001103c623e800881d7109400440e987460022073c39f001103861ce800881bf0a7c00240cf853a0012066c29b0009031e14c800481870a5400240c184e2000205ec269001102ee0b08004816f057c00240b582ba001204fc15b000902760ac80048137055c00240998262000204bc12d0001025609580008127027c0024091813a0012047c09b0009023604c80048117025c002406b812a0012034c0930009019e048800480cb023c0024061811a001202fc06b00010176034800080b7019c000405980ca000202bc0610009015602f800480a7016c002404780b20012020c057000900a602a8004804f009c0004025804a0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x326214fc39f053e189c644429f8c76325a14ec29d06fa02a45ce834a853b187c5e4428b85160de41a482e117350a2e30f8bc684fb0b1c2f3827d053e0a2c14e863c84e736241bb8d868187000416e8053018609ca2c7c1f50112163a099c20702e2053409945b180021d5439b87188a3307d428c85128b4f07d4051808900d9160610e813b0b4e164a2bdc1f30ab1141610385048af316c44e244e1828e1602251c8cb119a15ec2bc425784ae138220ac41504ae0e2c24484a28b2f26e42cb8a4b08dd114e0c78a090321113e4e28453146a113a050c20901411b0622989c48897112c4e2445588aa2712196c32d13811af600087188d7708f449b46b9914a270a127c24f1311125e002875284ab095424b40d981b226e22cac59513711ade2cb89b88d6b1fa44e046b38fca2702255c85309551ac600082728d3b08e4436469b840e04ca197c32f13810cc619889c0866b0cd44e043338666270234ac1f500d91a4e06989b88d2303544dc40d781ae26e206dc0db13711a360f9802a835b06b44df41638416058a0d4c1a9137d018e00180628beb081c2fa426b841e09aa345c8a713851a2645489c28d0f22ac4e1468584aa26a2341c94b13891a064a789c48cff095c4d7467d928e271233bc8a1138519d64a889c48c9725344e2444d9292271218fc44d13890b260fa851284c3095c25140a9863e02a45bd8b7d16e62dc4131826101522dec140cb7116e61732130c9b902222d6c5b08b4b05022cbc0578b308153192c1648b5b04c20b245ad86750c9602a41408b4d16660b1c2f3827d053e0a2c31e829d158a279c563467585922d6c32589b9168e2d2c054828084c32d145a58261050102a659780a91661199e6b185491ac9154637685508cb302cc05881e08caf26e43738529093519564df8171029a069a329c9bf028e06d40d8463d8c7a2b62164c2c916c9118e2318e208ca3118c70f464b85922d9a13ec27d1609179e2f38b148c93245c47e46478072015c16b46459bf624846fe46439a220bec689461b83ea0c4430d4641988e1a74624463f9ac6203c6b240c785aa031c16b462f800a079a313cc850e0a320a2d0cc5518ae311c6248c3b0aef288461944e786b627f41b244d39212184a0d7c1af137d0da61b08a2906b50b3e405880713a10b2e24c89c4857f086c10a428d86d20e1c1b24287883205a41fb42858c4e18bc0f242718a8216da137c4e7138909b619f880f1381099e318863303c909960f984d282531ebc3d681e48173099c31f826504da09fc5d1827105960afc094826f050a0a1c5c18b71170a2cbc14682cf16622cbc5b98b7116022c0c05c857713710b3e5848b1d059e2cc45b98b130b410b3e5958b1916522cfc5a9825b16d10afe15f8b39059e098c5a742cb859e098c1658b5316d604a45c2463f8c3e2f32133cbe117be18fc1338bd08c7f09fc5cf834d07260ca630f8bca84ff0ca431f82c916d609fc1658b548c7f2e041648b6516b62dfc5b98a0716e10b2613f8b51169e0a34140c269166909fe13482bf167509a6164863f0c8209fc140863d04d1190613e8b068c7f179c58b463d95aa13bc56b463b9922083c6494637999a0014667463599b60ac466e462d9b26217c6ca46239be2101c6f94463938638742318e1a8c4338f412a8e3e859b391412b8e4685970afc59f82cd0bce0a1458d42bf8596188413e82be8c43179c58c427d960209f44dc807f1605187e5e086351785187665f873d1981179e5888543162517865b88b730bce17840f4461b80ea01b230cc1e90412079a30bc7810f1613ac30a81e90f22274230ac78f0c11184e47e8a7511ed182e291867a8c131e540f445fd921223ea2fbc3750be515662ac84d909a5168e2d1849a8be71d643af835c8be3270c4538a6d115117be3f089c08bdb0c2c18081e68bd7101c02945e980720c2c16b45e388c6270a228c4511389177e4e289771106251a2ebc87b10fa0792231c95d08c627122eac5bb02be17462e381e88b9f07240e581e08b63256443889508187030c0f345a987f20fec4e7459b8b3626e22d3c9f503fd16760b48599827606d40c94593843a04ec100459188ca08840fe458f839601b22c5c7570eba07922c4c3b5076607822c3c9c10fce29b43f4415f8b76057c2db45858fc627022c1c8a31385160610e821481370834109809b0aff087c0f3457d80fa03522bdc5e30bca27422bcc8d1119a232c46781e90bba177c4e8455f9bae234c6ec455783f627c40ff45539092214c4e844b58f8a12d22a8c6250ce21b4a2a7c6ff0cda1b5a2a5c6ed0da5152640f881903d1151e50681ac8a8b12f44a3453b910e22140f2452b97fa304a28acc4704463122288c8551061143e52385c08a1b200c52787fc82fb1fac4e0415d82ba05f40f2450b900629444004509937e06c450781aa8a0f230453888c48a0b17fc2fa45039c0a08f470344d18e7625dc268450190a212b227fc35f14620d6a27ecd351a9513ee6cf82391b4113d671384f489f328cc22944f78ace1b5a262c4c51c6113d62628e2e89e7233446589d089e325cc4b589d089cf115450d844a89c726fc1e683c7035913864b98703135d131e4bb84c689af180c0f444d1897a1fe2267c461099b073422844cb88c21142264c9bf083206aa263c73b0ff11316715824f1c59130e339867103c9) (ReplayFast.packedGroup 6 0x54c3c4878b09de107c0d3428985121ac21c0c38110862702496c0330d1924ae4bb8914924711cc22b406f810a01ba397c7f90e5e200c0ba81e8851715043fc426986160b4a0e2cbf7038a2fe2131c26904c60a2a490c0790f5d24666788d04808f03640238690837b2fdc0de8bf8922b11e428684ad0e6614dc0f449138a7a07923ffc80d0a6e1ffa488cdbd1b95243660f8c26921704740f34905900605d43fc411b96e62dc408d812103cd23ae2fa81e491ab356c6b7406f80de1a52460ccad04f632ba45cc04f0fb51cbe397880303861e2a45bc37106b922ce6e78ddc91631cec48f878a84db09b40f348af8ef618b4262870f065213d41c946998d3207a2455c361145a0d72454cc271875229e23c81e90e5e200a452c5c50a6e16f2451c461063d1ad629e82c88a4f27040f484790a4e1ad2450c15902ae1ada3ccc79b0f2e2742357c9b90b8a148c24d4299815602b40f0427b853209ec4e046a5906a20f427946098c121aa435687988c131a9435686af0d5218244e847998f3207a244ec08f0116036a446c919120623fa390c7210b6122061ff887780760b52108c211141a084a436c0ab015a1ec2434c9230cfd219e0da861890cb031c3d7818e899b25644e285e30999218e3688a5f0dad217e12586d690a726e425187f309b6165a424c9c313a213cc486868a8e571c7439586bc90771bf438184f2904f057c2dd81590fe51896314862503c9209609c814f0d351f2e4dc80ab0f95208e09c81650d3514163128504904326e429285c5093520462b889b9107214942e286ed0935203e30281e88ffb21cc43a81e48fc321cc3f047f583c2173c09947f3919e23440f44083810626e23f5c7050dad1fa60dc803908a5151e4df854703551f96315890912011f8e15680ad0f291f8638f85b08afb26e4123857c8c43096412f89ce8537270413d89130536188448a47df8dfa1b8436a47dd84ee1ac23edc02f015a059c34643db8dd61b9c4dc80ab07b51f5e4e0846100ea0cb2267c4cf13891f560eb81d503c11f2e4dc824700e21a423e1c7050da11b7e37e86df0dad1ece0b586d084a7094c36b47b187620ebc0f0418b8316284c0c647af836a06e40f347a18496153a269c62b09a51e7e123813903191e5601881730d191e462b582c88f1f21fc44081e48f0b1cd435e472990760e044e047159b7637321cfcdaf1b160e7a388cd671af11c3669f8d588e1334fc6a947079a2e34b237ccced1a0118d66768d068c4f189c31a46f5989a3182378cc4d18cd1b3e1a98c368d9b308c61b46cb984630f2168c2d1182501360268bee8d8f2f545f746c5809a2fa231dcbd517d118de31b87091ad118de30e87071aa9187630e86f91a8118761ce86f51a5d0e761a4863b1a310d2614f86371a050a7e30e829f06920e7465a461d8c3a33ba14fc623053e1bc463c46238c461b3c63146238c3e1b34627461f86a61b2c61c435386a61b1c612435385a21b1460a42d1854e187c5ff42a7809a0d4c5f5428383ea004c1e78282809b0d141688bd68057003c00681f3009a0a9c015461986161e4c3ce83010c311886431872884d309a438a428b84d22d84145862316f10d1613483450c422d8a231c70d08c5140e28187108ef71c3438847739baa378a3b8cdd31bc51db66ea8de08ed7374c6f047659b6a371a3a9cdb51b891d466c183a28e9f35846ba474d9abe35d23a5cd611ae51d266af8d728e8f34d46a647459a1a348a3a1cd0f1a451d066878d248e7f0df467c428f98da0a3a39ecc6f051d1c9e6228c588e4b310c62c471b988a316a38ccc1b185d02e605c8c0a8e2f02e4604471596c20d12134c71504d22cda38acb3316990b3671a82cc872738cc166434d9c6a38e2194ce331c7102a60548bf2853b02a45f840b9815202e45fa427f853a2f62054c71506520e4c1a680a904fe2e8238ac29d17b91c4e14e8bda859b38dc16644c59c521312231ce1908c51c4670b84628ca33854328470f9c261942281cdef0a051c366f685028c7b37ac31e462d9bd218f22f3cde70bcd0e8e6c883a28743363c1d044fb9b1a13ec3168d9889f713ec6d247099aa21c1e69e86f99a561bd668a863b99fe18de30e8cea86fb32f41be437999760de21a5ccb7069518d665983488c3b0e7431a86371962187466146378c6e334231ac63519bd0a3e640828e85c331fc17042c798f60b1a313cc77053d0e76378839d0c7631d43138c868c7718ec64a46f198be1b3e62586cd986a1b2e61086c798221b165fd861f97ce0d4e1688bd2868b2ddc14542d18c46187c1a9834517322dd4168461f8c3e2f12311cb5f0c432ccc5a4427d958e09f21d3cac504f90b361d382cd0c42390a166c2cd1c950e9e1d386230c423902311c2cd1c91140e2818e030c4637e2281c5031c1918f631e8e010c4637da31ec5031c15179e2f38dff0c4637d22f3c5031c110e8e1d1862d1b390e8e27d8da887430e843168d9a874313ec6d3439f873e18b46cb439f89f6368a1bec37d073e1874665439f8c6e33621bec63519cd0de61bc837d0c3a33221bec63719ad0de631a8ce486970d2c1bc861d198d0de631b8cd4869718d4671434986920d2c30e8cc4869718dc66943498c6a3382147c28f0692189c64743498c763272170c3a305c2189c64642e18c76326a163c3a1058e189c64542c78c76))) (q (q (ReplayFast.packedGroup 6 0x7da557c87913850f5e4dc81e105320f5a556c56b0ade07920ddc1bb036e273a555c8790986254a554c51d05911fe63fc8a790ff52a9e42d884f06c92a960f3857f00f62a8e5258a4d14be0282530c8ff14c223d2550cd471bba356c6e78d6f151a27aa4fac2a313e92a7e37f855b0b792a7613386ff0ab61b7254dc7bd095d2a6631f8d6a952f01f40fc4a958e462322549c47903d21ccc401457b820215ea543c373139d27d61b683648b3726e429285c50b35258e6ed863c8af70a142bd472793820ccc4fa83348e371bfc368424f92c6093a2bbc7270e36311c6248c3f0aed219e05786d29077056409f85be904f181c09e860510ce06423b2c83b104d1d4e4e184f313a2258c35c427384e61d921d1c3a30ec90d2e1d18752858f0b1c1a5429d853a3012054c0a9180d1d964c5876489f7262c6e1437d89f6359c6be437986f223041be8cfa94670de467b498f86f233d227dc4fb131d0e866c083a093b7043c543488f820e223c2c5827b0d7924d60828a32904b178c4ed414f82e2053a3cac55b0dfa17242dd472190e61c823c8c6630a3e1e42208c16510490ace1598794856b10444e14283801a0a0a144c2b5051100be025802e85430ebc150456d8f7215b23f0c7930bda1e7449a45178cc614bc28b87908f5b1eb43f046c78e261b1a548c7630ec20792547c9770ce925ee4bd864a87570eac1d681e085130eac1444a8d9afe0e82543ca8713852a2e3d4853d09592a26027868c950f1fcc30286b8950b18042fa4a8391062712519c1010f4a1ce45194a779106247c14b4a119422270a53ac4d504c915a61c68366815f02bc2b489b894e309cc3a9402f814a059c0174a6f946228dc4e74343868618fc4e04a699072270252fc06100ce07f252cc86f123e1f9252acd6b14a7263c6bd84fa94a31bb451d4a4d811a024c0fe4a4b80d6023c0fe4a499372126c522859a948719ac33481e48687358c1a18d649483007c00e811b13720a020e1c9c31b6e36f46e887730ef613140e184f50e1e25343164a3f92ca1a1251ec24b14771b5453486d2946f34441848d129467175c38f86bc9463344c1828d10945f34445178d128e231c441cf4a2d8ec2099a515c6d50da61c145348212944b15d42b9853a944721542db4a218c62221c47a4a1f90aa286e41c8830942b06544f481928ac71b4452a86d8852b247c14a43158ac6146c32f831481b303644dc4a118c0e24242c14a0d819e079a505cc3b18a104464dc8b47022115fe10e857e940f26e401d82470d252816187846108ad280e4e186030b0527fe4e28473039a113a4fec7b50f72079218ac7b90a7e0b22150c31504ee0a84144457992ee15e24fcc27705bd27de26c82648d53311c3548c4893e70b6451282d68c8f031c32381e693db35bc6ee8d7f1b9e0e844f5c98b1b81279e0b689d893cb289419849e18a4a07a24efc13d0ced2776336897b12a5276e4e0837f00fa0cc2312c6250a95275e4eb89c28107270c4ac887113ad01fe03f808293b30ffc4e9495f8cca257c4a949d78d72296434349d58cda25e44a949d3807606324e6c7390d79272e4ad8952835b26fc0d689eb035d272609c824703f1271e1bf8880937b00dc0f349bb84f61c7c1964037860e0dfc01b82d6936f09740d349b590e225dc4a949a990e226a24d8c6d70e0a06c2375c6e50dd6063a4d7c27703c126b603d83309357122c1ea49a992ee12f44a949a799fa347467486f88adb15b435a49a592f219f24d1c69100d6035a2e8c5c50ba102760c6809d031d26862dd8a4d0b7d027e0fc809f03f9267613c82dc8223098c1a2811116b5266e1f088b6932f11841964993937e05240da81ac926b082c0f448c993822324359427f874e2f944df8bd1037a09fc5f68c008ea3191445744638c8a118a139c2730ea10e7e49a8273073d179e32285e689f709cc27d4713874e1c4a313c8c10c4d0a7e1d388c104fa0a7c683434b91820d2a1bcc8c106f11cfe460873e853b0e9c14e4991874e09fa026c27d074e0132054c3a70151187613e88c1074e18746a94349874e230413e83488d9f0e9c13e86ce8c3f0e9c13e861e873b09f41d388c1073a34b2362c27d074e1b12311c3a704fa188a168c3a704fa0b42153c3a704fa0a9a1a2c3a704fa0d12131c3a704fa098a1a9c3a704fa0d4c61e471981721c623bdc6450ef5140e32285028c7b191431e462d8c8a18b23b2c9350ec91d4e49a8752874309cc1d043a384e636141d1498f926a36c24c5c9351b6526262b0856503c9261e0a8869a92ff054c10a49738a2a3152356c903120e2742354c6ad0d5207a206cc0db13c603620a7c413029e069a4b8c0cd03cd25ae68886191a2523b647686d292bb26e41ba80310d21254615482af03c1253e4e2866d12f619f22a7c66d0a9e1bfc52f86d0929b157c6ee494984fa0e9c5f282d0928f0bd417b89ce9277213c418493980ee087c100457d937200ec1bf857c926f131438784f503851c5e13388f481730e9c38b80b917c606f205cc29d017124d66d588891b590e9e5ca813d172d09f61d3803f04f9070e71d82cc82232dcc0888b708343070c0d087fa926721e44a9402f805e1a32498c5bd026e16da497c5c90b962742464ca4b02f9210e0f484eb0ba9010e2e285350b7900b601680430d191e2620983f68d631cec464441f937e) (ReplayFast.packedGroup 6 0x28be5968a2f134d2eb637f80af0da12eae222843303f12ea612c82be974f31a456f4ba58cb62e8e37386d69573120c1b98ab897431ec44ff4b9f80762d7a506c2670bae23f202bc05714192e766008b2891f323e453f88f4955f101c55788fc97370bcc4ce4b9985622d7a5cbcd1b16592e5610585d285230a443f94b938562101c5af4b8585fa0882504c63b0a550b0e0e881d303c10b06688896b05820b0c0da81908ca3347c3a48b2714e2351c3b58d5b170907ee0fd8a0903f9179e2958c288b8314ac36645358a6a170227ac5e70ca213d25c8ccf31a092e3e5298cf11ad634145c6cd571717346c5968d4297131fcc4614b87880a273a5c2c9ed16612e0e6ab8a54970331941634b7f968a26e45ad82810d9d2df64f58dcf16f737745bcc62d126d2ae61248ab893d30b744f482da8c47188c3134b778ed627ac4598b3096eb21e43f24b6f848a063a159c6111509012e02580a505652db655681e509da0992485c117121517e6017848e870b17e43068a72849b09341c28ab896d72d8c3844b6983ca1e4629e879092bf220c4bb895e96cf11ac5b2c45b0d812d8e37c870696c3043423c85370a012d7e1ba82d496bb162c59047999a221e646894b5989b62d5e2e38596914313ac45087828fff21643ff4b558e621e4c3c1450d8e6614325a9c5d10b2d2aa63358aa896a325bc4e84b4f90de1f925a6c1cf0da52d2e0a0849a8f0b162c3c24aa98a7e2aa25a4c4790a4a161a3c2c71f10f61e125a1c71f0f092d0631e8936967f02440f348a78f4e229a42ec85d0cfd24ee3d1893a967b010c4214b3b8226210a59cc21b042d154e2a9883092c737746e58963126d2bfe4e1872315fd2cde40489e0966b1c7c2c243ad82720eb205bc24b0dda02da2e0c123023217442e08a470085293e52785c094eb2a44428883089d313a41338a7503c9141e3f988c70a0e1cc430781e88d3704e434d4b338ba2126a50fc983052923ae30785069147271418788a28297052c0b148c18eb2287a3c3c787148e1e2a387c79303d118de39d88590a82260c3fc40eb8e1e13d2070c0eb01c10e9e07583a681c30dac4e780e106c90e9e1b589cf01c20d7a1cfc24b0da509f65898af1161623ac1cf88c104fa0e9c31b8d78851f2c4c58a828e83872c540e1494996162bc44a44b31962a1d42383cb130e0d0a7e5858af111d60a7a3a3cb130e8d13f658984fc809b2bc4026461d96262bc458588eb0c391b3e5788b0b0d9d187e5788b0b0c3d1b1657886c48c472bc4585862285a32bc458582d084c72bc4131452b961614aa1a9cb0b15e20d4a38ccb0b0e312cbe58580b9183630c2262cb15098913d658a84f4965b2c4c6984b2b96163062594cb0b182d2c9e5898d32964b19c4339858b04ce240249dc75912752c8e37f85d10a1f143c2de4b2190b213b43c04a1d930621bc500c73b118d11564e28455143a0c7a34cc9850ff11a5e1ae8a0106c902ce34b8698805700cc059802a959b00cc5664b1f8cb20d6a49dc8390ace24ea58ec5670db92c6e2ad8859114a210a0c0c1810332230a1cec37511010d265858b1315e20d243838b17073924de58a8503126d02de09d8a15016e07fa4efc13d0d7229fc4ef4b19921218ac47b49d3880e24244e94a2792b201f44e048918de20b1a0cac6711122291205dca2705a502d605d80b503292c5e5178cfc962b388c4c28e249627349c5898d270f5634a2589c9c1062634a2588cc410b412c3e4e288830d012c360b589be961730340e78c0e92e730cc61f8972961300e416b42e19b9635ac1704b0786ea2bda582c03905f227ca415c82b105205f2581c9eb1b9d2c063aa875b03c92bfe4e188cf0d0d2bf637a862695f7091c49c4af9871a029c1af4af7871a029c1b14af58eb22bb2579c1e513fa1af2153caf116b60a04153434595e20d140884af1965e02bc5984aef985230ec55d4aed90aa1e32575c98f1a112ba61b880a706c12b9e330866303c908d61dd8235128d0d161a2828094e718c42fa48c5918629cc4624a8782e205cc247416f82de05b4247436b86d62a1a572cd110bda344a571c2c718a23192570cd110fc2344a550c0b703cd025e04b820c85c3294c6de408d865a023419a42c791d60b1a147c8eb0aee31041478c550e7e31a43a282e109fa263c3a48d0914e2347c3b58d3315421d42313c8eb0c4d2b7e47582e08e7b23ac39e4add91d60a3a1a4c8eb06910e76475839c95b725544974a1f8aba287a56cc6050ba12b5e17d82d695ab0dfc4e04ad391062b4648f88fe959f0c3c1b685f2959b02cc025868c959711d414a4921866a0cc413c89209593116422e81ba958f117412a405f80ba017c1064ac5938a1edc33e487d90fa2a12486cc550b4219044864ac390fa134a560c45107da12ca55fc9830a7e1fe255ecd110f3a344a55dc51518a12ae622f8254917f22f453e88be914f25644da47ff8ffe229a55bc6e10dde27424f0c9e113812a5603b80dc9527270423e8525152527864f0847c901327044048a948443088410d89ce8a6714cc28c4ab58c2217d22b9c57304cd2ace48f83dd11f929164e287c10cf9166e4dc859b148a2082475cc73049631c2054c0a917ca2fb23c7c78f11d522de18788b6956319dc53e85828bb3178c4ac83308ba7174c2ec81e8875b07241d68986943301f412381f91432)) (q (ReplayFast.packedGroup 6 0x20c24581cd065621443d1857104f618ac43786d50dde1b8465c85710c561b5437086ef138621bc4848863039a21443d1848b10521d8c3b088e502ba178c4b08a01089e0c6c18c848f08ea1fd4103867f027a32dc4f14cb990622d3c419891d0927245c279849312c2275a65bc849100e2a2a0aec58302ba161265ac75914b1278e4e1862b15222d3c36a8831123a20cc4f14cb389e6275a658c0cd0afd0a4646588cd052132be12586ed0d210cae1958321063d2c7e239815304192ade301867692ff11cc4bf4a0395ce1b4a4f1c6ef0dc213cc484886f152224044eb891712c22ada495cc2714162e021fdc3ff050d09361fd824c919317fc2c148118dfe09c23f2c4a7139909d655b86d2810709d44dc893b01050c9e4dc85670dda20445ac87f2810709d44dc86ed09160adc13d8327088e270c2ad808311a22d643f9859b07020d9442d87a712551f8e1c68b1e864f122c15b8419064e0c3c18e8a8707ee1f8a193c27513720adc245855b0dda09ec5ac89c312b2242443c8a03064d1f8e203827513721bb413d855b16b2270c4ac88790fbf2324501847882e305c40f0432784f61e9c23c88c9064e0d944bb885b122909d613a87a704f618ac4e180830ae21f7c46588cd13c621e42b8885117e21d8c3f28831123a124a13ac37504ea122c0608447076a1f8a13ac2b709161e9c4e1895910f227740e6890904f6160c09e8a03142210bc099848f04e91f8e14c88aa885f013c3f14275839a2be41ba87a709ce22ac42d80af053209d44bb8915000615fc2ab842f0422150c498870509c22bec0f34cad85321242655c6650dca1b62654c9690c022a1429486e702aa108c10a46d98da6295c36c4ca78dce159c3694c5198a230ba652c6cd068a2822651c40717b223fa650c34517a62d1a52ec8c714ba230a63bc98f18ed17ee08786050bf5327e2ad8ba4993b099c5db4c9b8dfe2cf2587c9c50cda25e45874c999a3e30f2627c1b51429067e0cf8c4e98df0dd434b434d87c231ba166c34d05992c763738b1c992f073c332844a808721640214c95840e0a62502c1cd14092f361ff803b179914462b88510992735ac1d04c918dc6126a2b4c0a70ad1093e4b7824e991f28cc6844c8d9ada0e820ebc1d70b4d322e1288ac6991325dc23a84ca990f19642b443ad82da0eb204ec09d03cd321638f89cc873b0ab41ce45fb8cb602cc33d45f58bf617d2641cd57069635ac6414a018bc6256418f439392ee2802194c3290725320e1d08b768ba72dcc2e98b709903228c51c84ca98ff28e418f4c7d854615a263dc87b184931e6131863a98ef342463acd1f186d31ce6a7870898e30c3c637c36d0d2d31b624782ca89970c3c26545f9814e17e41ae4c6780760dd43484c6388c201f40fe45e58c2a1792630c9830e7622fa62fcc1f184e1b2c55d4c5b9aba35ba62ccc1f18af187c28a8afc93032b340f0869d83ae10e22f2c5e50d3921a64c0886898ab11844ff4b9391f22e4c3ae85d6900320344004c4f825a290a5c2c46908b6113a181c22106062e1211ac2350466251a3c2c6310f0a099a21cc25d087131362b08aa885c30b846ed4c4b891e0da2622c56501fa13a2490c9c106fe2482621c8870cc20e121bcc73d06f12b7656e8378987f1cf439f44c595ba1cfa1a6c4c506990ca62628328987b2c9c3a34c39964e352261bcb271a8d0a7614e8b2a986b02a45954c2f98d62b7a601cc0316512d665ac89b8984b1e945a14b6796ce27120cac1951389308e2398aca8af703f42bd49db8232276a447c105111d0ace43a82b29843101455c49df93be270a559c4071565053e0a789be8a0b19a443a86110a092f7e5ef862695d30c3c5744a1988c228620fcc1d300e207e260dc30f06e222aa60bc6ff0dad05ee462817b0be13056468860d1189304e6b78c119a9e356a566c2af1599303e03a858e981b184450f4c0b83aa075c4a84c098dfe24c2603c1650f3d09a601c826896fb35bc5468b7c947f210451f4b0782ce05940f042138426085c0aa8aca95f30a8c1ba8b07146a2be2602c93504cd2b360b38acc98031d6447a4bff841a019c10a470f8e1e064a5fecc5111212fee1878bc8977b2ef45774b85970a15fa5faca531ad62fce6a78d56832711e43f9819303d12fc626188a697df04f40fc4beb861e0a4a5f4c7f3118d2f9e42788b096bb1cec5ae40438a82260c02185bd12621fcc46288c70c1e1ccc2e84aa58b0211845524a4f8ba2293c2ea4b779b92270c6db855f16ed2f8629586ca96c304645b04bdf8d9e145437a4b7d9b92157c3b58db716f92f7618789f494eb20e42ae8a7497b7101c5598bd990de270a4f1c7611269125e4b786ac83271ccc39184968323064c4f1819097af09fc5944bd59a3a2cb25e9c55b0dfe2e925e7c75d0eae2b9a5decbbd18a12f361ba82de979726fc5f281bd06912f261b68362978f2544496411596e604545b84b9596e62dc45ca811a978b1bf436b471b8cb61c6a5e1c6e717832624369471b955a1c6a5dfc1b900c52ef63208c328cbb19743134bbb84962852304cc470c1231225dcc8cf0e62231a407c80f0be12e4e47e8b9311f12ede3ac88f896df06dc5b74bb589f6373a5d9cd110f2e344a32ec5c10de90ace32e82b2976334446898abd0e1d2ebe27589a096972d2c2ca4a0997a226fc5f281bd1411) (ReplayFast.packedGroup 6 0x37242af896299c309dc1964255890a09520fbc07b03ed26b64e08465068226b266fc91f16b933761ff89f299b72704230830f065933660e68ba899af1b9c57386d890930e3442449e38a8e06bc02489e2808306bc02081a6944b247c5128c0094cb1b5453286d099ab1f1c509ca1303512bde4c185390ff124c61b88af6866b023402b83348d0727143db89311502253a0ebc66512b61a0a039c07303ad334e42789770e761edc4824235877608d4668c07b03f5333e6ae874f14e21dac3bd82cd01d618b4666cddd1b9e27ac5468ccb97e635c2664c5e308c21a02663c5e312b6115235bc59708de1adc03f83770659331640a881d13a1187643889c284fb1874388827d0c7e34ea5c0cb691701330e427850a898f213c26344b9909e12e24e5c27905bd0c1e33289ca8137276c0f44069865e0cb406681e7003201a404d430390a212ba17fc21d043e0c0c17f830703cd317e03d8c5f03f52a5e1238a96835b26fc3d781e7029206b2660c4ef0f01129e25381e5096a16c265fc7e903cd32f60458c5e997706d40a381ae9973256c65bc7b7136912ae38084aa996726fc0b4841916492796123857f0a0204ec2ab44b38966271232ac9bf0832014432a432f938227941974c5f9382024c4f28c5e995b1c4c4df8be5190b2fb4195490d984e25cc620890c98cf213c3ac873b0f01317e049808b065d0d8642d885106c1052e0f3857f02952db62c58b6c978326e401d89a310c92ef65b789ce96d30d143898bed173a30a41a98bbd0a550a463f9829109d616ea34ac8590a6e20120e2c00d079e01d434a41c197ee2fe44df81c5038126964e2866d13492d4e0e7866503f52d3e4e287b70bbd2ce637e89d0958b27144bb8ac4964b06e402485468d331cec34c4ab78e7621643c04aa3861e2912295c3450e262fb45ce863b0a56317c60f8a938c3e29f628a88909493216c1c688a4896711cc2594a01867a0cda48ac4a715691f1e382823a8ed3123c3f140839386020c23b46c189861132301c9b9048e319a2ffc9c3121221bc301448189fa1d22041c48b1386020c4dc855b0dda2d6442c848111120ed448485ff0d811206041885913721bb42ad8b590902270c484886f0bfd12060e689c3121221bc24046c18c0611e44e184ad0a6e07a43e387230ed2123a240c60308f22454256847512ee14dc36085e309ad0936240824c8ad30dd42478568846b0bcc17c82348107020c1ce49e3828e079a4ebc29906b9180e4e1860311a217c211ac2370469195612e86548f9f21cc64247cd8dfa0b3a3e3c9c30fe6143626b85f1099a180c23a850c8bff270c26085ff13721bb42ad8b59119217c43e4859b0fe5143623c850d03d113064dc86ed0ab62d644e1840f09b2165c2e287f30f9e275c3e687c709811f3e3e787c9098125ee0aa88c489af270c3f9868915fe135a464c9c315fe232430188d10d1123264dc855b138625ec0f484d90b36103c3e388c892f726e43768b528a0315fc28081e692cb247c59245b98b7e295c2dc49618dda2f02498c9c50cda25ea487c57f023e0882472c17103c2013c25840838106218e23b89c2838307040f3442584ba109241bc705106d214e12c8b38909319641b1457985320d8a23bc9c50f4e15e2121c9cf0442090c0fe441588ee097c20a48378dda156c36a4225844a251a178c1e7077601241784833881e2da20b8c17302e108ee0aa81a6846f08ec11b81e6904316241fb47ff84ba2c7a208c1d108210cae0de8b9c82bb214c25185251491020e1958321063a270c0ae89b90ab61bb45ac80830fa709ec18d89090fa622242c487df90b21da23e9c1cd1386242413d886f0fbe178c22784750fa61ffa3b4c7d308f207cc4e184ad151614dc3f981930be217fc0f2876913991f4e4e1860311a21a2a195c48b06551bbe5488830865705744dc86ef1072270c2ad86ed16b2020c193c27b0f4621440e68327065622244eb84cd08ea245430189090d150cae4e1827b121209bc1958a0108ea2adc54946ef82ba270c37785a3856e122c1da80c10fc6222448489c31372156c3768b5904f621643e986fd0e06168c4e189b90b36203429b8841107e12b427987c913ad168e3f989d70d161334301847503d2064c48a81a10f9e1f242d147d3938626e42ad86ed16b222943f989d70d1613342ff860308ea245420787cf0f92136426046ef89160adc4e1815d1372156c3768b5901061b8613d890904de073450084750dde0d9442d86e114fa23444678583122a17442ff87d3081d1b864e1827b0dc11f4e26c85968ddf270c5ac89b904f60e0441087f30dc321bc4eb450180ee2a8a0aec15d04eb0adc21782750927122c06083b5195909d624582b707f505760ae83b501820a64444827b085e162424782b709160dd41b381d300e21a542a187a30a02201c4058b6118fa216c0fa857104ea1bf438184930dc21bbc4184275938624c43f989d7099a11d413a46ef938617fc54846e1938620dc3e98cb28927270c424890f138621244b2858284eb1cec3fc415d938610bc041848b039a0cac42887a30ae209ec37086fd0e0621bc24989c310de242431581cd10a2122c2b887630ec205744b0896514020c6c18c848f0fea081c09e8cb71521057641489c30f46275c415815d119623344038274892720c45a78833106e124a370c9c3085e)))) (q (q (ReplayFast.packedGroup 6 0xa4e009800d07c20a4a6d2c46109160ea422b4bd5972e2f5458b86f895ab36944e04a519382369416149b795aa338235dc9bf00a210744db45fd8c5629421b7c86f0bf90cf646586ba83af25dc0eb433992b6249212ac33d067206ea124c46704920dbc12a4dad855a122c1fb469b876a1a6a528c56714a136ae12385929b5301f42c84da780e616225bdc98512ee13e2324c6e30c921bca0d3ca13034d258e1d48d80866727ac5bd40939b921dac4b1408b8126022c19945578276155a6d2c37f1ae900d601a80dc952b21e4309410982122a526d1c03b07fe0dd415680c69b4324345d34695901a1a5265ec10101fa32f26cfc5e308c22c3a0bbc177137d1bce37186f313a12bce39c8af29a0334041364d5f9abe358a3ebc871060d0c5e4e083170fad10461d884109b3b0dc44eb4d9b8e821d0c58b8d088c770d1431d45c38a8221642e14d8582a636122fdc6e70a5225a42fd4d99839e1b5a625c483090e273a1bdcacd18950cee4e0807906760dec19949b7937e054c4db4651931e1d1468484fd0ca1286e3d18a1a9b2f2fb45ce4bc192a22b161ba89d68d0f1a1c4e14ab190e22b12353c2e505ad0f8e5e0816502ce0f8a350cab1138506664e1860503321a9c35086ad0d111cb6396871d15e536561338d589b27307c28a86229677043459d488184ee22020a1c1430361167e294859e875718c443782b316d9009e1d5802709612cee0878b3a9b23178c513832c879b0f1c1e644f189e227444aa895294bb1fcc52e4b3d923e1d6447f44bf921212fa2dfc5bb0b7e150c68a4b1f85620a9447c4177828e06d44f7415f919e234459e4149822613ac0af8782817714dc2de81770ff5019e01d8407017501060a9804112fe2c7c03381489b1f00e40dc818e94cf299c4e24d8d84f2336a6c2cd85137d28fe3798a3e9b1704fc3c54d8990e22ee26c3c31504ce2c726c2c41d034d02ee05d88769b070f846704d81938a11cc27c4c6d98da2712306c14d104517d630685f49aff2b9c2b64d7d90b222c265ec2671aa902864e08a4d00f632f40504d7b8a6e1fca6bcc40712121fa216dc2f305b51926356864890ef101c43b4d75938201f42308ce09ae7241c379883d12ae1a125a7c9c50ce22b1252dc9c50ce62d3a426c5cb109a16f2343c68714b61a2a326c6070c9929f64df89ef0f5e019404782168d9f1b3c53e42b38c620aca6b6c217085632f26b4c20d042a019c3d74d67836a0cd26b0c27913d121764be8703123a2172695cd2b1389357e6628d649ab3162c66f4d55923e300235ac7bf0d6915b628d856c9aa726fc6404d5184f61a1a6a6c76304c9152e315854a82bf057c2dd815903d1350613d89c30fe621c435c4d3f9942282269ec3ff036a114a5bdcdcf0eda2dea16dc27905b534d619d81ba92c7373c4b1481190b22042508c9c310de28424f7c9bf035e27bc0d84557839a155a181c54113060c0a698c91f0b1623ea697c1e50e6a2bca696c1cf0cca0b2a695c8791a552a8648f8bb88007199c001826c82932a840a481e69a57256c226402f857a00ba694c3b5091d349e1ff803b018d3336187848b198d15d648f839288031edc427875b0aea10044184b319a8635743a78a710ed633345984ce780ca0842200c6330801337e4418901923e23d2200c5750eb631fc15687290e76213c441891f1202100465fc4ed19531e043c6826505f6339a63fc10101fa1c5e441891f0e2d0f361e681a694cf25dc5478a670cf931ee6398d6c93271d5c63d4925938a31fc2284257924a095a430c4ef13251e3e0838103027a1e3c4e1425790c2095a5fcc03f08dd008e22980230a8d2fde4e284bd0bbd1e260b487888ba7048c08c85d282eb05dc0ba85b8942f05e43f944c78a86131a14ec29d17ee30d44c88bd1142e2fe25b6c66119510c963738cbe86470c9419149e393c626fa2b4c2a30ad1239647289be87eb0fd41094a758f4629d254ec66d153928161d48a0496d3099c5b642d185a22da248ac0ff122902de37380b697030b445c04965910625922fdc1250bf51f9608287e4997702bc60b4c4582023112648cc911371328e07e8cde964b2c944df41c583a60712645ccbb137d320615283fa98ab0ffc65143838706322a5e6cc8113892e161568bcc955f2e144e24a7b98aa27124afc3ff155d22e63d3895e8d030ec40ea898689f3271427c844a889b27143408a7b089901ce18b807285730ae445c4c4d8f523132692c7a90f2109b61368d62951f2a3c4e24d2389160ab463845458202041c4e289770a890706010801d038134763328d198dce1b623cfc03b0f3d345e01d818a9a2b1c1437f820c9a1f26e460387cb03c132462e48c909a1b15c43f54d078bc6256c51389c89a070e846b58d6d0c7e34ec3844ce199c2270204cc871151d025e04c8096927f073c23a893f08950a2e4c1828a9a03082c3334adb92ae2b6a67fc277053133ee0ae89b88d831b044e24aa1835e01045504bef9212135a191c27b06462fbc2c14b419bb6383c5a04cf98ba21ada67bc9c310f233224b1c9c31b6e258a67ac12319d533be13d832c843b08740da816283ef087c0fb4a05891611cc502426d9aca0d0c1364ced89120e2c1b249639b7a258a675c5d103d214dc2df4cbf8dda02dc65f4ce7807e0b5a672c2770cb126764e08279133a338e067872692c7) (q (ReplayFast.packedGroup 6 0x27ca72cc889109e1d643828cb9123e1cec65e83cd0b3e362c4fe8905130a133a72bce1f099d395649d89c09ca7270c2b387bb1972393a643c36d0546321a728c07f17f112be318812b13fa16cc2d7856d095e099a724ccf11c59295e276883291db122c0b486e7138639244e082ad061e0db452b88ed0da604ac31888e71c821c14277865307fe1694275873b1c9a393e23084549c9b0f943e381ab16f208242918e4b9c7e191a049ca8d1a8627ac6ab8a55012539264e1855b0dce1b4c0958e478c6238f2722c5e715312f862f38be098cf319c5ff4be9830219ea482c90517d105860b08a1699cf1fcc7114137826e339a2dac5b516b5390e0b586d89c83256c4d44e3f80762fe271ec993106538ee2b586d29c73054c20e81a69c6f05ac0b48cde96d72dac3884e2d9c0638b26d9cc5d1355050e0da814293db1dac4f64b319a762cc22cfc91f144104c609b81310b3d31de3bc8d1319fa31da6d2c6ff17fd339e098846e99a705ac6534cb7815a00b263ec875150913260b484c883e321bc516826711fe22544e641eb83d607c450a4c6782aa2de21ecc3d307b2069a615c2b112012e865d089c493f30ffc1b689f88f77213c3dd4b8991122c341f888f496f30ea45c489c2956b0c3c1b68c7c8cbb30cc28a865c9257145449549ed93da2de254ccc3b1357145457143339ab61d2c6b78a71151a0cca4cbca9914a525f603e8996923b247c6334873811e339a031c1b90092018a33fccf11855167e373859e8b7727141618bcc894f07941338ab4886f270c43986b8851724744be867e833b02bc1ae41018202270a0cdc8590515040625381010e6e09ec0cd871f13820ab4187836d13560ffc48f82d50f0e00940ce84370b12016c4dd419d8002040438f89c1061e26ac156836d04f60ffc16a80250faa27a4245836510b6067439b8db308ae02344c289050fc1129e3ab85ba820f33cc31a41018202073c4278cd30f5a270418787370eaa222c48f8d8b0fe60e4c7118da48203041c08087ad13820414253888b196e2264502857498f70ab41ba8e3695332a6463d4e378916275a19cc5e3067131be1568c6e9c6b05a41ff87e89c670ffc6d6494f938a1ef44a74e31993238ac6cd4bc58ab61b8c5e2499b8156266a717cc790b81334610f8cd09c5b31d47028e2b962e3412714c6071385389e08181050ce62582622cc4518062f9431d4d8d946a0d7a0d3c1a7137d298634880dd0ab617342874599937e0ab448f82b1138621bc53088f512a207d413388ff080e2c344a88c0b05520a64157848f00de0dd412380710fd216640f389931b1a2702712c5e312b6114250bc9851c46285c3fd416182c2388e4c28473118d388624584be9c3f11ac2388946951f1f045474e1b96b6386a70ec4bd151d386e14086c49c3317040de48018a6e200270bc9c112d21aca70acdf912e5384e42c87f89c1b18ec2e04e0b9866145461d8c509c130ac41ba87590d2d381e5e88c789b431c646d04df59b8e37e42bb89731be913c643884f0809b37b40264e059a4230da61ccd211871366e6908c3c946728cc6cd4e039466342a700c98f1b3530ae4c78d0a853b0a746154dff853a30b26fec29d165d37ee61a8c2a9bf330d46164dc7986a2cba6c8c9490d95361e4a486cc9a5f25246144c45868a1b1a389c3450e251cb639681e4981f0a8c35383628d9f196c6c34041808226fa168c2d10d9d052608781488f1f03fc3c74a93960234ba442c2d115251a6e4428dc682db05b434d409981322712558cab1138927564ac8d90922b220c4ea466f8cde24524d2c0ff18891ea64d289c48a671ea429947e58162303a2ddc1010fc903e6277870501f216ea2fac8750be918360e4860c8f9f03fc65147a58f4a1f3a6fbc85113fa20c26f9cce9194137ae3d785469a7f0c344db4add97ca0a745eb8de118ba2b745d38df31a7e37aa6d0c5771b4137d65d38adc9b43368456e4df3985a25ca650cca11be32f9414e4ca1965e32846f7cc2b0aee3174262457b8eba15ea6f6c2630e2537ae6168c29162137a643c84d28af713b42bd4ca1983e31742628de11bce32b4650478987521e226f3cc33165e378e28a87249bc32cbc6168576934b220c4d24dd9853a307c5978c2b0aed375612586d89b9b0abc6e64dd382ca05340d845db96e6176c5b84dcd86e20aa401d83d6981f0c4460741c5802607126e3c757139915ae2b58dc59372156a66ac9bf0e0a055466a4dc385462fea397cd8b0e5d36ee6ba81e0939301f4230856e8b5b225c35845ab944e341c4db81e08adf07444e4456b8ade15ac6dd81e50b5626fc2b883750ade36ec2b581e50b5a02bc1518dc300020ae40f081d10c1916ae39c875710b2134448f85aa9b871104223835c9b7715bc2ad80af1b6a041c5f889c29b6b27042be462f855a12422f0cc4303c916b62d6855a860f12f41834035952e091c09d81e7021600d22d6c0af00e2180a2d5c5ad0b561e0208aca41022a18bc2f04a998e1a2a626d9c46113821c7c4e14639849604f431c8d1682c305843f94cab8c663472556caad1811284e3158caa8d7726fc20e81530d7609740288a129b6309ec1ce47e5820e12f43f2409d84f20ffc04e496392c6271263dcd3b0e1a31ea6c5cd8b0f0136be4e2855b0a9d28be5178b9694d31f044e247bb8eb21eec1878a691061) (ReplayFast.packedGroup 6 0x7c639d891f080e0b7413d869b13861fcc4838903118e25bc3fb892f0a1d07764e1886f17dd04c60988567030f01a45d241319caa33bc27b89c50ace01a4098812b0dce13bc0c389c30dae198c573848b10de2cf448387ad0e6e1d64446848709060d5c1b6816b123e31542b387bb109e27f414581f110621c84463883513d22e7c16a896f007e274410781dd05ce251c2a384591acd077645883050612312c22c808d0d6e17743f041878ace01a437381870cc61b5a0c3c93b19de04ac034813103ca1cdc000853b06da2f946fe862b17a226445eb8df90aee33a44b98c3f02d606f43ac891f18aa13dc4e285670f7630cc70884ef1a76061c15682a3055e379459e8cfd1a9e213c4fe8a931162362c418827b0366077441e84c90d520a6c61d81f118a2388c70084fd18ba2b8c6788e491a0a356c3a7826106160c0418283091ad109866db8d1105a62e5c01c8d4316a1061e1b68759123e315427789c30bd2247c3ac8c550a760db44e2818704f62a4a0c3c9e905aa0b9c17282f505ee151c0da81b7030e0cd456384591592387c1304b519a02332c64145e983ca1cdc000853b0eb2247c42789fd1162362c39085e913d20b541808305061200cc6b4898516a135a64e287d508a2116422e86210ca628d40f3808501160fd2130c62104c1132626485e6927f27144c2893f15820f9468ccac90a8d33be034856714c913de03486650dce13da661c04b1b4d32e63328cb898cf097458d4b5193fa1ff44824641829e19046284b1d9386261445a877f9c4a1a22264c63b12fa2d120a7c5e71c1504c63308631163901a627787050262073c3328c7700d2053c2588173138a0ea42458c6c80d301a409880931326270a049c66114ad01a663b81310b6a1c1427784c902d2194c2768665138a122c1ff82ad123e270c43781bd13820db41878aa70cb6353c70886630cc2073c5f28ded17da0cac57380931aee162c03440938e762c044fe8d8b0f161c8448289e9130a2dec2f6820918cd01a66db855f19fa1cec6f68c5d1bea38545d38ce91c0234ec27e89c118662f9448f8a5910de22c45e885e918f209b42f38749187629c46d98cf11c5a34146ad80691ade024a264c9c118ee1c14277877f0832270c1b68cc30992335443787af118a082427587f283bf077c5a84cc3854a2e6c1ff4c778262198c35f86610b16247c5f4c8f9138528d60f08b07029a35a40d849e18aca15842eb497b8c622fda4b0c2b7050d23b669d8c749093005c00a89510699182e30581e88e072e5c61c45fb8d0e178c67745098532306a098c1311a56270a24bc2ad18550f363b38c7687430e346e1413182621bfa0e1c2a90fb906e615088488263270c47687050e0623b44e18705079a23b409889c3123e0db424b8d7717ca37f42da8ded17da0cac6ff857719d2385461f886f09a606f45e88c790bce382c7008c33187636cc6788e031c621b9c2fd8e11146a1cec2af8de51a9e1c142778d3b1c5a356c3a78db714e234640b58653074233f468280691a86332c6ab8ccf151a37244f58509038606e4257470393820f364c98703079920ce3028be88e07264c4b48529123e21bc37388f917861dd43008423039a0fd41d585430d3112be7298a5280d32e5c6888d1312d62b9418588d11c4611840e6807b00d10e860b5855f1c720e846e489ec892f23b44e1886f0ace1d644278d55167a32f42cf89fd106220d438186fd092e12ba2fdc95b1c7626d4095863109790e863298e3910de358c6b2834300060cfc3d788d1123e25ec0d841318dfe270c1d089c1132634e447681311aee33a4437891f117217ec41983cd82560f32419c5b51bda2f945f6832b1c2a06f42698bd118f2179c70584ef0e0a38e467e8aeb1a9e18fc6fe8dff0aee30fc70084fd0e9230cc61d8e111bca23e43b38d1318ea356c6b78a8d074636dc4f581c314a635ac6ab8d43172e34146d98cf08bf7353c1d089c10c7e34e45f28dfd0b6a37b45f6832b1bfe15dc6748e15187e23b44e181bd10de134c5e88c790bce382c70084fd0e9230cc61d88b91c2204c46bb8de51b6633c47168d5b1ade2a341d18b76879b18c441943a197ca37f42da8ded17da0cac6ff857719d2385461f870511da270c0de83a117a231e42f38e0b1c0230cc61d81310dce13bc437855f0db204ac318816b1b6639043298cf11c0638c41e6891f061e0db438284ef0ef20a8c5ee828d18aa0b94176838b13d20b5c66a81ab04ee00cc6118ac90faa11421e6ccfd1a0a17ec1e68a7a8bf718c46bb8de51c7a37247088ce919e2353c69d8e2d1ab61d3c6db8a7116622ddc5cb8a8d15ca0d0c6b743a18c56134c561887b12c104c64e188ed0ace0e8437d8701062a04c449d8759109e1eec653812b0c62099c2eb89fd15261cd4446836d1062330c13d883d198a1c9a098c567138225a43d188390bf6202409889e09ca709b46b54cd384f20b4a1d0c567138623b42778e551ca6334c3dd8e59186606f42da8be51bda2fb41958e551ca6222447689c309a62f4463c85e7187624ec69d85670f761d6438284ef19a6194c6fe8dff0aee33a470a8c3f1bca353c321877f1c7223fc2038cb918ba36cc7088ba7146633c41b684fd1c5a0a8c5cd8d5b160a079c3a7826d148235bc6db834b16ee0e846b58d571a862e5c31a8bdf168a00ec5b783831cae))) (q (q (ReplayFast.packedGroup 6 0xd064e081bb15921ebc03c834106610f6e22c8620825b21bc4dc83db06ea04b44b484ef09d6291c48f86ef14ae1cec10386610c02310c53985990fb6123c375881990321cec34c8d7b1c45206622580c1056a21dc0f48b1d0a6e384a377c8b902591bae1ba848f158d19361ba85990bf112ee35688fe895b245c481833c87b713ac0968d2507b615c453286fd0b5e217443788510f4634942b88969095a2d84403880b08f21fcc3568605188622b43e886ee87b728b4602433f84ee21da14dc3db190104b609684ea84732424326412d937208e401d89c106fe13bc096891f09da291c25d86eb067e19944ad89770fae1ef43df89a904ce0a6c1038b9319fe2b3a19fc4ef1372270411c812d148e0dfc01d891f09761bac6e48e11067e13bc4dc89c1047204b4523837f0076247c25d86eb0e7621bc4c186ff14ba21bc4dc803b06fe206405dcc7117d602bc05d433f867e26e448f89c110de00ec1bf881985620aa41578c5511fe0f364848d0e867f353c69d89b91be633a462e8b470e2606f45f28bed173a38545d38e0109fa37944e0837f0076247c25d8cfd1aee157c2778c710fb636dc5ad88b1030f1d9c1e68d131662061c5cb8d631aca341419f881919e22e54362828a916326e44e0837f0076247c4378c5511fe0fbe16a890907dd1bae187886f00760dfc1ce82ad16a2337413d827709262b1c27ccb7b198e04cc2de813d026a160c30c88df116112ee3bc8bdd0546097e62a86a6825b0c3c437837f09de1ba412f8b7b1b0234b42b587d70f7a1efc13389010f8630ac09683d917d639040e18c9488af0a6403742398472115c48f84ed0eb228844fe886f10a2247c4e0873b1912241222bc4ef196a0ffc4dc803b13820dfc1ce8b5107df09dc68743db82d20fbc1f28d271bd508e64e086e910de08e459e433993820c3c4dc837f082201f46ba89b90532180a12fc3af07622b1a11cc75909de0f6c37489b902a611cc20383831206241c01d857109da0c3c19c8239061e054c53f8407137200ec2b8837f075e0ec42cc886d0fb621dc06383e303c209ec12581f500de2a4c3d786611c8626c211cc4f9192e115c3db89330dbe116425d823912461edc1878339126625d401d85710e0a343412f86ea9247247c0d38bb70836102c0b58bbc8dd71b7437546e98826284a1edc4731746258c58c425f861e0ce42b887050dba097c01d86651266343436f896d0dd20f6c4e882391592248c1d8886d15b9284e1d48b7c92c7284c4b14cbb8cb632ea641c63b0bcd170670385c097df247c50e46e588d6115a326c6e50c5619325d1c88910f213e25bec1691c652d4615e87da95bb2f1c3d84ac78b32275a185c567061509ae2ad830b0cc209ac560c9c314af264c52b426b84d604ac4f6c4730cca251e4e0893f861e133a135c55b0615089e113826a926f2f546a147f19b92157c6a78ded1b8e37e42bb84c50e8a13f43a48a710ed634bc5888ba715d631d46ad8d6f151a27ac6e78ddd126e18f46ed8dcb1b7a294c6b58d571a862e5c6828cf117ca2e0236ec16b14c919465668588851730cc722412b8256156a130c857051504ae37380690256270413086d70c1719843e78e3d138516f639d891f118e065c14a44f7837a179a264c139026509863738069025627043bc89c310de309436b8092829f37b470a814f0379061e70a8df5174e1942095c6e70256198c2b080690dad04c6059860a8257156c0c3855b00d21b9c09889c50cca1b74095897a826301a437382610daa04ac31882670a76162c27586e700d21b543158add19d231745e8899117ae37e44b98ba71c0205ac48f8c55037a122c47f86d70cca38440008be51bca121c2418d990e76353c61981311aee372427789c31b6e157c4468993120e34ec27e84c91a76379439d830f06da35dc674825d159a194c27b8acd04ba0db41518b0517360e840f380b10412339c51a44f799fa2bac2de88d10cce25ac3a48c7514e213da2dece23118a055421281b1146a09e412a872689932d6c523885d18f222942f387f31876231c6d9896f1c9224bc6ad85bd0e9e1fc45388d6513d9098639d891f061e0db4098806909de098418581cf0cca19842c584c9055a348c55389c31b161e2c452886f09da217435bc7f315ce231c71188c502d22dec5608e2502aa0f9422c845d034e151c12f81bb060a27a40f88d50899313ac48f830b138621bc0e7873b00d217a448f830b0cc2162c4e1886f18ba23fc6db8de50cca38440e7826119fa1cec187813118e2097415486b7026231c4154825d123e0c2c33089c310de19940e7873b061e13bc1c483910fee247c39d858b04c2216c3c5825d06da01a427787f30412148c468891f10de23fc48384070dce2994145816b0946194c71f861905a609e426447f79c46231422881551592109458381b08d6f0da457486590bba242409886a99aee234446786670d522f444c88b45188a37e40b28dc7037a21bc2af8d4f19d237242778be5028618ec4b585e7051e34ec6128a568bd3291c45287f30bbb322446344f79ab62df2264cd7903cd0c2e0348ba286032b240dd846b08a10a6e4bb87d70f7a1c5a130c73b123e0c3c1b6813100d21b9c27787790efa0a8c5ee8c71051a1b5c1c582e514922cec0e786650cc213b442e81e50a7607c447f820f93861fcc4638169127d) (ReplayFast.packedGroup 6 0x247c62e81bd0c262834318853d02362e0414583390ba6260c556850682370184017875d10de184c31884b71c2202544e081210dde0c3c26980ad01560dd408d8483090e091c4be81cd08c201f458f879f0272080c13c8a070806243a08dccfd005e33a46788d051a761bbc62e81bd168e0254053886f09a62f445178ba7116237cc70084fd17ca01846db8b5b0eb235dc2af8de5026630cc4918b310672372204ac02f007637cc03087570eba2b9c3ac8d7706ea247c1588c5d168e21bc0de8de509a62f446228db512d218fc45c8e111a4a28bc71e8267172628345d38be51baa09ec203863b07c634e46a78db710de157c3008a7305661ae414588bb0269018601780610f4a3494133891f11f1018637789c106e2025412f803b054601841ac812d123e1cec5768c5515ad018604a89c106e200bc37782b904be00ec15182db10de2c642b8811b080e019c58282d707c609ec13b824b048a094412987d51c3e01840f3891f144223e40b5863302ee27f43f589cd15cd046e017886f04be2cf205acbd1168e2f7c08d814701690c265868b0711ee09dc033425f805e0254151803b0dde27041878371123e048412a8c5506ca0dcc16b848705d20b9c17a81910a8d095648f825e83af27046e182ed04a906460eb89c0812b00bc42e89c106e20e1c377886f0f9e247c39d8ab711fe1e1c62a803b025a241c090859f012a15c46fb89fd06ae071c5af82d704f61c84413875315ce1b7a04ac02f0dde247c55b812d0f9e167c25b8c55007621bc47f8909138204845b7848709061cec3c3830f06e236d40568355069e21dc06382d704ee0c1418487d50af20d04625819108d6116404a844e896f1994720438790de240c48b88fe81b31c146d2406190e6227406c806104210d9e30982e5080e0b5a14dc0550b320b5a141c4fd0e9509ae653856d04cd095601d89c1061e0dc460d8c0f090e101c12a8b0d0c2509564e0830f06e2306c6e18483070e0bbc2a381d786822b2412a419d8cb62eb401d837117a61c6c6ea82071b9a0f8a099c0a7015e32ec40886e7115900be017848b0ddd00be099802f05720adc1ce837507fe00ec06086ef02eb0b5c1da85890faa123c14c806f06ce0b8c14d402f8dde00bc4b4813311120ecc1da83a914fe36c44ed817502660ea453f891c82eb0ab439d885906ea00ec1ff8ac701370b5c48f87ab0f0620043ce870e805f1bbc04d8419056e27041b88133005e04b41d983b5061e142414c836106ce067465c8387071605a415c880f0b121f54180806f0506150c2db87051a4e278a04dc2ad02d21cec017885913820e7401d83ff135e337448f8a7f0f06209c3ce817513821cec4d78a7f005e216448f8781073a09dc09983b5061e31ec65a86c5013505d64e2895b1a8214dc0ba84b6833b15c40ce4133826625a46408db1135e29fc0eac7cf123e38f455b860111be1a82099c2ad06ea27041ce803b135e320413d827719ba29fc377804b90de247448f873b10b20c3c66689db116e1e0c4eb80ab015a18640ea8132805f1bbc0eb8db1005e25a41ce8375055a00ec1ff89af04d60b5c53f873b009621bc48f88590f062d543c0879d0992124c4ed87a31052149a264c4c90eb219320ebc9c10ad229fc0eb80a7156a247469141d7938a075c3e08cb918dd26be37486ee8ad31bbc4e08a0484d70ae464083b50ad104b6135812c90eb213c39a878c8f371c1453242f385e6272a34ec1530d391d6e0d8891f198117ee03989ae80833614020804f0fa9145e1bf82a105b61f5402041df8bf61a2204dc57100761cec42782b10eb62c040ef89c719ba247c43789fd0a2e14f44b3827b16aa1e0c41d809a83bf15c439d884f05622c0466e891f10de14f43c18a230f361e5c0ef46c590ea00ec0b4873b19ba247c60a87831a7a1862025c04b198613243624b25957a340258fc9c106fe0f3c6dd44c983aa13220efc6fd0eca077c4634b1d85462f222e1c4eb0b8e170a57ac36d1ac10f6e18287e106122ffc1ed808c830b06146694049883a01245928e390e0a1b7256ec73b123e21bc509875915ea32f462a82fb13fa27cc4f4803f0e4235fc5b44ab39a4a264c1338cd70eba23e254cc1530552302c4c081650762261a4fbc9c50fca11845d046298c5227da53fc12b115926c627784b091031ebc38289e2901f0ff41c142538cb61bfc12946c580e60dfc21f888103c1009e02f802689ef1c4c5f6832b0d8a13dc54c46098c122bf2391c9c312d22bfc3f9880e86671c8c2f741359b920cca099c1e10b1204d40994225844a0eea1b9c37309060d92068c3bb007621bc0f387af00c6278c4d8891f17b6034458f82d6828705940a14a5190de134a199ca33116213f41994121937200ec1ba886f123e05ac0b3816511f2184c61587570eba21dc5738dd507ad02d61238b7316e20484520811b0afe1ebc09d80b502c5248e5a389b912c62e5c4918bde945f26446228df916222f946414a2d95fa2d6c7174a138cc218c465349b1964a2acc6c740638776018c0f3452f8b8a14bc2dc4975906a154a4b1ccf31a0a28ba499cabd16c50f5e4dc837504ee0f5a491c125172a2486010801f15c9049609181251761240600c801b15c9075e4e2887103ad22c66748e48915b04b4377c9c50cca34aa12ac25512411bae4e081d1079e2942096c1cd0259)) (q (ReplayFast.packedGroup 6 0x170e33686ff0da20f5e319897a86932d8c1eb83488b6f1bb43158a3a8b57073c0e685de862f0c5c0f04571871a2c722b4cdfb04d514f629f807e89ff0e3432c84fe86932d144dc8b5b069114be5a28e1b1371149e5a481e88a2f150c1fa4503974e22c44d544e38a2a3142268c9631a85132628e86b486c719ac2c542e185c20d8a21bcddd086d0d261408348867336fc19c415982b211ba25bcce9069112ce2af830a86fb0df468044a7855a2faa227cdff12e510e66ee8dbd1b9610de1858b40883f27143db888314cd0ff607582cc86a72c0c6f2835287c7221c606422b9bca18b2112c22b04490c0e3da830286c718f41b142e18abe340417043db9b6e24421b1c24906c50f5e0e08ae486fb24cc384402f805e270a1b9c70110d1066e39d819a86cf09141664363848a0ca2026c1bd00990d4e1288ddd06a60ca21aac859122613421a9c62d04890c266de8308869f33a470043419ad60df219dc4fb0ed90ce627d8dd0861727ac3b6430993d63742182cd5d1ae10b6e6ad874c8557371c392426b9b8e15da12fcdfd0aed095638c857684a7383c3bd40eb9c1e03aa128ce110ef509267088502848b3844075407f80fe0b22113c86f0c91010620e80408407178c4ac85aa83af27bc3ad4049809226fa0e1caf303c906de29d84a6833b00345e3418f8ace1eea0c2c2ab13f105b670e89c4826b004c4cd4133951e2712050ca5f14960282096c75510e904864be89c0823738e44df407980f20d4a08bc5650c5103ee18681c281a301e46c840cb87fa092205fc1d102d902d6081866e812b1d744d24079988a34ba033c1b7048a096408b822680c7216434c40618dfe156c2e1402f805e018c030891f1565018e030806700c61d843b18ae704d5018e03380b511ba18cc318862b02d601e44e083710562018404a80c905b6032c05f80c50dde0c3c498855b0dce21bc3bc87770eae162c2978ae70a7a1fac2dc81770b8e018c3f9868703be09ec09e89e9065a0cec50a82e51592121c1b240b580ce018404a86e710ce2f3a04ac02f0dde01e408d406780ce00bc030809500f221bc58c89c106e21bbc055830901960a8c01d89c1061e0dc448f825518aa0d941b982d7031e121c05a4095812a019a05ac2f50321019e0178061142601e415189c106e221bc56e8b3d197a0c2c03389fd0169025603c82a300761bbc4e0830f06e2095458e4079805e1bbc4e0830f06e20184373886f123e1cec0688095014e02bc06287cf10b201e43ab8ae719ae1b5c46e826718ee14f4297878310761fcc34381df0366181467540d1805e00ec48f80610dce21bc377891d0ace1d6465e812d18ee31542cf89fd06ae1b5c5af80b58e422b9a04ac02f10de1cec48f86ef13820c3c1b880610dce01e415887570eba2b3c42c836315ce120c243855b19ae1b5c31888dd04ce1c1463b84b70a7a1e0c04a8e4313820c3c1b88acd01f60e24329819113ee06c46e981550bf623144f488d10c310256297883b0fe61a1c13d897c80f300bc437803b0e76247c37789c1061e0dc403086e711fe31542cf88f9120e05ac31984b710ba156c55b878710b213bc095812d18ee120c2438d99193e1b5c573800100f2054c239885900761cec4e0830f06e2166404a8c0b055e0aa4158836d08e6054c12e843915322ffc32981b1083e28d42f68183030902561d88681114a0a44259813d0bc610dc13d83db05a501e643b82d700f20db4239815304ba2b3421c8bff0ca6107c51a85ed1ac101e613d8305104e229414886b90322178c27184b280c3018404a82b900f225a41ba803b10ba349405a890712062374033827b01a220bc3b087631522299457382070dfa375416783d710550346030809500f202d41ba82b10076101c16b88dd1a4a03440578a650eae1d742c582e905ce2b9c66a887c81a3018401780b511ba101c04a803b06ea0ac443786ef06ce363460740b5805e018403c8d25123e1d5c3ae8a0c809b01345ce4079812a0ae403082b10dde27041b880b5080e242401d88dd00ce031c16b82770faa048405580af05322c1c532814d16de1c1437f817714fa034403c8bff0d26094470f40b593820dc469d809505720184158802f0dde31745a3871310de157c0de8de517ca2fb45ce81211bf2029c05580af16b633a46f9803b0c8636dc16d8133186625cc5d38e0109fa06745e8863b051633c472480b50c6a2e5c48f87590ef21ddc3ab875d0c26350c6bb8a0d0c6214f425b85b71c221c146678dc9083a04d205ac03b037a02d40b28b1e833b00bc528413580760a845838516826702540308121014e02bc3bc8810824301843ac8095005e1bbc08dc86f03ad0256030802f18ba2d1c43781bd19fa247c3ac87570eba33a46bb8ae70076025405380ad015e2d6c6db885d09a61b7c5e88bd7023625a431f88b91a4a38f4708826717262834103860114e6375413d890712060f5c3a986b91a722ecc2ed88bb0fe1046e030802f0eae1d745738095014e1bbc43784d317ae2f4405786df10ba0ac46db8b5b015a00ec3ac8d7719d20dd467e8c5d168e06f44e08d3b0242046c20389071206237443b819d1abe219c6ea87c304f609dc1eb863910ca1f54103814d0ea629045ff84b7176611cc70887f0823700bc43784d317a22d1c04a80a70dde2f9431d80610eae1d745eb885916b6) (ReplayFast.packedGroup 6 0x45e48f89b917d21d5c66b40b1802602c41bd40d993722f4c06c87a1137e01444dc86e7028a18cc2b283330daa1c145a28713055631744e08ce9098a22e431f8d391aee270c6db855f037a2f9408d883b1b9238545d38e01049e31745a28713107638545d389b91c920a2c31d811717a1093e1418a710ed60944166824510562c0c5468c1281b326e437381450c66159419986d50906121c5a28c5d0f420a8c6bb8b5b050226fc5f283ab17ca26fc4dc86e70aca18cc5a6824f06ee353c69c89c10c7e2d1438982ab19d213144dc8281009a38545d38e011c920a0c6db8a71138625a42af87050c8622e446a8a8d06160944166824510562c0c1848dc914aa11cc0a98d5701b2051c5c589e9020e09ec50883f2849f270427b8a79049d172e07e80ff123e1cec2c58cbe866727040a289b90aca18cc07e80ff0f420a8c19987ab14f2093c1bb836510b6247c39d858b0f990cce0a289b90aca18cc07e80ff0f420a8c27b8377123e1cec2c588590f99093e4e089c312d221bc42e8199937214a4373865716961abc64883330ba2172c39187f30332093c35647cd89da315465444f7938621bc42e84ad9372270429486e70cae2d2c3578c910b0e172c391880b0d590aae6198515055505164dc89c3138225a40a280638a521b9c4df825d095a18c43308c7d0c0205540e6842300c512b625689c313262702256c1e5138234921f9cc3317a206f45ef43ab986613da0a2c9b90ab6270429486e7138625a40a286310cc231f430086d702af05540e684230e0a018e1d582170a86018a0a2c9c1138625a4692853b1372156c42e81378a521b9c20781e510120fcc38f884113b6385c2e8847908de04dc0a28157149e12b43e647a18e76247c4e089b90a521b9c2ad87cf1a4a21640ac89c30bc314ec39d891f13721b9c4c981e515ce1b5c0b0c1cd0e0a26e429486e712d218041d581610cf5056609b878302ae05621f9c9b90ab6270429486e712d21e842f083f2866727044b4833290d3060c095422b874608aa433cce9123120de1a0830b0612219a112cdc906a5051e1dd8147044a085211dca7705de0bb411d477f9386388c3bf44b394e22a3441b4463938636dc2af886886730ce44e18db70abe12cc23146099716134468981250c11220e2de872e90ff1c0c16d877114e234ec3b5863f10f50ff64e18db70abe0c2c18483fc88c720ac38a846290fb041c49b4875938621bc391483d94aa0b34184883c8fd718fc3f5483796060c2c1fe44d199fa13421fec25310560ff21f9c9b907e62cca1a9c9c31b6e157c1a947718e062e2c41383050ee11d4e6bb8bf51769081669d8b8a80b311840e684730ea6016410281c4866b18ac41b41eb9382118466d833503d5075e4b381d68ea70a8c5d08b070ea513d62bf82ff161112e643c84b9178a2742231c4631bb613d4166463d9bb618f2413cd4f104d0d4e3b583528ee329c4546886887b7235443a422b976a1dc412882cd048a0f6c115487b91aa094443aca8d10ae0b32434cb030616219e124882b06cd215e581883d9056091214fc88518ae33cc14f45c38b86271209ac00d026920ee3898c85137d20be4df8ded190908ae6ef822a8c7b377c31e42499bba0922415cddd04551c566de8714905333cc70144f59bca13d2128cde504a1094e6f2825288c7379423142db99320b6a413cd9b05b5203e27e82da900f32643a447f199321d2a3f5cd9b0e951f0e2f38b108f832f5461c47bb97aa35123dccb971a891a4e34989c0808301044df47b586ea2b1a350c6a11389053e026814e836f290c0db46298c5227123d9ce19137d0676007819c82670c3c099473580222122342c379069d191e5d38da1069d14f61c68bdc897325544b68952888733440f34433888610cc336876d0a7a33820ebc83d120e1a120c1c69d0d41045e245862b1586134c43d8bc31312198c5738a650b1601a408b41438eb226fc427869d159a1ec435d815304ba073c3318ae70bae000439a84b911fe26040eb84ef080e261c0a181830c8d16de20189ce862f16dc4f084d280ff18cc31889b90ace01fc2eb81e51526000413d831680ff07d429f87b90cd6078403f8ce08f4327044b48b3485c33774170479f875232023bdc9c1137220e43d1856716962cda293c52713811dde376855b0af6290c60b476d8f4e21e44ac89dc8bcb201c425883f0bc91d8e57a81e68ec309b45fa44c993261322349c07503961a4a3adc9c50f7a21fc33a428984ee0a22026c04d137d1d5671a81e68ea700cc544437390ae0dca3a6c7050ab63662392c60f13061ac6468891f10de1ac236fc9bf17ca1b7a38dc55b0fd51c664ad85db13511c065a289b916b60a046c346e597ca18e64df86388dbf06f4706464b938a192c33e421d828e0872325ca810c950a261868288846f248411b46d1957a199a362c8830b791ad622c86e48d431ec46c0430597e60c1210ec13b04391a4e0fd833119620cb21becc9306fa3232021c86f123e010a340c8d111d5186e058861a8cdf2144452405983f60164108464d8eba32a21b1c66906c519262ad8c168c7314bc70c462d9372156c3768b58846f240411b8a6e8c5319cc3df867c8a6b156c29a45fb8b8e2eba29ac6ff0a69176e33886310da5153e2a787a10cda1bfc3d98a148ba7240459244c98ab618cc13384c30991))))) (q (q (q (ReplayFast.packedGroup 6 0x11435885bd02aa10443d883d901f6260213eca5504fa0e8c19c8cfd16d509f6187836d0ae20a8c29e83bb088227a43068ce4826307341594117937e010413e89c5183e30cc5a28bd1188a22a428a870117fa33a43898dfb12e631440988d3b1c9219fc4dc828116b615a41bc8e01037a35dc4e18be50c46041c43e8827060a2a341d183fd132e317408b427d8082307c6198b4517a2311445485150e022ff467487131bf625cc62881311a76392433f89b905022d6c2b483791c0235dc4e1855f0676247c02081cd03d61184668830f183e30cc5a28bd1188a22a428a870117fa33a43898dfb12e631440988d3b1c9219fc4df89b90ab60a045ad856906f238040de836d1aee270c43782570e76317457e8be51796041c43e8997104e0c1454683a31a9e1c2419c87111ac6359440f881d102a2b8413e8cfd05460dec3188633097a0d543ab89cd111e23fc1c38c5513760b54483892f0de639421bdc85904ae247c4dc855b1386337c4af85cb044e1d5c26186d28677317457e810710fa209c1828a8d0746038c5e58996826301046748515168a1c4c60f8dfb12e630cc5e88c45115231443808bfd0cfe26e41408b5b0ad20de47008d771386157c31f81311a9e317457e81070f821fac46a8a8d0746038c199ca551aae2f2c3dd41eb93820c540f5422b951a08aa18ac93b13710b465f2852e83d733a40f58d39138218fc62e8b450e26010460f8dfb12e615a461f8c330a2a09847008d77138621bc2af84d317a231144548ae31c920a0c6a788d5151a0e8c0718a551aae0b4443e42fb968a0be65f2883a85a3317428a8c33183e2d1413542b389c208744698e2284d71b7c57e42699aee2a341d180ec84c331745d341eb938205164e187a70287229c33986710f0a3562098c9c3114e19cc33889b909923562096cd7715d631d446a8a8d07462e3c071c33b04a20b34071411799d22f2c6f48bd081db0cec128832901c709144158db7061101260868cf48083270c07689bf009201044dc865b10de0c541598a9101c6159c151836d194e2e94319826700d2070c13d89e905f6247c096404181da26fc071886f009226e448f8759109e1cec65e859f06da27f415180410d7604ac3c682fb13d209ec39081c31afd010607680e300921d642cf89b906da21bc59e8407197a0a8c65a89fd1aaa2c3449d841f031e010433186bf15ce1cb458d8721041607ac16e404181da038c02487590b3e26e41b6886f167a101c65e82a317363554586873b123e26fc20f86e70ada1c6c0e18c9d04f6000416e804105f604ac57640ed937e21bc02489b90dce247448f8759109e1cec59e8cbd00d2167c6c589fd01da196c36787250b621cac44d889f026103b6024841f137221bc65e89bf123a04ac0768acd1aaa2c34071856706da01a448f86e719721a7412e8d9902a611cc35086d717fe0d5c0a140ed93722f4c02489b90dce159c6748cfd168a2f9441d8cb517a218ec3898df9137e06f43e18b5b050201e43208aeb04d61a1448e80690eb2213c4378cbd0b3e27f4130893b1a7635545868b3d080e038c1b6891f0e76362c5f3841f031e36dc0eb855f197230cc28a8b7f05a22464724882718ba1b5c57e86090cc62b9c182872d0e420d2c58d8269041634040f58d1116c61c346a7837d0e1220da071c04901b326e472a404980921bbc4e1404993722f4c4dc855b137e01240a2825d01b20e8402880ed01c6093c08b82a3138621bc241848701b207341fa857f05fe2bd2127c2f900722efa024cc5d168a1c4c5ad89b90502013470a8ba717ca26fc1d583330c560fcc4148df51466051432186e71386093c2af8db701b235dc67481070e060dec69d882717161dc45388305151a0c2c12882cd048a20ac1848dc91aee012453d8761077a08721bdc6331c8d0cce4dc86e7138621bc48f837a828b353c4dc86e7138621bc48f837b0c6633f46748b4514a22f446228c5d137e06f406c814517ca18ec1458919159a1c4c70a8ba715d60aac342873b049e157c6db8d77066634ec29489691326099c573853307b6372443f883317610f6e56689f6866733f457588b106650dee3698bcf11e90cce6bb8cfd1232209c53889f71b921dc43b58901157a094468083da828b33f44e18ce918ba2d14389811714a22f446228e15174e2bac1558685137e06f44dc86e7049e157c6db8c3301b20c3c1b68d7716b60a9c140814505162f9469d891917be22c449b8827060a29c4546830b04a20b34122882b16060c246e4899702a611cc5b18a31146e29ec66c83bd189608744d68ae4849f19942b5824f0c661b4a08bc9c301b2045c29e8d4f061e27d41c582a3051a37144df8d7705de0bb448f8ce916b636dc0de8c5d168a1c4c4dc8281009a37d470a8ba71c020ccc437855f0c8630cc37384bf17ca2f441f982d11052041c43f8dc902361c143a686dd1a322492199c9b90dce32ac12741179386036408b8c7118160abc158891f137e26e4373833312ee15ac2ed8c7f097a1f5a199c869156d045e4e189bf19fa31745a2871316b626e4140804d1c2a2e9c5f283ab191e0aac34287cf0ab603641878d770dce33a448c81451a76381441381170c560fcc2688305151a09cc12783531b9211cc26741178f9e045a127c6650e31051642c87cf1372156c39d891f0dce14a469281590bc1) (q (ReplayFast.packedGroup 6 0x26fc02286ff1372156c4e1886f123e20440218143083a2c34430414391ea0d8c2b140ef9aee01440e08021003a011402089c310de157c5a28713183e37ec67e89bf123e33a4077822718e2317424384831c420bec5e8890d17ca1ebc09d8ba70c8e18ec57580d91232050c0db8d3b02d637246308bef02aa234c0b18233046e36dc3b8416b937e0f6a0a1c9c300a201144df811501de089c63884450ad601144bc8041137e2b34187836d08c201442088143088215ac0288021003a006c02289c300021f741e981ad02d6051c3df84328287078432c81f50c3601d45fd8543013e216c54d8267147904565f788d3043903be0a18051041626e40228535176233f402089c319d22d143898c1f0ad237ec1408b5b009a243461f87450ab626fc6bb81c10042007400d855f17a21ebc09d82a701a2317406c84e3191e246438188270a9e353c31b80611a7634040f5407f960e2852028c051008a270c03f8682816b01ec62f8ce1058501fe0db80ef137e02d402080451b3e014402c89c310de26e448f8759031e355462a8acd06da2c145cd807f03ce074462f40ef808a260c02889c310de247c3ac8cbd0b3e213c392873b13fa1cba06ccbe1135502d606c8051808a270c4dc83170082016405a89c5044e09f44df81b91b9206f402883a10c862d143898c1f1bf62f44622890d18ba2e9c6d08045130635dc4e1886f0abe26e448f8725036e04545f28ce91a7618ec7008db717c236cc33f8c610ee205540838c5904b60184077824f0a0e069c10482e70ec506e6187836d082206e213ecb450e26010460f8dfb17a2311448680b518ba2e9c6bb80451386157c67e89bf0c8e1c940db81bd000625ac5f28ce91a7618ec5758db717c236cc63a87f114e224645c58305151a0c2c6a782511aae20f2113c9c1036f011431b4147923e260c43788fd11ea1d742c58147036d081637d86e30dad02d60228979138621bc48f82050f7e1ef41338d95152a051c05a4205808a066a0a3c6110b5901660a1814700b1052e3e7899303c9051e0a5814683d722c446a8a8d07462e2c6ab8a5501c5052e02285411306270c43789b9123e1c9439d88590ff61bfc2ad885d10222a7c591884d0ef2172440b84ba828f216439d804513861c9448f89bf0a82260c43789b90c6e066c3fd89c1062611841b686ff0ab621744088061153e2c8c426815f0a92172400281a1102e06fc19787270f0e1ab4345807b00ea09dc0cf813d0f5e2c1c5dd8648828b2c346bc414393862424022886f137218ac2828777020b041469841318ab6326a02cc9c5008a15044e189b90dfe156c42e87a9161e19b442687bf0f7a25541eb8227153901160228041028627140e681eb08c233444df805904ba270c437891f0eb2213c6aa8b3d0e760c3c18a8cbd0b3e31545868d79026227f41b681e7159a26744fb82a306ae32244414143808a1edc2d58977137e016412e81eb138621bc48f8759109e2cf471b873b098e0db42038d79028603ec1fa830f0ffe15fc44182a3133901660228059138621bc52d8b4f152203ea02cc045138632d45e88205137201140208ce90a2a2d143898c1f1bf625cc6198b5b050201344548c5105a21ecc5fe867f0ad20de470081450c8607ac4df8c5d15fa041c3818db700b237245e587b9060a051c4dc804119d214545a28713183e37ec4b98c3316b60a0402688a918a20b443d98bfd0cfe05143218c5d15fa041c3818bd11796353c0a5414788c6209c1a5405998420a8c23081cd19a22f342398a7b05421074243835906a20ef41e58059043a051c57a82f0840b01044df8145054607ac23081cd19a201144dc87b706da270c6b9886f10ba247c3ac8d55167a32f42cf8e37111a144462a8d79106a2e6c0f384b9041619cc35f872d1635076e46a83050c7e08120a5c7b9060a355c681414599fa010428a8b450e26307c6fd897318662d6c4dc8281009a22a462880450dca2ff46478be5123a13ac3ac891f0ad21a140f58461039a26fc4e1886f0abe32d418a88ff176e2f4469d8ce9080e2c340de8cd11c9224643f48d9318ba0d244138d01126e1c341828c930746051402089c3008a215465a831503d60c3c1b68461137e247c5db8b0d10de1d6447f84070fd21a4c4dc855d0f9e167c6fb883513fa0734668890710ba0e1c6be84b90d7e130c33782910e421f842ba89e9082225420a2c0e3068231ca022c045022f270c5284045937e010402289c5022e2b340f587e504ba0db44e1886f123e11dc4bb862901f60ac43ae87570b1628342618207032a101c2268cc903c226744498ce104ee15d42f58145011a076c3d7814b077a0f0c3ee41458afe054c66881e7042a0f0410e40fb938a21bc4bb8629123e167c47f8c7f0e2e12f40b6889b1399011602089bf03d6045c0228d4f0fca2b342308ba11b9233a428a8b450e26307c6fd897318662f4462288a918a23174571867f039a334412e856906f238046bb89c310de157c48f873b02622b946db887f020e09aa022c9bf0082145460f8c33168a2f4462288a9022e317457181eb08c20734668825d0e2637ec4b98c510ad20de46748e011aee270c437891f028a34ec7248d4f12ee1cec407813115ca01140208c1f168a1b7a022cafd10fa0c146ab8a8d04fa270c43789bf04ba247c39d8131159a07ac3f2826d0006) (ReplayFast.packedGroup 6 0x1dac13e816f9b9236dc0954083808202d469c8b450e2600ac60f8dfb18ba26e41408b5b009a36844868ba7010a145461988a915c628cc49d8d770c7e372401089c30abe020c5e881bd1b6e22c41418a710ed605bc0158193983e31740428b4513720a9c32e851505022d6c0268c3311522b8c674887c82df07445468b0304fa04ae4888bf4816b073448f873b10ba270c43789b9061e133c6448e131c4616f45508537119a1fcc58d85e50dfa1ab451f84f2810b21644dc855b1386260c62685fb102214d427687fd0d02141c3b78192808304ac02080211382348c01589c310e21184187836d055a15d465a88d31c6a0ffc566899d016a08740f3404182562704187836d00420ab442e802b138621c44bb89c1010a118401089b90b7a2a842ba8b1b11a61c1437e81cd0082270c46688cb13721edc6b987590d4a154a020c3650082053e0108168808308ec08080411c6a0ffc668821d133a079a095c12b00f22702095c9c108c20c3c1b68021055a133c22a83df07ca0fc44c2802b011707344e1886f138211844dc8c230b7a247c5dc815516361c140d78cd1133a1eba03cc461061e115403c4085804226e40578567094d00ae4dc855b052226fc01086e9137204ac015891f156e26e4373802b00421f3c4798757140501e601080698fca194202cc38d004201162458c81159a02c42c4402b80420a44034848b1aee26fc5f2802b137e00841488069091626e42ad8d2317ba216c4e1808500420a4403489bf07fe2d145f28c5d054a26e46918bd305022d6c2458bdd10b60db42ad8ce91736011401083ff06da0a945cd8291091626fc14383b5076626e4659816910de0c3c2ad84190dce38a431580831212152c3cd8c8b03ce022c13d8a1100b21a2a022c3f3008a34ec692899304ce172c66b4045937e01a401082910dd237246db8d771a9e2d1462e89b91a460a045f2852f17a62d6c1d5814f0cfe190c083870303b62a34581855f10761c4c6fa8a33104e29c43b58cb310de156c20c887d1aae05bc3198631008a25dc1834045804201a46bb89bf083226e4148848b0ab6348c2af8bd319661ba46e48db702de239c479812b02d22d1462e828117ca2d6c1d58bdd10b6353c0eb810f022608e45278343110100ae4e08d390c7e22e40418c810f3e0ecc1da8dc90056270c6db8b5b0abe33a46a78b45008a2f4431d883b037a1f0c0288c3f13720a0403c86411c021204538876b18ba2f4c14583f31c9221f446a8d57151a2954581825e82df26fc0108169137234743cd827d191612bc488408582de2922034c2910042122c04289bf00d200841ff81ad05220a9414383b3076a0a820d6c9b9010a148c4e0880d10721e8c2c389c280d3048c08681191372159c3378069137221446754085938626e43738085138214a44b4877b1886349453a40858522008424589b90ace1b9c042852910722d2c43a81ac810b008414889bf19020ed41d9888913720a941ff87890256284c042802111ce238447986331372270c0dc83ff0ace0a44152885110ba37dc187836d054220d43ca84f30d0e231413d815505aa00cc3ea81e103ea099c39687391c461dfc56c85be810b008465989bf02d226e42b3879b02ee0a4464082a507fe1e2409589c31372284c65386631522159c37386d514760a445a68021076a0ecc44483ff054a0c3c1b68b9b03ce022c13d81c303e635340f084d5010a1fcc34388d7118a05546b68d1481172d3416a808b011a00cc21581e1010a28aa02cc67900b21fca0b7c069009100ae01082a50fc61da40b7802a8473157c5a28713009a37d46fc8973174e28cc2408a710ed626e472488d5151a2c0c13e815b922229546ab887d07e6136c39d878d02b608e2150c30f190d0a464e2866513720f5c68e404993720464024425f8492244412f424f853a30cc2278647049d09f6124825f8c7a0d9a12dc02f137d093e24088a914e2140c3b5887a846f2e44113c6431715081646a86d103b507ae381882703b612ca0ebc55f05c1074631f8c5a804f00840a983c9004d06e637b81d6836f10942c441ad93721574428802111be286a0b5c9b9123e18ac0b5418f8b162dd20b5cb751c4e162a0a3cdc902872ed44e18db70abe10e2098c7f313bd01664dc84db0285014612f8045907637fa020c9b9121225942a54021808200841ab80210546010401082b1138621bc11380451306247c427873b00a2167c65e82af055216ec4fe88828083008415889c301f6011401082a30082270c392891f137e33f46bb82b110de157c5a28713183e37ec47f8ce9026224245e881bd188a31744868ba70c8e2bac6a7849717ca2c3431d80d91232051c02c8227026205aa0a3cdc91b6e21fc4b5813b058104c64e1886f00420a8c48f82b111fe241c0228373070e1cec3928983137219b42b5859f18fe12f4102872f109613c2077c2a313861c9415889b910b235f42a08983034204c2010c045004227144bc89c310de19b44a7862907ae051a028c9c310de2cf44838759123e28844468cbd1372159c022866d096a12ac102891500a225544ba4051938626e46b984f08043014407789b9008a17f409d801d004226fc3d780450dfe26e42b389c310de32f46aa8b0d142a217c1818a428287171c23740ef81de089c0a18051008a058e4df81b9138604520a1c0ef00a2))) (q (q (ReplayFast.packedGroup 6 0x1dac1ab882b01d703ac166438797ca26fc0178dd886fb2f944df802f06f7307c14e43738056307c5a287131bf50d9e2af89c281d703ac01b824480f300dc03c436399ee2712127c037049d0d6601b8224845700dc1154357806e09421aac03704d1038e01b80e2825b00dc09643518d8a27121a4c5db13890d061aa89c486772a544e24339806e2e82192cde91389080e10189c4864727544e243178f1e271218ac5751389095e12b89c4860f2b6c4e243039a0e2712178cb5313890ba64b289c485c30e4c4e242d1806e2aba160c03714f50afe2ec89c4854300dc4ff42878aa2271213ec0370595097e3de89c484b7222c4e242598f7e2712126c673138907e643c89c4834b255c4e241a3806e0c7a080c671138901e64e2848b003a0a1c6d1825b137e01fc03c83b30b121ed405fc0bf086a097a03cc9c500f2122c42c89bf00fe0ab44e1886f07fe0dd401d82d71b46007412d80e1849a228c5b38b7d1382105c27a80e10632123c14c87db017e0e9c0d181a504be10b415f40e1938a112c070869904b2145a03fc3b50c1901e64e2848b003a0a1c007c9c5091618dc0cd89c1063a228c0078588806f270c08080370ce219cc6ac8101054200dc4a182bd004219c4339858b128a0dd4133810100422b4c39b888f10ed014e03b887301b900de080802104b626fc0808021138601e44ac89c1061e20941ba8a271bd200ec150827d0bc615bc14c80dd0122336c13c87af006e04ec0fc807e806f04040108375138601e44ac8a2713820c3c412803b054209f42f1856f0532037404880e90b32014c080802106ea37a401d82a104fa15bc14c80dd19b6270413c81e7023a30841878ac5088a121c5d580f10106312c0bf8036857b008415885990272247c121407980f2270c4da4079820200843d389c11392166408080210f4e270403e8053063a0dd42308331054224f44a08079007609f44e4829901ba0244074827906ba11140fd80f10646027c05e8c4b080e26f2150c1010042091a14dc45703c1090e01088ff11ea2c344e940538486270402942979a9e18fc5c142438486014e02989c2848704040108371039a04043ac89c310f2090c2038ad084870a440808021061e05c603e8461048e027c2b780cd136e317c01d81e705320a6c06e40cd819a0cc2080c9bf0916270c0b8824312b21e9c640810112ee1f3c5554243803a01041d983b5088e31ea0b8c9bf008227041b8830f09160074007802f00fa11840e682ad050e093413e8297051a33b42c4817108321ad46d683f904850a5e4e0804106e20074245827d050e0104080848b003a0c3c5e082070f9e0d52007c00f00220af46ce4047813e011a148c25b00550a1e020800d801a004c055862e84fb0c646ba426b8986271212fc57f048e155c280401d803a26fa098c0dd0b9a1a4205fc0ad017d00764e1801d039e073455840538f5a10045f8401d93861d6400e805314b202661238169013204ec4ec40999b461d5200ec84f00a600bc1238019003a007c10489390a02270c2f1873b013236c448f87591b1604c204cc5e30832014c15c82b7005e091c0b48939027208ec1ff80990916208211dc0ab00de0c4424784771381026604c89c48403006400e801f0a01014e01589c3055a01044e2887112ee1edc4df8477156219d44e081cf0bc60db46688053083205a43db83ff0802130c5cd87210f5e27a40eec2e90a8d014e4e18041138a21c44bb87b70cea178c23b89c100562ac40e78cd103ba2d3c4dc8567137e05a41ff82ad08022c04261872d0e42014c4e1804108ee27041b683ff055a27143db8ab10802130c39082d5006621c44bb81dd169e2c0439d884f07c2247c1d6888280a726e44e0836d05aa00fc029899d03ce0c941058cf88083122c020410992120422090c9c1079e2b52047c08f149608042f189de81e3270423281fd01e20cc2066c0cd024108e64aa89c481331edc04c40478662011c526897083bb27143e286730cf9075e63a8e05162e219a0dbc90d0c8d00be017802a82e718746644109848e101c68b40bf857a05cc0164095814e0422041c9cf0376100c229407993820dc409040418042010402cc9bf0dd101064df802113860104041805912ee21c4566891f052e0e4c6c4815511a202fc247809508921db403c4095938625643d3897700420ab44dc8c81020224ec5558d230d2e02541bb852680f310f40db40599372010403c8c4d138621bc041893b181a01640a54079810601e401081c3959a34a40d6c60d091d01e66db808300f234e462e8b450e2600ac60f8dfb12e62e9c28a8c331386010431f8dc900420ab42af8255137224ec6bb869706ee353c02c8685090229c43b581ad17a231144548ae3116223545468b0304fa06e64888a551aae134413541ad9372270c4848a3f0dda247c39d886f0ab6216442e80b59142166c67d81dd1c461332041c04101061e9c4e1895912ee21bc4dc873b132615d434a8aab012a1fca041c02b138631745a28713183e37ec4dc828116b601344868ba71b42010431f8dc90abe021449d8c331aee14544548ae3146602d469c808311620a0c0d689b90082270c4848a3f0c5a1bb404187cf1326247c42c885d035f21bc2ad85ff08f22a2c0f2817b119e232c4668cfb163620fc59c41ad97a206f4153865d09a2074454683a30ea6) (ReplayFast.packedGroup 6 0x362c07289c2806f020c0908291183e2f944df8ce9123e11840358c5d008230cc28a81cd138636dc2af886f006e020c0208073137e118400882af067100de6e4803700820e844e4403798e238846a78bd1037a059401b40e590de2972041c9bf0106004416083b10741020e5ad81210052372431b8121138621bc2af8db719d231741488c1f06fa2f94417890d174e033433f80411942380448f806b061e272401d8a190742020c63c8bd10c563884016c189005a2b1413b8b98810704844df81bd0082091c1488c1f19d211840358d770052317432e81cd02ca041c07d8a71059a01e65818a8d1a9e03da008c121005e010403e8461061e0dd4075806b022e2724123803b184201e400880ad12ba2b340b387db1b3a15e408f811d02e213bc243885b01ce173409481e7134216e413c8a010a86020c0e6815310a501e6017804100fa118418783750dd2091c01d8c2100d601e400a81d30156071409a857903fa047c2a1848710b6039c0728a610e0a04c42dc81530b22088427781bb081606a203cc461067100de4c88dfb1b2e24345d388a915c619fc6d08e011aee042401b8cfd020e2be4516406b938600a44c9806b0ae62892035c02100f201aa10dc63f050507be31d8be0825302bc2ad86028213323c08440eb852200841238203040207bc6748291005218dc6a78ca1183e086c5ad8ded1bf62f94417890d040631745d38e010686118469c84811b6e033445888d506962f9441780cd0052080c4e187a50abe21bc2308d391b6e26fc0de891f025223fc6bb8909151a2f441858c7901d6090e32e882b10fa0a5c18441ef99d200846508291183e086c5ad8ded1bf62f94417890d040631745d38e01137e06f4123807700520dd401d8d4f0686082400f80190eb218dc42c8d77186603340e6821f15f6080433f8aa5027a270c6db85e31a7221bc2af81d7033a0ad446a8a71151a0c2c075882b16060c246e48297018e11cc43e805310e607bc11dc0af1086281a100c1cd0401086e01080958076091c1ba8094840700a443141fb8c7e304a0f7c9bf005e307c5f280290347145457e85ff0b8103ee07d87ea833b392414140f39a9e03ca096c0cd025905fe14b835482e30abc65b4165924224044f2411f80fa0dfc06e411d8276313a084c919006d03ee0e68e050e0634e44908901154903de38181da81e7201c16d863f11d9007600e8d7681e334ec6a7880e819b30cc49540a191520cb202ac1c904a500b648f836e8053270c016802914d201543ae875704d6177a02ac02d01f500a64df8291005a00844e1832500aa00a405082af0212270c4e0837f0bc60c8c1018693058a1fa2050c291005a00844e18325019a27040a2824706fe01f401480f100aa00ec08485e3060607ec05082990af2367410d886501ba039c07b80f28213270c0fc844d020209342c580fa819b00b401089c3138200a40fc837f002a000400882770552080c43b86130c66099c12c86c0805300b401089c303f227041bf81cf005209dc191844c80532704010802d06fe05140e481cb12a20cfc4e18325019a015403e803b0b9e0a645e085790212067407380f7121600a40f389bf012226b41988467010504260108247007602b406e40f388062e1a066c055005a04ec0108247137e06d450a8325138500b60108291138200b409d8a18805b2704187829101e6008437581d3137e27044e4801708c20154123807d06fe00ec19880cd0532254406e802d167d03ce07982911382118408481a31112008412380a100fa0dfc06681e7138626fc4e48017123e0a642fb81ee821300844e0829100fa091c00b89c900760dfc23080f3019a02840f389bf01e22a5c631805518420a6424380dd023e02f4041818902e103ce18789c080ab26fc0b382910042270c586824700aa04ec08483c3067501560b281670522008415e89c313820f84586824700fa0dfc01d817f03f2125c19f82430b9e078414c8d9d0af203c411d80dd01ee079c02a80e7023a27cc07985b68787270403e84610dd6027a19fc9c104f2338c57a424393862704586801504860cea0bfc9c107c20a441bf84610dd62a5c0bf8170857b059c0b28021138205141e786eb00420a444e0807d048e05141bf8461019a027c05081e700f1090e0b2802106fe2c1c4a8833e83df23fc5c48d788253247c437802118022cf44df8573161a35e4035c06b17b1031e38286ff12fd01ae4df80c710aa1d640a282910afe07344e1891f196a091c4f28c63138200746aa8a21167a32f41218b0d080e00ec09481ef06ea0af416b8b5f10ca2304503827b041201ac3f9873b09d61e743c640c7828a1d641e187a3109e0074418872917b2270c12382bd0076031c2038b3c878705141abc9c100fa1184187837101990cb662e8ae284a7360c2e740478b9e011a0f5c2470272279a03cc079028b1d6400e80fb138501e60e68079138626fc3ac891f03d621bc0a288fe83d7247c3ac88f9003906b656681ac8243073403c4047808e0cb200bc011002e0482075c0eb06ae094a01bc1eb006e21fa15ec2ad0579023e208898080d701ac047416b938605ac4e24027804e26fa1e0c013002a0c6c3da436388c20d8a0b9c46102e6271203cc07900810e862cc804084b7096c2a24393839a00dc5b34227844e134211bc23709a101060208020859b)) (q (ReplayFast.packedGroup 6 0x13bc27585470f5e015c13c80df05fa1c9c0dd812108fe11b4482405d80660bcc3d74041938603d41298239022e0622013c9c302ce27044df80f504a600844dc802700ba0a9420c814504060db414a822b049e2a840208b1b0f8e0bbc1b28121026604a444988990d3605c202ec02b028a270c01380f5049e234c129822b183e0dcc12a80a112e601ac28a8c5106f20d3c67e8dc902ce34ec62e8ae3116203c428a806b15c633a448c8d771386059c69d89bf043a000c4b58b8b060a2a34139814317e900de4df89b90e0a319a013c9c302ce34ec5f289bf0056307c1b98255014225cc035851518a20de461989b905020d9c0108b45006e33f41a7873b10b2247c6db80270e0a097462e8b5b0c72156c0a2833515c62bf40a48d7717a238d445882371a0206f40788305096e29c45468997061207ec38a871118e5009e01080370082247c3e789b1156e24743ab8021055a26fc20989c302ce270405080f504a6045c55183d5004e0ffc1fb4041937e053a01bc9b90ab600dc08f816a806f01744e18167138200ac0a28643183e0dcc12a80a112e601ac28a8c5106f22d145f2883b13720a040208a3318ba30cc01082a5040618e457e882901e634ec4588d4f16b635dc4df836717a238d41ff81bd0b3a0a7c6db826d044e00dc5388d57151a295418481fb0e2a1c4438484b680bb270c0b389c1137e0db407a89b90ab60084152802b0496081402e8705066a1c6c36a8e35039e18cc6a983ff02da0ef42f18b9b043a110a02ec9c302ce27040108289028a0a9412c89c302ce2704010828904ae008405089bf082a270c0b389c1028a0a940a981cb0622017c02e828d08da0f2442985a912c10966149825791ca0eb2101c0210caa1cd427f40118022080a129c011094905160088144849f004418a424d80222a0a0a3c011028d05ae008816a831f00440c789c4828700440a1423980221d6a115c01106a1086e008864a840b00441a441fd802218a20fdc011086d07e6008834082db00440b641ef80220c920edc011064507160088316835b004412b41a980222fda0d2c011060d0656008825a83130044226417f80220bc20b8c01105d1059e0088476826b0044170413180220652096c011057d04a60088a4482430044534411f80220a1a08bc01104d50456008825e8213004412c4101802208e207ac01103f1039e00881a4819f004408040a19372156c00885c280d700ac60f806b17a2028400889b91b5e30ca050c2fb115101ae0158c1f168a31144df8be5037a07ba01bcd4f006d010660f8c330a2a028201bc1db0ba62352008c011138634e40908029008200dc035863f1a9e2be45ad8ded0522307c6fd8d7718ba26fc5f28ce9105e32844868ba71c021204528863717a203340de8c791b6e392432e8a7103f621f414b80ce806f00dc09080290c6d00de09080eb052207344df811508e6039c241803705a203d44e180290c7e004469c8d4f070e31741be8973174e1a142408c1f19fa01ac084855f19d204b208ac0e709060484014863f002234e46a7838718ba0df41488973174e1a1424089bf039a307c67e806b1aee03ac0208dc919d2042406688b112322354115829717160454214845b01e904561488164821304845eb811681cf270c09080290c7e004469c8d4f070e31741be8973174e1a14240806b1aee039c46a8a8d0abe0424090802900d635dc31f80111a72353c1c38c5d06fa0a444b98ba70d0a120407388d50abe0d5414b803707262f944df81cd183e33f40758dc908e60a840a9827d011f117c18c8ce901ea2e2c48c80cd105e2d6c047410987460b3407bcdb7160503d65188a3715ca188427040e798ba0df41488973174e2f944df8037002234e460f81210082038e45880cd123e2f5c417862b06de2d6c70481ac819f04840358d77151a157c07140379112247c01b80cf17ae38844e140cf99fa04846748c5d0522307c1be890d174e2bac0db8037086201040e680111a7201ac6bb802902ca270c6db8c750abe086c53880cf12322e2c0e88a8d052e038a067c291183e039201bc121006e18ac020837517ca26fc48f806b13860dbc1588757019e20bc41d8b5b168e029c12e85f91c121ddc04bc35f087603d404b40cf824200dc01485ff06fa0a4460f8c5d036e24345d380cf19fa04846748c5d0522307c1be890d174e2bac0db806b137e004469c8d7701d600a41de8dd7043a2b946a7863718ea03cc31f80cd11aa24645c5817e819f033c072c6370199033e67e8ce915d636dc0088d39024201ac6bb8029116224643f58a7106b2020e5468d4f040900de090806b19d20df45f289bf002234e41488c1f19fa35dc075802918ba2f445eb81bd138636dc0db890d0abe2e9c57580370522010409089bf1386157c6db8bd700d60f045f280111a72307c6bb802918ba2b346a786370f6218fc6e4824e806f2d6c63c80d9116224643f58a71006e0ef410e8ae5171607440bf403799fa04846748919002234e445889c3137e06f41488c1f00d635dc075802918ba0d6401aca8d03a213445c5865d15ca0452008c04100fa118409080eb061e0dc448f82910106029c00882b105520abc16189c310de23fc01d8407006a09e419b80cf05a5004601b812100d60c3c0208083014e15c44df891f005200445fd885b0e760f8c57b8abf0b16) (ReplayFast.packedGroup 6 0x1ac0dd8100838b18142f841bb988e3124117822d0775039e67480e6836b26fc5f281bd0c3d037e6b78d43151a355c1d18a5501bd06a64dc803b06ea06a45cf41ad8f6209ba0d4c7cb12a1065e2988518831323ec53141859a7202920bec543042104061b589e8806f18c401b826681ab22540be40258e762b2c23a8024806f162c0c44025832e231a011c1e503e60352010c5430ff100464cc89c5002200944df83e50e76061442c8100802300440e689c480230f941f3831f0896008401289c513860fa401b899f06b60d7442d8011004621bc565873b08ea1fe4347854302aa009c4df84090c42088410b41958cd219ac2c58a430bae2d0a080c3e907d623bc08084ef125900964cc89bf032a27141a383e507ba0fa40c2802505a906564cc89bf138606520d2c1130246141a0cac3e707ca09bc1e889c510de247c23a873b10b2231c3fc88cf11a214dc0f484eb020223ba0c7c10f0232141a0c4c71f0e6e1af20c2c3190636123c09c87f482e3123c1b241678b2e00fc0b3849a828f05c40f2411195e20442052cb13162a029205ecb150179037e58a84fb028e037a0bfcb1501bd053e0a782dc82e714a4373816b028216520b5c6e70cae05ac2cb41718a76184445e414f8702053a0b6c5290dce156c2e8846f0cae05ae01f816787020b5205ccb0b183202e20a7c03f0b29052660f8515184e282a099c2eb05ce0b62073c635026502f66e484fb1b9e037c3b98dbd0ea236e44a640a599e2342c04887411a66039c6a387491ab629c46b7876b151a02943a84099988e026405e89ce828f36dc6de414591a227043f9852508f9050e41682b106b9030e1bb80c280af204c02b4135807e0992099cd1b0c86269a02ac055091a271208bcb5b04c5040e0818116826300f416a40398e7600e2033c65f0a7e019a08bc40f021102964c581168147028c05281e0825f1b9c2948594825b1c140d541298076100c16a40df938619146e88773129a22ba05cc0b901bd036e0f487f30e62230a06bc9b901ae27c406d4121891a047e4cc89c4823b18144688676808301042948690822f3704459411585d60bb427341098a3e0b22033c51b059100c601883750b8a019a080c92708321e0207cc1e10b9e208a07ac85b072903c649484e481d70e641cb40e79a6e352a06fcc1d186100f626e803d13710356142858b03ca13b42ac408188ea0202069c1f50a42144a036c1f500e201b2067c37500cd00de01b89c4819708242aa40c38fce270205bc23d084d02864dc80d513f6034a04ec38d071e09c204ccc47047e3122048cd0b1a3e3484715406793720ddc1b680670935020639d880280d7311c1188c4880cf14944e0405d929629aa02bc81b13a1015653586da808f311c1148c488083020429689c080731d7c48f8780806f0ea424c403186ea26e2017c9b309bd002e435800a80571c2c00540078a9a001a004c4a1001100a624f8008804f12740044023892a0022010c47b001100761d2800880230e6c00440019386059c4df8011003a094c0148001138201f41b887cf00420074148824d004e247c1298001138201f41b8862b1386063c06781310db20d8c1258caf0dda008c01880468043091c4e180990076087c06e8021012207e408b813106c60cc2013c25303f9008e00e89c100fa34fa000c01d13820dc401489c30046000415d830d01ea09dc0ed887702e20622011c01d0532081c01489c300461d5c3ae81f88047007452c81ea802300444df4021822a08e410d85e302fd004600889c102ce270a008c01d06e2270c15c80110b9e09dc0e483e103b6073c07a818880230074017807d1b5600441dd80eb003a051401782471b52032c1b882b705720eec17a82f700422bec4e7813907c233b2008c01d00760ae41238011138607bc00e803b05463372008c01102d206145c281eb1c6a02741f0829a8043019c00ec021004e094c4e18037039e086c244816713820db424280f5025237144dc8195021218940e481cb087e06244df816907fe007420c802b0046017403d89ad1a6a04b2015c9c3004e059c01b81cf04a6086c4e080f5025237144dc8195021218944df836d039200840e5843f02e605a41ff85cf00aa09dc03d81d907da0474061401d804200740158373014225cc035851518a2270c0b38d3b006e31745718c1f168a30cc0e782530436270407a81291b8a26e40ca81090c4a329457e88b109a20c145468cfd035a216439d8db704aa0de451980f114e226fc71a836d0312039c08081c9039610fc0b9816919d20cfc3e7891f04ce06a45e2839f0bea1e6408e8b6303ce265c10481f7011a051c30b813d038a09ec46f88bb0d1500de01b85e3008213b442c873b1386059c4e0836d01ea094c11c81fd00420ab44dc855b07fe247c133864c806f008415683ff1386009c0b389c1137e00ac01b836d07da18344f489f304ee00e401981e113820c4434940379386059c4e080210196270c0138167138200ac66880210912015c01089bf02d2270c07a89b9043a02dc4698037123e0efc09a4037804226fc0b481b5006e26fc20c81dc806f082c0d688591372156c4e18c8b0a8e1c1401b84ef01f21b545aa87930952246c09781a50081015e11a8057004e0f9c0104057923e17b4010802709120bfc4e1816713820db442c873b137e05a407a82530f06)))) (q (q (q (ReplayFast.packedGroup 6 0x54407c89be801318dc4df8027003a283c2398999133e0dd42468ba9078e308450782cb16ce0c6c00482a9055e0192004c9e906be00241d34027839a00741e3848d003a18dc23989b90122009c4cc84cb1a7238444cf8d770a2a30846748bd1132230d45a283450d8e0a9c6018c2d00d630a462085a118662bbc617898f165e15dc61f8cfd1a121d0431f8de50102353c4df8be5037a106c5078ba916fe29bc4488cf100cd009e00e848d01120ebc1d88659078a28e44cc89bf04ba2b343d8848f004d02264cc801d091a0b2c18c831b013226fa013c0890b1e009c2284099941e2b3407c4091803a10744df40679a12347c61e874900cd02062348b6480cf341461b8b971ab6037a032c7b101f1011e0f48479019501060b389b8806f03f4081402b91120eda013c1e30431009603885a680431bfc080401d97b2047c012899f06ea008462e89991c2212340138111141207bc67e803b015e09fc59489bf123e091c2be80d7134634e401589c30abe36dc6748bd1132202a45958c2d18522c446348adf131e0dd46bb80b90aee1cf439f803b0e76372431f8de505622e6409489e906be101400e8d4f10b6002404c814f014a344c16387e118ca2034577850b186500ae0c48407180e06a2013c0210ab500966e28021804a07bc67e873b137e247c01389bf004a270c123837503de00ec39d891f00420ac41548189126a101c481890705a6301c4a88299035207d402086e7132a2c8457380d48043009439d8bd1132202a405c8b2b04fe2ca4616857719d2372448f8b9f080e06243ae875715ce00ac48f8025173e101c0c4875d0eae2b9c4e189690e7614a43738037039a04043828a630f22162c3008a8510b217c421188b5004100ae0888a0918522c4439e873f005630cc5778c5d18d6319456f82c7131e298c246891f03121d743ab8ae70eb235dc4cc8e11138625a42af8db70e7618fc6f288590f22162c3008a850be2160c45a8d4f1006011c052402780ca33a45e8899101522cac13f8b29185a307c6138b1100ce30cc0a48c6b15be263c62e8c65058e270c2af8db705621d644cc8027024101960e6824706ea00ec0c4840716be0b4c60382af05522544247829900e201b406e859300ca076a013ce111aee33a45e88991015202e4595827f165230b42bb8c2716221cf439f8d090e8233c40488b270e8e14546e4863f1bca009c31386f50d9a282408b80a7116e0612013cce90c7e039c37c8b2d1a92009a033c9c3048e0dd401d8983143e0694307861101021d740ca873b0eba1d5c2c580670a7e065c06981e9014221646044081938600ec0c48407180e06a40598994808f1f6469c402b9306051c29f8108804300841094025804a270a013c74b010100960238cfd19d22f444c880a901722cac13f8b29185a15dc5a28345141230a4588873d0e7e26e40158c1f0d962aec6358adf131e34243a0802519d22f444c880a901722cac13f8b29185a15dc5a28345141230a4588873d0e7e00ac60f86cb157631ac56f898f008e33f468487411372267c6bb873b0c7e247c158875d0eae26640338c330a2a1b343788141058e189c67880e70df202445968b271a921d1c3a580810241009648f8189080e2ae460f899f1aee33a431f8de51332265424680b3186614540e686cd02821bc431382c719e6039c37c8091165a2c9c6a487470e9602f46a18d451a721c1c18784cf1a22344c5188a37004e11ac0128619139e09042c040b3920e240c49a873b1306287c50e8aa900ce063c30888cd1126225425184e90a0e07ac23c85250a72032c41f869f13a1020631f8de5017a350c6a28d390e0e0c3c1b684cf157a2a9c01284790101019e4c181f28057011c48f8067126a00ac331866115ce2d72015c9b90e76062449a84070166241c3738529132a1e440158907120626e4373852901a900ae169803f025e11bc41f802a817b384405e40d5926a25a439d878716421e5c3ce81e50c020e1433d870f0d461aac4e8402b8946231c4b786ad00560402059c96913721b9c294837714520db409785870b0a05cc23c889f112a0604463867b0fde2b9c093878080cf23644df898d14c6265448f89b9006e1d743ab8ae712d226e437385290e7607343c8858b0c022a142f88583084622d4251865710b21f44402808102f900de4b486e70a521cec4c18a1f143a196c0d280670c2200dc2c588fb126a225c0a3867b09d202ca023c9c313720bac17389e906da34e46748bd1132202a405c8b2b04fe2ca46168577168a0d145048c2916221cf439f86430266307c3658abb18d62b7c4c7874309fa0ddc4df840d0842267c31f891f1bca035461980470d9a1bc41638cf101222c9c6a3874b0282189c0738b2d133212340f3414198ba1bd206ac73b1306287c50e8aa9031e184401b858b11f624d406a814709d211e2099c9b905d60b9c4f4836d06ee04bc29486e70cae04cc0a08407138625a459b8145038906166a7818483e72aa40a341ef85d60b9c1ba89e8829f33a46f28db713321234708828e826726e4173814f026502f66ae80bc83d711e43f985250fd9079e7088d771822350c05ecd6f151a0e8c05e8bf4825f04bc4dc41dd8cb606ea06ac89301a9076e2f6878683b320fc32b41c987760b7a0ddc6e70203298c36d406b968a26e45e88b5b05022522023c2a3008e) (ReplayFast.packedGroup 6 0x2d6c0c389b913820dfc01d891f10de019c0c483ee81130c3c437803b06fe0e741568b5119ba09ec13b849300d613e2039c77917ba0a8c038c0670d4d01be187837f00de36044cc406f875e0ec4035406d8cb60262035c00713ad00be566848e804f156c0138661158200bc01289ec805f156c01340258ab61b9c0048025138200bc080860a805f1b9c004802513821de44e1886f184a040404940258dce0094331856100120402012c55b004a00240ee40258ab6047c090873b123e0c3c1b6899f001213bc0128027039e1994330858b005e0ab46918aa71386362c3c588a510de13b44ca86b6805f13ac48f8027138621bc0e7873b001217a448f80270cc2162c4e1886f18ba06246db8de50cca38440e7802519fa1cec187899f18e20974154806d133e31c4154825d123e009c33089c310de19940e7873b061e13bc1c483910fee247c39d858b004a216c3c5886f0312241c4cf86e70fe6148c4ca84a318e22424483840709de01ac237849b024e00bc0e38e3d01e2211c052406d86d22ba432c85dd1212267c354406b87220e24154825d061e01cc0038383160e053418081b0804f00240dd40258e76247c187836d133e002437384ef0ef21df41518bdd18e20a34080838b05ca292459d81cf0cca1984276899503ca14ec0f88189041d0046573810080131b0c08f81210dfe353c01389c10c7e2f946fe85b51bda2fb41958dff0aee33a470a8c3f18ba2e9c7008d3909fa1d244e18969133238443648a631866267c6bb80111bca1c14277886f037a00945e88c790bce30ec4d58cf11c5a356c6b78a8d074601ac3d5831b06322c1c329806d02a638e40d38cfd0012341413d8db713b627ac4b5808901ad01b64e0863f1ade2a345bb406b9a9e009c4e0863f17ca37f42da8ded17da0cac6ff857719d2385461f8c5d174e380469c84fd0e921c1400889c314c61b240de802517a231e461985e7187626ac6788e2d1ab635bc4cf8d77151a0e8c4cc84ef00d6054c23981a7078e09ba035c9c10c7e35bc546805793320892027c423039a25fa012c91f10de25a429486e71212181c1b78423039a1dd41fa85430d3200dc0128d30804f0c3c4cc80270b6616bc34c84ce804f2f942da8ded17da0cac00889c3133e37f46ff857719d2385461f8c5d174e38044cc8a63131a26546198d3b09fa034c69d81bd123e157c4378e111aee37946748d4f0b6a2f946f68bed06563724027891f1aee37946748d4f12120dbc3b387791a2633f457586fd09d631d46ad8db70e9e29c45bb8a8d1ade357c013833c809f2f4463c85e7187626ac6788e2d1ab61d3c6db8b3114e22ddc5468d6f1ac635941a1881d102a207c5708b971a0a33f43bc88fb0dfa1ab2013c04f0ccd0046245816907fe0ab447488e30d92266438286e709de194c39d80570e0a13bc258873b0ca60ffc4e182ad11d2238c364898d132a1b9c294801107ca13ac3e381ab118a2de42518209019e392a008c011138625a41ff82ad11b623a4364898d132a181c2f88583094609ec0134011938625a429483ff055a236c47486c9131a26644ca86e707ee004413d806b04f625a429485830d0e04f42518e3f03da0632035c455063a0c3c70b806b08f213aa02bc9c106da16942758e4d061e393a027c64f1abd009e5cf80a0804b07345b64007937e048415689c310de0a8c48f895118160aa414c82af091e01bc1588375022e00ec0c480671206241c1238d0f00da01c4012818b01ba150c09e813b0b9a1cec55b899510b21e1c2ad85ed153e04fc28782d30e0a1bf413d80270e76088c50b897f042a06040aa88bf01b6230c6448179000e224c27981c70bdd009e027802700ae270464487fa809f1fcc71186b90bc61144059893d009d045e315836e8223314c61740bd871a02f2085cce90207040c6f841099866378a081cb2f1bde307c62e84c51bc2379c656834501f32d1c03240e782160372032c6ff00c9037e15c81e081af36dc6de812102fd03563d88c6c81a727142398121127d032e4a8829917d5030e5f289bf17a206f429540bd90b6150454f40b9994614ec6984039854600e2059c2cf198a0cba054c0c304f60b52013c123021a046401340a593820db4422402f807e00ba050c16b1371007600e89c2813302bc010406787fe019a048c4cb138901ae08e89c280bb01744e2402583960092027c9771005010612081fe807b047c4cf809101320ed4020831d150e123c44489b90dda156c5ac89c31212013c15b806b07be02942cb803d02620d1c3464041812222241d48099056e01ac05089b90dda156c5ac89c30752222409088ef07be263447188db132a24d402089c30b8a128c28640418b2e010426c858d0a3a05740bd81e4814b270c2e284d714da1f7a050c4c113721bb42ad8b591386263447188db132a05ec46487c902b9026604883b50766048414c82b7085e1242048c2b702420fea035c06b023d02265298b8d1ad501ae0448321063a270c03589b90ab61bb45ac89990fa50226245806b1372022441c89c30ab61bb45ac8999064d022603589c30b46122c15b89c300d626e42ad86ed16b226643704081839e1b6a035c99f04e9019e2038bd9031101962ad81dc808f05b44dc40278a4a011a00ec1e50ffa18042c14009802207340138999003a123400480ad10da02ac1658319091e)) (q (ReplayFast.packedGroup 6 0x1b9c0a984730132073c33086631a5a249469883bd08b211745648407016e0b5c310803300be1ec201fc03f01fe03f42e584071a6100fe4dc80250f2a3724531891f13d236dc13d81bd19d2266462e86e7007e263462e8b450e262d6c4dc8281009a37d470a8ba710de33a47008999132a236434388cb014a2f946af8d3b075602a201fc06706de0b5c5e8803f011234ec6928b57013502a6724809281330404382811a80db018c0368c7118160abc158891f137e26e44cc8099156d01b64e189bf00c635dc4c689b9133233f45a28c5d16b62f9414083ab10de33a448c8713009a38545d38c8f015234ec702855f05561a1442c855b132a36dc03680ab9332034a036cdc9004a01b43ca8abd024a1e64675896f0b7902a642c87cf1372156c39d891f0dce14a469281590135018e4dc806300c902964dc84a303b213ca031c063024102864dc84d516ad018e4e080631372159431980fd01fe028415180a50f5629e4055837706ca216c48f873b0b1602a2052c0631372159431980fd01fe028415180a506ee247c39d858b10b202a2055c9c1138625a44378995033102a62768067195102964e1886f132a12b2031c9b9138627044b480631372156c4e085290dce270c4b480a50c62198463e86010202055a049cdb70506024a052c9c1138625a4692853b1372156c4ca813681431cec48f89c1137214a4373855b0f9e349442c81591386026e29d873b123e26e4373899303ca2b9c08081608133060c012408993720a046e4855f168a1c4c6228df51c2a2e9c7008c3316b60a9c145808917ca2f7a049ca7101250226083808881272354546835280df2bac48c870305b601b45388d3b0ed618fc037406d9716209c182806c811320a4458882714e21dac1288329048a20ac5818a8d060a33a449b406d94e21dac0364071937e2f940de8c5880df2354036c251151a0ca442b406b86ea01aa010c6ed0ab615ec5218020805f2b340178999035901761a687e512a1008e4c98022809f02a4359404b938a25dc43889590f4e0172020c55b004100be208802e80730a8c5668768806f2b945378233008100764e2801d18e1002e00589c2804f17c40ef401d855e0292005c99f004e047c00580391a4a0ae41ba89690242236400e4027823e002c151803b06ea0484013891f0e7621640338ad70f19002e01c804b13261cec48f811f01361b9c437812114c62634013809911b21d7401b80a7015e01b469288590172013c3c1800b02f500de025809911b2047c0908027131a298c39d891f0072026c43788590f0601c4025811f06ea17cc18c803913261d74573809b10de2b3412e80890faa081c0a6806f1a6200dc2a1820d0876208a038c55b1a4a02e400580d68073047c4e08371061e00e44cf812100e20ac414684e70716024c0c888ab015e02ac04d86e7022a0b9417787570eba27a4573827702022c1c09640718072026c08f89c1133e04841878371115603241518071017500e639d891f023e27041878371013621bc090898d004e00e405380af018a2adc42c82b111b21e0c00581df0d0e181413d81b313d21e746754039823e0484013899f0071026e06d896901820ae404d811f0242267c46c83751a4a0076158858b003a081c0b8401d85621d5c3ae82e50142007206dc11f13820c3c09080c101360dc4158899f09ce0e2c14680930322047c18781210182026c1b881430156267c15884e7022a0b9417789e904ee2c1c2a340c18182029c42c811f013602bc3ae873b123e21bc090898d11b2009c3c1800b01b6035c71e40db823e0304053891f10b21cec09080270f0621bc057898d0016388c4cc894681af18042f840c181360ac408f837510b21d743ab873b123e21bc09088d9004e2b3c2f9878313821eac4b48d2510020074391827b0f3a27a204dc99f01320ae4025811f0242298c1ba803b123e019c1b7809b0632343a04dc2a300760dd403884e68133047c246891f023e009c55b4071923e01c2037c73b0b16216455f404f8a521b9c4b4811f15ce079408086010e0a013a025c04b0916047a025c04b00de0ae415b839d06ea0ffc01d80c1023e05d2037c11f00de25a4025888907660ed41d480991b62276c04d804b0752026448e409b855a1cec42c837500760ffc035809a80df047c4e0839d04ee012c1da830f18f6267a005c85911a2002c3b2404b809625a46408db100de02640ea404b855a0dd44e0839d007601bc640827b04ee337404c811f009501be374811e804f009c03740cf84f60072005c00b0c2a14dc2dc403986da0c3c5f58361007100de2b08036817704844cf8bdc8133009404c40b39bfa0422052c8490b75028613d89e88133047c037c1cd00dd024e202838280df21bc4dc899f06ea01bc4b484ef09d6291c48f899914ae1cec10386610c02310c53980070fb6123c40c8375091e01aa044c375000e17e2039c6ad031101be275899909de26e44e0899f00de291c1bf803b123e01cc0448dc91c22024c27789b91382267c0378a4706fe00ec48f807301121cec43789830dfe297443789b900760dfc05d80988127024c4dc891f138221bc01d837f01330ac415482af00ce06241e640939a9e34ec4dc810b19d231745a38713037a2f945f68b9d1c2a2e9c70084fd1bca27041bf803b123e01cc67e8d770abe13bc63887db1b6e) (ReplayFast.packedGroup 6 0x9c0018192804f07445468b03004604aa012c1cd123e1cec4ca89c310de26e418784cf1912384c71185bd154214dc3f98b1b0bca1bf44c684f28037266400d80111381006e4e08461061e0db400282ad099e11541ef83e507e22614001808a8023118418784550021000e08f89bf000a1ba44dc80250006247c55b800511dd0046002806880130e340028044800726e42ad89bf001227044cf89b90dce000c2918123021a046400283ff0242047c1528789190200941d983b5138600e44b48049003600c442d831d06c900264cf80030242047c00289b91a462f7442d8a49137e0024024400393721b9c00180110226043c00288ef11b627041ff82a5138625a43d2855b1a4a028406780468023001446d800310ea2702001c0051332267c4dc811f1a460a944e1812117ba216c6a7836d061e31742538d770ab626544c688f111c623bc47488db07fe26fc3c48c81004a1e54001887512d22bfc052810f1aa2011a001c85b137226fc0128b5b168a0a04026806517ca14bc0de828b1b9200140b48db7138634ec008810f022617543828177000633a401f4011937226fc01289c3000a0ffc08f82a50fe61a1c462827b004e09ec00289bf0832270c4dc86e707fe0a9438e82dd05aa0b8c09a8cd50021009e0f4820b0c0a009c344805b0bc616240468033039100fe2af8b450e2601346fa8df912e62e9c519848114e21dac4dc8e4911aa2a34581802302b500be14e8c33089e191c0174023849218f40114037801626fa017c481115229c4281876b11aa094454688570039008e122801d8652048200dc9c1137217445fc8479009d00164cf8121006e34ec0118d4f007e307c5a287131bf6001415189c310de247c15889bf003606244848bd1188a31744868647174e06f44cc8ce919fa35dc2af801d1b922f9431d8db701b201bc4588901157a3404049401b805e03bc002c11f133e006c0118043000a00bc0b14043824200144dc802f0dfe156c2a0884d132a260c00d80230416270c4378bdd10b602f404e85c90ba21ccc3fd88170d5a247c3bc81888037010c02e8005041626e40178535176233f401f89c319d22d143898c1f0ad237ec1408b5b009a243461f87451aee070400d855f17a20a9c0688c5d01b2138c64789190e06209c4cc8d4f0c6e018469d8d0100bd00164cf800513322714021c023008331c40904023938200da002c9c3000a18ac4dc855b005e1bfc376808100aa010c6e48999179a008a002c11f0082001202fc8b111aa2a341d18b8b1aae2954076848c808300bc2a08983138621bc4dc891f0e4a1cec42c87fb0dfe156c4ca8811153e2c8c42687790b92205c039400590b21cec01789c30e4a247c4df8541130621bc4dc863703361fec4e0831308c20db437f855b132a20440308a9f164621340af85490b9200140d08817037e0cbc39387870d5a1a2c03d807504ee067c09e87af160e2eec020405d93862424017886f137218ac28280210209010e02e802f1372270c31586ed0dfe156c4cc808100aa017c5e6804280bf00bc02e89b91386008e28289c1189a008a02ec11f007e2d144dc828116b6307c5e880d1005e1c4c6fd804d121a270c2b4872512d6000c06181b502220de451980371a762664674867f1c921fc42468d3b168a26e41408b5b007e307c06887131bf6013448681b50222392462e807110fa0c146a78d571926018a01bc637005f267c08f89c3006e2424017886f091a017463882b1123e062202ec02f061e12344cc84cf130a07345e689c310de26e448f8c23177216f402e8bdd05de0bb458d8cd480bb00fc4e181cd005e12344cc873b10de0c3c267891f1c4623344dc8985179a2ee42de8dc91a9e14545a28713183e37ec4b98c3316b60a0402688a918a235dc2af856919fa1a144ca898d163633a437e86e50f322ff46db806e806f047c4df805f159a00bc01f8515168a1c4c60f8dfb12e630cc5e88c45115231442b4837919d238046bb89c30abe0734230830f1842334462e8ae313320484069853d099e01746e48d4f19fa11ac2388db7027200dc037405f807e307c6198b4517a2311445485150e022ff467487131bf625cc628805f1a7639242b483791c0235dc01789990242034c6e48d4f101e317457e887d060a2a34031c3a306a5017e674803f0a2a2d143898c1f1bf625cc6198bd1188a22a4628870117fa19fc4dc828116b615a41bc8e011aee270c2af89990242353c31f8c5d15fa041c3e087eb11aa09a4199402f933e270c4e0804b024200bc01f85151866307c5a28c5d15c622a417c402f807e266402f8ce9005e353c1c68b450e26307c6fd89730ad230fc1308e01138218fc69c8e49039a35dc4df8acd0162024c6e4841101a900be5a28713007e307c6fd89730ad230fc4df82611c0209740e68d39138621bc67e891f0e762bac0178c75124224042bf83f5010e2b94159402f9382353c31f8d391aee26fc031869d08e600ba031cdc90125017e4cc8ce9024234e44e0863f1a9e2d14389803f183e37ec4b98569187e145461989b905022d6c02688a918a238042408d771386157c3728bfd1c92235454683a301da29546ab887d18ba2bf201fc99f023e26e403281211386018c036853d1a9e0c3c4fa838b05460a341b688ab1b8a26fc6bb885b05de0b94176886f14c600fc43789991372))) (q (q (ReplayFast.packedGroup 5 0x4462e865d039a059408380fb14e200e403c400580060014123801d0402002c6748003002218dc6a78103183e00945ad8ded1bf62f94417890d003a31745d38e010686118469c84811b6e033445888d506962f9441780cd002200744e1855f10de118469c8db7137e06f448f899f031235dc4848a8d17a20c2c63c80150485002e67480050206000c60f802516b637b46fd8be5105e243400e8c5d174e38044df81bd048e01dc00883750076353c1a18209003e00643ac863710b235dc61980cd039a087c57d82010cfe2a9409e89c31b6e178c69c886f0abe075c0ce82b511aa29c4546830b002a20ac58183091b920a5c063847310fa014c439800b047500960028094803b004402589c2801726fc0058c1f17ca00440d1401b852e00c200bc00b17c6014405980f88023047c00280031382272400b8461048e01f400e809f0242001400189c11392005c230824700fa0dfc01d899f0a120c3c1ab8299004e00941988369003603740748010803b048400281d3133e032a006c1cd0019005600e80328027004c00a831b00d500360068008800f001c0044043839a26645b3403f90da0026004800480731dac019882b003b00e400e403d97ca26fc0058dd8806f2f944df800b06f5000e01b800280732664122400d93320032017c999005d00ce4cc825080632664134402b9332024a014c99918d9009e4cc8090804b26644514023933227fa007c999059500364e2848b133e00346d18037137e01fc00783b30b1201ac05f400f938a003c2458859137e01fc15689c310de0ffc1ba803b05ae368c4cf803701c1003e4e2848b133e0034007401b8146039a006c00d0013122c0044011947200a401580f501d60ee2005c00b000500260028059137e26644dc801b002231344e1886f004a267c6068009029500460128011000a070a008cdb7004a004469c8c5d168a1c4c0018c1f1bf625cc5d385151866270c00d863f1b920014156855f04aa267c6bb869706ee353c0048685090229c43b5802717a231144548ae3116223545468b03004606e2013c9b913862634376891f0e7621bc2ad8859132a02d2012c9990006270c62e8b450e26307c6fd89b905022d6c026890d174e368400d863f1b92157c042899f186635dc28a88a915c628cc0128d39004e22c414180311372006c4e18909131a18b437680270f9e264c48f8859132a06ba018cbd1037a0a9c32e84d103a22a341d187530ed6008c0b740278036009469c8b450e26000c60f8dfb18ba26e41408b5b009a36844868ba7010a145461988a915c628cc4cf8d770c7e372400289c30abe00f45e881bd1b6e22c41418a710ed6) (ReplayFast.packedGroup 4 0x11cc0118153001e023a00ac3a3007203da009cc5d006e000c4b98ba717ca26fc00580071a72307c006800901c5002e090800d001618ac004837517ca26fc48f899f13860dbc1588757002620bc41d8b5b168e029c12e85f91c12008404b4013801a002c00885ff006e000c60f8c5d036e24345d3801319fa00346748c5d0006307c01b890d174e2bac0db899f137e001c69c8d77000a00441de8dd7043a2b946a7863718ea03cc31f80cd11aa24645c5801a8027039467e8ce915d636dc0038d39001a267c6bb8011116224643f58a7100ae020a005c00d133e33a401b8be5137e001c69c8003183e33f46bb8005002231745e88bd7037a270c6db81b7121a157c5d38aeb0016000c004800d137e270c2af8db717ae267c0098be5000e34e460f8d77002231745668d4f0c6e1ec431f8dc9005d002e5ad8c7901b222c448c87eb14e2002c1de821d15ca2e2c0e8801a801733f40068ce91232001c69c88b1138626fc0de8003183e267c6bb80050022317402b8034800f002c001899f0082002400389c8801702ac5ad800d0022372431b800d1386157c6db8ce918ba000c60f803717ca20bc4868ba7019a19fc00481031c02267c18789c900762864003800b18f22f4431581210059002e00689bf037a00241238003183e33a4230899f1aee)) (q (ReplayFast.packedGroup 3 0x18fc5f2882f019a28cc00a8009024226fc0e68013015a00fc0148410802b3724458802a8027048469c89bf000a00344cf800919d2040c008863f1a9e2be45ad8ded0006307c6fd8d7718ba00544cf800500120dd44558012802b372431b8be512e620bc5d380cd1c023924015401386320c6c00280090822037a007c255002e307a002c005001700340088636800b04844e1800d002218fc0038d391a9e00f462e803712e62e9c3428481133e35dc00988d5151a157c00a800d0022267c6bb863f000e34e46a7803d18ba00dc0018973174e1a14240801311aa157c01882970016010c5f289bf039a307c67e80051b92) (ReplayFast.packedGroup 1 0xe08f8007001a267c002800915f22d6c6f68003183e37ec0078d770022317469c800b12e62e9c1bc81211a9e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x4000880008090000800400080000000000000100840200004a0200000000000, 0x8000880008090000800400080000000000000100840200004a0200000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000880008090000800400080000000000000100840200004a0200000000000, 0x8000880008090000800400080000000000000100840200004a0200000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 0
  · exact hg 1
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880008090000800400080000000000000100840200004a0200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000880008090000800400080000000000000100840200004a0200000000000 (by simp)
  refine peel_all [45, 53, 55, 58, 77, 86, 91, 100, 159, 174, 187, 204, 207, 215, 231, 235, 250] 0x4000880008090000800400080000000000000100840200004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j16.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000880008090000800400080000000000000100840200004a0200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8000880008090000800400080000000000000100840200004a0200000000000 (by simp)
  refine peel_all [45, 53, 55, 58, 77, 86, 91, 100, 159, 174, 187, 204, 207, 215, 231, 235, 251] 0x8000880008090000800400080000000000000100840200004a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 (by simp only [e0, iff_true, iff_false])
