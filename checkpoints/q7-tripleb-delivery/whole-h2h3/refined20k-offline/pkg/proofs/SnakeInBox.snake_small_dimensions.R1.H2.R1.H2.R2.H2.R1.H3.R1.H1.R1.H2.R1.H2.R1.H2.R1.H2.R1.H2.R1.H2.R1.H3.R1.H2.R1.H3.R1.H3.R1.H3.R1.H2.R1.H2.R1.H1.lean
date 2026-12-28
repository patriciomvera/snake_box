import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc5a839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc758723e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16228448889) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x15222414809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca354648c5)) (.fork (leaf 0xe21a433849) (leaf 0x12789e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2744d88d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021f43a86d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc56891) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842e859) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ea1d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2c45682d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19623445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6d66234)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc217c2d84f) (leaf 0xced96242))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe618c29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x10d1a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d236464889)) (.fork (leaf 0x1d61b43584b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438841) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde1a433863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e43a869) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc4782f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x104147) (leaf 0x6a054)) (.fork (leaf 0x14227c48821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d2394718c5)) (.fork (leaf 0x19e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xbfd782ee)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xba16c2681d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16626c49883) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a232463889)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e22c457891) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1c61ac33863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22844c889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21dc39837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10c145) (leaf 0x5)) (.fork (leaf 0x14227c4e899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1d6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822f45d8ad)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105603262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13224444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c631c61883)) (.fork (leaf 0xde19c23827) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3585b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c234467891)) (.fork (leaf 0x108a0f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844e821) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xc357f2fc)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722d454839)) (.fork (leaf 0xba16c2a84d) (leaf 0x120810))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f63bc768eb)) (.fork (leaf 0x16625449883) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf21a433829) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2d45683d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3646b897)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2b44682d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c6588f)) (.fork (leaf 0xe21b42682d) (leaf 0x12b826))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x202384688a1)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb8d6a236)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be17c2d84f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3544a855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1722a453889) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8b9)) (.fork (leaf 0xee1a433847) (leaf 0x12681c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e638c698b3)) (.fork (leaf 0x1762744d81b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e42c839) (leaf 0x134838))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2102202402803004)) (.fork (leaf 0x1422744c821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15e27c4788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11e80c)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1f62f45d89b)) (.fork (leaf 0xba1542681d) (leaf 0x121892))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc31833) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b232462889)) (.fork (leaf 0xf61b435863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x2022043e861) (leaf 0x11762726c))) (.fork (.fork (leaf 0x101153) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1622b454831) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x20238440861)) (.fork (leaf 0x1622bc5382f) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x4e01c)) (.fork (leaf 0x14227c4e821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10f18d) (leaf 0x126645274))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xbdd742e6)) (leaf 0x17e2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x10aa13) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x720dc1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be2844f89b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb4d62234)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744d895) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61cc3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c436869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14620c11803)) (.fork (leaf 0x1c629c51883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11f80e)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45a839)) (.fork (leaf 0xc21742d84d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d239464869)) (.fork (leaf 0x1a22c448889) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19e324638c3)) (.fork (leaf 0x1d21c434867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c6585b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc56831) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2d45689d)) (.fork (leaf 0x1021842c821) (leaf 0x124818))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba15426845)) (.fork (leaf 0x1622b44682d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x116a2b)) (.fork (leaf 0x19623c45883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0x122814))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3646a895)) (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1422741081d)) (.fork (leaf 0x15229c52889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x12622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc728e3)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc5789f)) (.fork (leaf 0xde1a433847) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e434859) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x109147) (leaf 0x73066)) (.fork (leaf 0x1c22844f821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xc0d7a2f2)) (leaf 0x16e2cc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1ba1742d81d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a62cc49883) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b635c69853)) (.fork (leaf 0xee1cc29833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d452825) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d232463889)) (.fork (leaf 0x104169) (leaf 0x128820))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c23746d89d)) (.fork (leaf 0x2022043f879) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e22c457831) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1822fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc39867) (leaf 0x1338b6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e31c4784f)) (.fork (leaf 0xfe1bc35867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x7)) (.fork (leaf 0x1822844f89d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e6394718a3)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x125643484))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xbcd722e2)) (leaf 0x1722dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x10815f) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22c454889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c658c7)) (.fork (leaf 0xf61ac2582b) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xea15422815) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c632c61883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437851) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11620c05803)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc4581300)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xba16c2a81d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f63b4758cb)) (.fork (leaf 0x16625c49883) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635469893)) (.fork (leaf 0x1e61d439853) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c63847)) (.fork (leaf 0x1d21a433849) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744a81d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021fc3785f) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822c457891) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd619c31843) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de33c5786f)) (.fork (leaf 0x1722644a889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ee35c63897)) (.fork (leaf 0x108175) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1da1b42682d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x103145) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1be17c2d81f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2744a815) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x131832))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a452889) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18624c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xee1bc33847) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4d88b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344678c9)) (.fork (leaf 0x10416f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2402803004003004)) (.fork (leaf 0x14227448821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xc2d7e23c)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfa1742a81d) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b234464889)) (.fork (leaf 0x1d61b435863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x2022043c861) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e2ec5789f)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc588af) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x5602c)) (.fork (leaf 0x1c22844f899) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13e2444788b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x11d88a)) (leaf 0x1722dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842f85d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c698c7)) (.fork (leaf 0xea1cc2a835) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b45288d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b43584d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc758bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c6785f)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5d64234)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744d81d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x102a03) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c428831) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12222408809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xc658523e)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc21742d855) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23a472869)) (.fork (leaf 0x1a228448889) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ae35469853)) (.fork (leaf 0xee1d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x19222424809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca35462845)) (.fork (leaf 0xe21a433829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a26c4681d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021f43a83d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x104151) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1021842e851) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc678af)) (.fork (leaf 0x13225c4a889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d42a835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1da2c45688d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13623c45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11b806)) (leaf 0x1ea2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc217c2d81f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda17426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1161a7) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43582b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x20220430841) (leaf 0x13783e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219c31827) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1762744d88b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021e43a839) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c45782f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x107147) (leaf 0x72064)) (.fork (leaf 0x1822844f821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xc05792f0)) (leaf 0x1ee2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a626c49883) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b232463889)) (.fork (leaf 0x102169) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2022043f87d) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1622bc48831) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31843) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4748b1)) (.fork (leaf 0x1b22e44c889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba16c2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xce12423843) (leaf 0x85)) (.fork (leaf 0x14227c4e891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xbc5712e0)) (leaf 0x1722dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1822f45d89d)) (.fork (leaf 0x10115f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x620bc1682b)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c234467851)) (.fork (leaf 0x10a16f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc3d802fe)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45a899)) (.fork (leaf 0xfa1742d855) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3b47586b)) (.fork (leaf 0x13625c49883) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e6354698c3)) (.fork (leaf 0xea1cc31853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d21e434867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2844e895) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1622bc54831) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2d44e83d)) (.fork (leaf 0xe61ac33863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1422644a889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae34c63897)) (.fork (leaf 0x102175) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1b42682d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x102145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13a2444688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1101f7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb155b2b4)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045e8a1)) (.fork (leaf 0xde19c31827) (leaf 0x12689c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4d893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23646b859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c2344678c9)) (.fork (leaf 0x10116f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844e891) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x11e88c)) (leaf 0x17e2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61ec39863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d232462889)) (.fork (leaf 0xda1ac3182b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2744a88d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x2022043e841) (leaf 0x11762744c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1622b448831) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2c45788f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x4f01e)) (.fork (leaf 0x1822844f899) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e63ac71863)) (.fork (leaf 0x11518d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x11d80a)) (leaf 0x17e2e45b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10c15f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2c4568a5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63cc758db)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb5563234)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744d88d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x18620c21803)) (.fork (leaf 0x1c62cc51883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224446889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11f88e)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21742d81d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1d239454869)) (.fork (leaf 0x13625449883) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61d439863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ae324638c3)) (.fork (leaf 0xf21a433849) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2744d81d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c4578a9) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x10218428821) (leaf 0x124898))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235c63897)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xde19c27847)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x2023846c8a1)) (.fork (leaf 0x19626c45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb8569236)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xbe16c2781f) (leaf 0x122894))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x14227c1081f)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d633c658c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x10e1dd)) (.fork (leaf 0x14622c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc758e3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xde1a433827) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e434839) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x10c147) (leaf 0x79072)) (.fork (leaf 0x1c22844e899) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xc157b2f4)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5989b)) (.fork (leaf 0xc21742681d) (leaf 0x121812))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x2022043f841) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1c61cc33863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2744d893) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xf61cc2d853)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c6784f)) (.fork (leaf 0xde1ac3384f) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x87)) (.fork (leaf 0x1c22844f89d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xbd5732e4)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x10915f) (leaf 0x123896))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439835) (leaf 0x106605262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22e454889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x14227c4d897) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb4561234)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c634c61883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e234467851)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0xfa1742d84d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a625c49883) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61dc39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19231c62889)) (.fork (leaf 0x1d21a433829) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822c457831) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c31823) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722844c889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc39867) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21bc35867) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x107145) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d6394718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba56d236)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2781f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xde19c17827)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61ec35863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb255d2b8)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x18e31461883)) (.fork (leaf 0xee1bc33827) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23646a899)) (.fork (leaf 0xfa1ec3985b) (leaf 0x110619268))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1a233c64851)) (.fork (leaf 0x10716f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844e821) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1da394628a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xc357f23c)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f62ec5989b)) (.fork (leaf 0xfa1742681d) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1e61ec39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d234464889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043c841) (leaf 0x11862926c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1be36c6b8d3)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x10a163) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63dc79873)) (.fork (leaf 0x13e2744d81b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023c440871)) (.fork (leaf 0x17e2c45782f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x101147) (leaf 0x5a034)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x15e2444788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xbf57723a)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1021842f851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d439855) (leaf 0x132834))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2c45688d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3446788f)) (.fork (leaf 0xe21b43582d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb6565234)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be36c6985b)) (.fork (leaf 0x104a07) (leaf 0x13583a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1322240c809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23a472869)) (.fork (leaf 0x1a224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc6d8623e)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6216dcb550a5d0ad615a8f7085b30ad47b742d18a622cec29342cf95ba1d34096874a8597270c2f782a88593195c30b42bb8a7a07dc29642b98a7a14b215bc77f0f062bca15acf6b02e63db2159cb5707f90aa61548ada854f2b6c2f782a6855f1ef43dd814e852f246414b42ad956e2b3a155c825172220aa154c6c316f21b12153cadb10ba196c36142a5907a217432d8ac510490a662bd8a26852f245c0a742958e962b72149ca9d15422bca146cabd105109c61388ae0851705cc2b542898e262b8a141c52b15cd0a0618282ff029909fe26c84db0edd09f60b3847284f31ac456c4277889609d62ac852684df257c137427387220e4c0a64271827624cc137c96302a509b635a8ad884d71564047825084d32cfc3e8424f95362a24297424d91fa24040a7424b84b62cc412b413b95c224bc09d893284930e241c2814c848f15645724243861606fa120c35f06ca054211fcf8d1f3906860d08dca847b06846e4423b8342371a11cc1a11b8908b60d08dc281c30384671422b81c23382113c0e119bd08960708cdc8443038466d417b82f63352107c17b19a508360bd8cd0841705ec667420782f633320bec17d196d07c60be8cb483db05f465941e982fa32c20f2c17d195d078e0d28c4e83c3069462641df834a312a0edc1a51891075e0c98c2c833b067460e41cd833a306a0cfc19f181d06a60cf8c0c831f2ffc0d4818f17e107260d48bec838f2b4416441c391062b8a0dfc40907ed06b63bc8b6d0eed06ae3be870b0ea1069e0858ada834336fc0008dc0832f275c4ec814e80570cac0158332832b2b743a88b670e9d06466128c27011318b40448ae082fb32ac0ae8cac82f73324665816982d22b920bcccb9165632ea070ccd702da336206ccc7f01c23202005c00b192231fc64081770016068c0d28c9101b230fc6278c610016324c63b8c6882ef314c5918c5481b3320463f8c35163230da005c1ab01b2069462881a318860684619819d184605ec0bc817d032206540bb800b1f363e645d9400b80162f020bbc177179d06560ca8bd8832306445f3417d82fa2fda0bcc179180d05ee0cb8c1481b306940d18193033a067c6328c6718a631546278c3f188230d461b8c2f183a303c0d3818f02f62fbc5f88beb17be03645ee41a797fe2fe45fd80f1034d06ae63d8c68835306a45ed815517b906a60bd8bde834f1aec56d41a5988a05ac62341a3832606846184193834606940c9818f02f630046018bfb17de2fc45f58bdf01ae2f720d2c19f1821068e0ce8c1e834306840cf8197182506860ce8c20833f30240018c0a833b305c0ab8c18832f05e40c98c0482f305f40bc8bf482fb06440be8be4832306540c88bd6832b06540cb8f991f2e2ec20cbc00b177d06560bb8bcc832705e40c78bf282f305f40bc8be282fb06440be8bd4832306440c98f971f2a2eba0c9c00b177906460bb8bca831f05e40bd8be082f305f40bc8bd282fb05f40c78f951f262eb20c7c00b177505f60bb8bc882f705e45e8817b02fa3e447c78ba882fb002c5db417b82ee2f120bcc17902f63e4c7c88baa82f7002c5dc4179978e05de56a8bc280172b445da400980122d94005417580122d8c005417380122d84005417180122d7c005416f80122d64005400780122d0c0054005800a2c0c003416d800a2c04003416b800a2bfc0034003800a2bf4003400180022bec001415d80022be4001415780022bdc001415580022bd4001415395ae2b4c577415195aa2b44576414f95a62b5c575414d95a22b545744147959a002a0a0c8a1000d04f644f8006827722640034139912a001a09bc891000d04d6437800282671cdc00341318e6a001a097c733000d04b6396800682571cac00341298e52001a08dc727000d046637d8002822f1bdc00141158dea000a089c645000d041630a80028207183400140fd8c12000a07dc605000d03be300800681db17f400340e98bf2001a073c5f5000d03762f9800681b7170400140d98b7e000a06bc5bd0005035600385bb0009034e00385b90009034600385b70009033e00385b50009033600385b30009032e00385b10009032600185af0001031e00185ad0001031600185ab0001030e00185a90001030600185a7000102ee00185a5000102e600485a3001502de2c78008816b163400440b38b120022058c587001102be2b480088157159c00440a98aca0022053c4fd0011029627d8008814713e400440a189ee002204fc4f5001102762218008813711040044099887e002204bc43d0011025617d800481270be4002408785ee0012042c2f50009020e179800480ff0bc4002407d85de001203cc2ed000901de175800480eb0ba40024071856e0002036c2b5000101ae159800080d30abc0044067855a0022032c2ab0011018e0be800480c305e4002405f82e6001202ec16f0009016e0b6800480af04ec000404981560012021c0a7000901060528004807b0284002403b813a001201bc09b000900d604c8004805f01b4002402d80d20012015c067000900a60328004804f00ac000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x89c0bb8cc1041907266728cea835306a4112820b03d232fa0d4cce519d106460ed83e7032207340d481c9082113be2e98ad8869f3ab42098eaa857b098c1a7407780020ccc015807705790f3e057814f0bd60f3a19bc96112ba0cdc137434d82ae023c1a6413f82ba062c0b0813e89db2b84312896f126505d60ba8ab115950f3642e83cc87bb2b743c083dc87972b7451a87130ea10d660ab83ca86a309840a4835906a113ae0aa83ce89bb0574174433b82ae0d320adc15b06750ab60b7896f13950156028805514921dba004c00905590c6656c866106310b260ab82c889032b94552827c85970b2c56d42998af20a620d5c1ab15b909de13b8ae686d713440b8848106d613fa212c4dd001210942bb859084db2b643578b7104d906d62078175098215c42c241b395ba06cc59481b4821f2b9c2978b570a55042e085810e815b05ac05644e98a5e2b9a273c52715cd11ce2398ae489c71d4c56e43bd877a2b8226dc00110f1131e0b88a54897f27d4571417382e62aba25cc1750b0912d60b58654896324c457044a780020af2250c93315c112660b789ca8927057409f43bf877e2b821e0c3c115c10f161e28ae087870f0c570407382ae01ca245c15500610bf600282fc88eb11d4572447d88fa2b9223dc47b15c911e623c8ae482ff05b40bf41b983722b72244c1b315b901be001806e835f06bc56e41b7836e2b72158c15d0df9001e00382b0890f27e457144858ea22b72241c74b15b911fe4fd8ae288ef05d4565446594f22b9a22fc009159d11765388ae688a327c4571444994f62b9a223ca7715cd11165398ae68213042456d4107820e2b6a221c52915cd11063648ada887f055c30b443d8d9a2b6a21dc6c315b510be3658ada83db1b1c56d41df801216420cfc481090e2bc20bbc1ed15b205dc64f8c69192a325c65086d919023214637819f18a619a462a4177885e077c6408c7f18d231bc0bb819e88733a0417c8e82860b20f418241b183622b7221bc0bf017a053221acd170f0a3462086c10d15b510ce4b7897315e510462088bfc83bf077c644438d871a3d82218c38d1ebd10be0ef8c8a8323064461443e787ce30e2216c03f005e0cb2214c30b061e292451143679c5e0d9c71844219ad220046b5441f9d022594741407f865601fc196441d8f2607bc0a98419800a054220bcda510c2368a20acd771af235a46b58d5d168235521fdc85d10410f36338882085a3059c23d4289946a0f6213ac3fb16920fd20f0ca49015e288a0ebc96112ba2bca0d2c8ff1206068e13a8ae68327097c12c417d89be061425d417b85a22b9a0bcc3cd12ca2b820a5c47715c903860aa85c881b3052c1448adc801705e420a80e102f60674663817d03c2075c0058193034606946538c951952314c63480d918aa325c613867915b103666168c4101b231546298c97192a30d461b80df0d6e2b6a06ccc4f187a31346318c7701b232320ebc1d718ba31a463941e198d2078463b8c8f001632a220acce519dd05e66818d01082a33c40bc8cf2882b0674661820f045607c66728cec833b07c420a81df191e06740f08c78882b32940ef8c8918fe32046518c97164e32520efc19d18e631a20cfc18f18b106760c781d718bd063e0ef8415082e06740cf8411031d105e0c88c2a882b0f9c61d441197f217c45fd440d9b62001c6d944079bd600146f644039bf20c3c6fd43ef87de2b6c75d842d1d790fbe75d89c11d790fb61f68ae31e6628f479a43ed95ba3ccc2668f34871b2b8c7ae838d1eb50fae7be81751efd078e7c280091f0d07860eb8c6303c60f9c0d18c3e83af07841f5819103ad0fae1f38c3c8323064456c43e99bba22346ef42859ad20a146b543e7986a024461b43e5992a325c37686e902a50f8e7148e3d1c7e38bc7188e2316a2386a1f0c5cf0d590f7e0a9816b02a10f762e8875287a323ac1e843d994562e6451243d191e2054a1e7c6590b9e17221e5c90d0c3e185a09ecae3110227ec09c813d11bd0f260b480910fe609421e3c8a9115e0fda1ddcf11090a3c4a07dc773076603ec0a943b995c627dc5c989f8876b24b457043b38ede046c3b943b186fe0dd40a843af807e0dfc19643ad82be0cea1d4c049008208c21d0c38d15c50e7e2968ae687372b6c338839990ba1b0a1cbc9cf13a2053a1c7c74d15b90e36543854115cd0e0e56d86c702260e063698152869f097c130826502a20dc41a78af086fb07cc0fa814c80ef01dc0a8436f897a1304578436d95e20a7412f825686d31acc56c4359962a08d21abcadd030a0d5656e814903aa06da1a8c261029208da1a7c4bd06e60cca1a6c1f500e502be45388ad029d02ae00280af01560bf21a4cae112662e4c49a411395b61b1c08986c2868f09041964343925e2b821a0c9f315c50cee130825880bb094412b805d0673098c0a843378f1a2bca18dc6ef0de22bca18cc61f0d590c2602d8150860b1eec41142ff855e20a217bc83d05ed0bee41e882285f325b44b4815285ef196c42e82aa85eb347469942f39ad2099c6b542f196d61b32087c10f15b50bbe3838ae285db24dc57042eb92b22ddc4ab42e98e0e1bf2173cf4502e23d1a172c707029d04460888ada82172b6c58b810a85c729d45c88a7a85c30fe45a983f4812302443208ada85bf394c73442dd9d9205bc76542d99ece)) (q (ReplayFast.packedGroup 6 0x2b62005c6270a5e18bc682862d0c36002a317c1c9001518b62f98cf08c573b5c22b8ed88c4f32e406c8cba847f292479e41918c4e0644277823e8c4f2b7411f80450321188620d8ad88c3b3dec0f1461b833a05da30bc4d70975185621a8cf28c27135c23946118e361e2c3bb4141940e28140a9413982720502307c6d50dae2bca176cb7105d9183656d81530bca0e0a305ca490bde04da220cadb0da218cc220460989b212ea164c6390591091623c824508f9181e52485ef11b9181616b84a68837106c4d18ae08c0700e4245460195b618fc15445ff8efa1c6c0d645fd8ab214ca2eacaa10ba917ee3be8152831f31a40c745f99c1e388a2fbcd170f3234622facf11140e3c4a2f9cd1703ba34620a5cae502962d1c23d45df8bde26ec09b89630c6a25522eecef11e09176e0f8822a8bb3345c3c98d188baf35046a445d5948a00222e9c8e1172a238a2e6cd170f1634622e4c55f15c9171e158814e81f739e474740e9819e032c07480fa8b8b37340e18dce8b7316e413789548b732ddc31b85b88b87120c07684848b833bd42dfcf091e3905e60bc81508b7b149c29082b50a5207c416c822a833f067c0a845bb9a9235720a0c14112ad16de56d89bb0b6d16e61378153111225622dbcadb0c7e17bc21d45b58c3a10fa2d9c43d16ea07b22d8cadb0da218d422045af8a7a110a163c8f711e62bca0e1c1c3058e2b822d6c255165a095a2d5c0e1029d117e522845e8b5318cc36886ce8b4f061c0a6413791ba238409b80fa8b4305341be85a088af276c573845715c9169643080910875168e0a2816382c6124a2d0c1450302124a2cfca49144504fe0a6837d027d02260448ad883b32b740ec803f0365167651a8a2c8b370b0c25342bb85762b9a0b0c1610925166622a8453029906be0d78b330361165e0ea81d902a116565738a83139a111218ec31d063e05322c9c9d313aa053a2c8c9d30b1f222c26d458d9e2a0f9a2c5ceed1e0d16267768f0084733b7475882388b0f3a1c74d457f87d239da28ace5d1ced144e72e8e708a1738d472545079c16387a206ce0b1c49100e20684028a0b35bc6c145039ade3622280c36d1ab113fe6a28d5889fb35146af4221844234ca029c0531a1d13ee67b8d0e89f3014c68444f799ee342227ac4f31e2e145477f44f387de145478143ef87de13cc2898ede87df0fbc77744f389e208e42858eb289e3105c2838e9c882f101c2828e88880f0fa42818e7287d30fa42808e5e87d308b427f8e4c845b082c20b8e36841707342038e20839b0fa40e6820b045a37521f4c3e91c19073624a81cd09fa366a24ac41d09f6361220ec3ed09f235c21f6c36d09ee356a1b6c36d09ea351a1b6c22109e634d2140cb3b0a7614dc1b6422183ca13c468f41e580a608846854053840e079467c4031801e00340aa8053050200c21efc37f11de23e41ba83de87d71e2c0f3841c871b2174336882085d305744ea87bb05d106a62bf8494831f063c64281a907da3272103c18f040e0fac64342e785ce0e32295c2e70a55149e293852a8b0b3c3c79145839e1a3c8a2c0cf0f1e4115f67868f208ae73b9477d456d9dca3be22b5cea7047915a673f8e948acf39f474a45659cfe3a4a2b1ce7d1d2515867298e6a8aaf395473445559c5639022a6ce2d1c81152e7168e428a93089c70b41a19b1e06822a3cd91034115066b38d7a8a7f35946bd45399ace35f229acd3b1aa114c669e8d528017002c695452f801634a20c7c52f031e316a297cc5718e1078e7ba81e284573dcc0f1420f9eea3de20f8cf731ef105de0bb8d12839305dc688400b82ee002c68a419d839233ea0bbc52f03e208ac1078177033a3312297c1c919fd14b60e48cfc83c73ddc0f142b59ed20ad21c6cf59071914ae7ab838c88633d5421845299ea610c2173cf3105cd149e79782e688233cb420845219e5610421f3cf2907cd146679383e68a2b3bac1f7c5131db508f675c823c84773adc11d42dd9d6a0b741f78ec285bb0b7476845138a16144c75783ef1d7d144e16e8ecc8a173a64283ce850a0b39bc281ce5b0a03392427fce33082f3874203c3e91c11089e6ed8226844b3764112420d9bae0832201cdd304150fa61168403080e37441f48de0880f101c6f74403880637f20d0cda1034107a66cf81e883b736740ed440d9b320732116c4fd045a10346cb84171b4d10362068db489fb360427dcd6d09f3355c27bcd4309eb34c4279cd1b09e3341c110c1e519e9081e64d81a883cb0fb42788221040e32f464c81e489e3339467343ed99060fae62b8c6c83232fac0c8423f97d206420f1c23f03c60fac7c141e383c63e2a11fc23f07da0fac7c043ed83c63e22173c2e71e860fb479d42e785ce3d32208c4111e820fb479c441185ce3d2a1f3c3e71e7e0fb479b43e785ce3d2211ec23d07de3b1a11ec2dd1da908ee11d83ef1d8908ee16e8ed2847308e41f78ec084730b747674227844e08e41f48de88473101c6fb422788063812112c225044e0fa46f34227880e37d2112c4031c050836106822507d23792112c4071be508362018e008417082c10683e91bc508362038df08417100c6ff41a18342082c20b8dae841710346de41e9847a07a420b8dac83d310346dd41db8476076c20b8daa83b710346dc41cd8472073420b8da8839b10346db41c98392) (q (ReplayFast.packedGroup 6 0x1d8e55e86e08ec3273457143c380ea01e41e14095812a02141e142d385a6129a13ecae50ab209f23afca4311ea237a335c66b0cda053a3aec9cd055e29f2024c61f087d00f64de89b107fd00d60a88339010200f4024803501591d6e7328f1d1cf23c24747872b0d811d6667984fb15ba348469185f31a0a13da3a9c41309411d0618087408ea31c1420f8e8a8e9f2924516474d95ba1df438684848e970114070474791020bb23a2c0af0d8d1d0e2078af08e8310241ff46598cb2136a300cadb137618022a0cae107862c541e245398a8214e46b48d6b1ac22d046aa473f855620942bd8ae68e7b0e8454186ca8ae72b9c2228b8f089115ae3348822847b15ac2b9420d847a15ca0edc1db041907260e48d248cfb05dc69345738cfa15ca278c67d1ded0b7616e8e871d41089e11c85c50322189c2784225844a17141138e188cff089470a4591844a384a16ec2dd0cfd08ee752823a85230a4456e884d15b104d609a85908e4f0e5c393472580261c9226dc0c709b5197632d865c8013291c004468790ba1a1a339caa30b9219ca1b1c36315cd0e0e06683828dab196c42986d503d91cb648b85908b4706042d142d195ca15641684315862a1cb20cfc8ef076223e40cf4163889e058a2eac9b90ba9071e0e181c689f714b427d473b916622c40a747399546111a39bc09f15e11cd62268733889e0532398c4a702991cbe5418ae68e5b1134302472b9d4608ea394c5ef0edd1c9e0a7871d0f3e1c52392c5990c091c8e4e68a8308911c8642b81368e3f13bc195471b95ba173c34e47158e120ac2389c60f03d9172e2e580e08cd319a456c456d8ad615b2387ce071c1d1bc60f2822105ea17cc68243d387a6107c57041119dce398c73d8e8f1d461bc2086cadb021a2c340884035806a00ec119458b9dce162c78f852b056a187416c852908223c6c77e85888e173a2c382c67f1d3e0b72380c01f002e20944118861171a023402e46f1847619f477a86470cfe0b743788e9e8dff007c00b8339011a16b208ec11d0db22b6a024c041009208ca01ec03d008608ca37ecad904f22d9c1b445fb8f0217ea37dc7b30f62053a37cc13102a50f4e74083d31d051bde64b8c95023a2b643248ada8deb0e0436746479dce3bc478585850a4e0ad430e82d90a52191c2904477952211da379c825171a208a378ce8b1cda39d226dc39710fe136a377ce2f16a238c22c3c58704710ea604383a902a11b964278833104d06e656e81b9161606da371c40915c11b864108b7b10511b7e3748ad88dbb35746b945c18cfa170236dc0370b2d002643380088673098419c447b870e14f4299407d88e601f423d46cd95c61c341a046cb95ce15640fb810e8d930b0c19a46c78bda1b162e780e08cbf35a432f8d6a8d870cbc5a2832c885b01fc21681508d8319f477a46bf968a0f0235ec16502951aee31281528d732b9426c84728d6f123457241638316058a228c0d908a11ad63da8aa314f91ace30f887f029d11fe23f8ae28d63090419746af907a2b740a246ad8282000c0a8447f897e2e0c23f434786060d1a04dc09b15e104a609487748d5711f441487b50d53096458b82548d4f19d457246a58586053201bc1a7006e041a121c57904851a8670d8e3b1c0e141a0f7c5590b9211920f3cd171a32079c0f7815087031b441c0405f8362017c244469f858a0cca0acc5ef03d9050e0a1815909251a7656e8711146a120a34cc70715c511f6430885704b10ca61948b4b0661067e0b6815280b72b94239847d00b6067a34bc57b10511a4e56c866910550bb657082ed09611a363338abf104516f611f8f0b0b0a191c2de46878cb620aa342c23f0b7913ce1a7862b0322171431384f287df0d3c3158627032217141f78f008ad70d3c2b542398c560d3c11c458d847e163228cc23f0a311a0e313862b069e06442e283ef1e0d0b761a782dc8a5b189c29644038b8a100a0e6c6270b8a06440e68e24841b1714106441d8c4e064420e8d88844b171411245498b8a15220e4c62703910676313819c80a70644313805282ef189c0bb43e98322171431383e91ce1082e31385c50322082a280c627032214021f6c62703220fb2203c1910b8a189c203422d8322189c2e2822d1c9513e60c8862709f11256313819109290886313819104410796313819103c9081e3138191040d063e3138191031d0db6313819106da357a29ac00b0a6914c600585308aff189c2e281910afd149e11f852685cf08fc173452b847e14aa208c23f0821148611f85208ae718ac2b9456d8c5615b211dc34f047508f61a78ea9047919fe3158ee08cfb18ac77142a38cc2198c0a741df8aba135421582a30aee077a33bc6610cc6065a33ac1650925197641b865c871b0e3442e814f0cd62082339cae50cdf059c12c46659aee0bca32aca2f14662bca1c1cadb019e178c1c143dd95ba0f742e887810ca9197e406880902a5197642e882c8cb3242c486814e8caf2b74271865597060e3a329ce2f07be38c2328c86110ae07dc125464f860e0c340a6464d95ce1ed4551845c8c972af42cf4649992e1b6464a46479e3e3bf478246459e22050478946438322189c0f2843505e90d8e4e68abb08910d861b0836315e119064d889908c730ad429482d90c3918ce2bd88208c5f15ec55e8ae68c37123c572452f907a) (ReplayFast.packedGroup 6 0x3b43b947ef8f5e2b92073c0e701de1dca3d7c1f9094a12b425486f08e6f02bc31346f195ce09dc33a8272859712a425281f90b5e12ac5738669092e12b452682cb0956129424b84ad0952185c57242cb8de221742f787bf0ede05a408b84930e6e106c4cc832b004a09cc1ff8869137a0b2c08987ae81672b9c19583d70886139c29b80b301391ebe08180af026d1cde3f7813b070116be57383870b5d1bc625584a5092e12b4254860915c91a160b581528cfb057c0bf41bb8f0a06ea13cc26d008a09e2305c5ef1376044c305427990aa09e2332c8ed0c1d191e26b84d90bbd00ce019886c8c8723bc0a946278bda1d2a2edce750e563a2c36087051e123bc478e8f050a563c6415a84110bb614a629482d8813b0cac197809d0e6d17163048ae48aab0a44411438b8716199441a85548b7b19944044557871620d42ab458b906a13c43d785bc882f19943ff86f0847320d42c54111906a04420f4c38b0ffe19940f4419187161ffc332867d047217140c88627082e3a6a0d0c38b106a0682315c8350c8d13d641a85bc89e719943ff864287df20d434243e78cca1ffc1c5867d09e50d3e1c587ff0cca19f41f7423f871619943ff867d047e189c315834f0b8a064427a83e68d070e2c33287ff0cfa1a0a285c38b0a15073633287ff0cfa073220ec7ff0cca10722b0c38b0ac10b7e1c582de80a71ffc02943e987161ffc332867d07d1082e3ff8665041514063ff86650a010fb63ff866507d9101e1c586650ffe19f4203422d8ffe0e2c332822c89f31ffc27c44958ffe199424a42218ffe199411041e58ffe07920c7c7ff031d0bd633282f486db19943ff836c8a6b199429a400b8cca002c69d8d528aff0e2c33287ff0cfa15fa15ac83505690b6641a82d890f70e2c72748798cca34e243bc6651a6d21d61c58e5081270ccc015809306711d260228749036121ce55e87bb0f7a02bc516464191521902438c03906560cbc1eb83df0c0617c42e9486f8e3a0152436c047091521ae56d842707e921a61fb8b2107fd219e24984368ebf179c3af4863829a10dc01c803082130234084485588360caa429c039017e00c2427c0390b81181e4dd8606909b2b6c3df85b0909710dc1fa464193322b0433386408b632b6c32d89bb0b6218323a8c66507161ffc105850b107608b231cc8350a5618e2281c6650ffe35041f682f30a05018656e81490372018411a45a58f8605ac0a043ad82be09841d685a504a912fe41a8ee70a2a3a4439586c10ea2191a228c0d9097e2e8c228427b84f62bc2424c5ef14921dca423c50303b521060b4876e88bb03640b14447888e2e9422e483f80c6054241dc6ef1c3520d65728f630abe3d921c5ce45071639144818e4687172b841c58e468a63199469c85309063358c20a482f8af6208a416cae111f6266425046659a5a07e4697461d9aaa35843324105820a03f425845f9818217b4403402d805a05422aaca111e4a350429a82f30a7e1f6c2a4855505be158c29681771a7235346b08d771b161f742c88e271c7a39447328e791d1e1cac106857d0a4e0ad430e82d90a52148478e8f090d8213c47748705146a3a2c3ac8e751a6e398436e85f91c9d209e21b8ada903300fc1b286c2902f00fc1a348118d823c22407c0450655169e0c485a6901b1414201404589de011456e480b86720544040823690131ffc21a8add03ce1bdc37846dd9a820bcc6a486dc900f02bc2e94805872a0fd2079c7ff01e6037c6408c9503c91b8e48d891111fe1b8c1fe48018ffe2b6c63f864903c9096e19c825a840f1ffc1038ad88fff314c3348c548ffb352c6ae87b68bf3361c71c81db0bf11fee2c88e268ff31e943d3814e840f081c0c7864919011ace57082ed0d660d223fbc18b031a09ca3f9c189030e09ca3f8cae708961b2a3f7c36904f21bf4022829103611d0e20287428fd320dc41147e78f52208a3f1ce2f076238c23efc1db1ae6361a3adce2f033e38c21e2c04100ed0d2e56e805f028600e40a6422786960d141974041877a01041e241db8cfa076a0f4c67d044d068633e85391ac606846bb85491b1615540f482df0b22158c713856d1c7a15f4728875b0d09100e33e84028fbb19f40f445478cfa151a3edc67d0341082e33e820a845b19f411647d590ba1dca3e7ca4914591f3655e83048f970e1c20483c68b8302fc028848a8aaf383c71483e30a9639442ab8e650ac639e42b68e8f0afa1cac2e086848f9317bc3b747c793a21c522ebcd77082a10842eb47c593a20a223e1c6b70c3605423cdcd170f3634623e0c88912be0baa3dfc5ef10ba0eca3dcce2f11f238c23dbcd7305e51ebe7738ef08d5b186c35646f98b861be424245b78b6e219456d47ad8a7612e23d5c5e711f2237a35dc6bb15c11ab635b86ac8f4718ec21d46bb8d7609c23a3cae112be1d1a309c61315c91e864ea84dc8e03098c354870102d220443b746b995ca059c35c479982d21aa23cbc26504be2bc23c8c169045d1e36130815f0d511e26417885110511df63be8ae48f0f293424b8a2a8efb139413e445d95ce246c22e4779899a2b8c51a8adc8dcf2af437042ad8dce0ab233ecd950522364a0bbc67d02ee1dc4686417782ee34923b8cd171a322cdc682422f8b26171a06dc04501b60cbc26684c514490196117806504611db60f9844f0ce9)))) (q (q (ReplayFast.packedGroup 6 0x1e4423e40b389aa125c25580af01660d6420d8091066600ac15e824a83a312ac454802509520fd405a83c7080a103c526805515c6229c3e588ad157a2a0c2528497095a23fc3a3875d0b8a2b942ad846d03a22dec151815d099e2af425284ab095207dc3cb853306961aaa0e8ca4d095212b4012805511fe1f2c5718a830e8e12ac24b84a5139a28444538873157a171423688ad0eba156c57288a907ea02d41e38405081e0744059815d0c23133c25284ab095207dc3cb8533104211f41a5c537050211c4437808f0e6102ce47f88ad150602bc359894906b101560128ae315ce02cc308834b095612b4331865b0cc22b6c1cb886b0cb62b6c33084ab095a02bc0ae827310ae1c7402a860290d70fdc0ae827310ae1c7402a860286972b8c01280b315ce1844435834b0cc619841cb83f702ba09cc572865b15b61fc429d853710dd0d2e255849715ce18440598661015e057413980390656103c012865b15b621ac1a584a503ee043c29b8ae510df125c25584ad09aa038a435c4a5092e12ac25684a90c122b92426c15d015e0fde33183f70545184625284a915ce0d2c0bd43f7849a1a9a1a5c55915c9074620d899907ed03b638e87c681672b94571802515ce03b444181d110ae16dc1ca863d01660e5425584ad03f61b841398a21143a0554353884c816721ac43e883d09b2135c1ca83910726009457184a5092e12ac2568a4d06961294256815d10de02ca1a5c2730072180c0d980550c221c7405780390c0621c42f88149069606ec3b9487d90ae20aa437c0af0b1d2136301827f90de053a059c15d0166053c0b485ed04fd18f631e80488de30f4424c41d195ca2b8c0128ae7110607440fb8395070e129424b84ab095a12a452684d50fe21bc439e853b0a6e1d1c23680e38ab207dc526887d0072180c04e855903ee097c071446d95b6217442641d1894a12ac25681d10c0611b2441c88303ee2b9a200c401078e0fdc4de899915822642441c4a904ee2b92435c291105503b60768ae4901313e440447e584de18941a441ef8cb6199c43540ed910613543f281ef03f22b9c0128ae3094a125c25584ad0952293432d881b01da2b6c3f885590de214ec29b887c910707e4254827690db17b407047e58fca2b92076c39503f22e3441a81550bda1dbc0768272906b1ec43d980af0df60e5c35347e589aa21b4573883503de009425484a503f2125c25584ad149a1fc42ac853b0a6e1bc43018039013a097c07182cb00aa1f940fc8a4d10fa0b2a071c2870be2218442e865108fa2b6c0718169000e07ac3ba40fd81fa053a43ec6030072015404e8169053a064a378cae704e60514378486d8952129424b84ab095a185c5724849883626641fc483595ca12a40fc82768b1f21fc4e7858e8f5f0ecc35d46a790fe163a323c4110c7107be24b84a5095612b4254860915c904f63cb8258804b2b8c25284ad0cd200940f7813d15b602fc323891b157a165429282730d4e1abc4114647827a2b6c0f78ae7017e09cc25284ad095207ec0a286f115c9182e4118821108620cc42f8af303ae05bc4cf87970692022411b413d804a19a442a81ef15ce0e541c880250cd21ebc42e83fb1442283c50e8ae509ae04f441a860a827b21745738669094a293426b85590c8e043c2f789bb0f7e181c1d0813d07022534367483583f610da3d7c4a5092e12ac25684a90c122b922e5cabd0fd107be0128ae3094a12a4572884910fa009425484a515ca21240f788570ec507be0128ae3095212ac252866915ca21242e584d5099e2a0c4e68855157a2b6c53e81ef120e1eba2e5c4a9094a2b94424802515c621f457284a9094a21245518ae50abe12b425584a509aa133c24b886d15b602f405f85cb0f1a1aa4059826504be098c41a814c90fb07dc55e88ff0b2921b625484a50cd22b94424802510ab2af41fd484995ce15640bd48358e8601da404c2f50c2a105a320c8fb0c811836220860c8fdf033c30643699c3638441f18e2310ea1a8473283688593187c1644025804a2b923c5c7470d7504be3c5879302a504a6097812885972b6c16581170f91009626a84cf09b2135c0128ae3094a125c25584a90fdd1ffe0a2876c8fdf1eec3de80af0f6a2e4454189cd03f219a447f86410bc2178c3d783d70656189c157872d90fe1cb23d7c5cb10d21aa420784050f2d178e2e485590891172e0b284710b95178656d885d0595009625281f915ce12a401283a109d2156457245b195b621742d8443d852220f40304025895212945738025072a10f457245cb894e10da21ec1f90345009601280fd0c4a172c2f08ae487070e041c185e316ea10f22f0cae703f212942548a4d09ae068c1c885db15b602fc21b81450f5d176e2f7885d13761dbc09b8117015d172e25484a5092e12ac256860915c911b61c8839304e6051409f443b8bc2172c0a743699cf221ec7478e610bb50b2e56d89bb0bde10ec081813b815e182a076c16901670514249402581da12ac57381f9094a125c25482cb028a02cc20d832b004a09cc273855915c902ce25484a503f216bc2558669092e12b4526813b016612a425284ab092e12b43048ae4816721743df884907021bf41b48045065606cc20781eb016503b656d80bf095212940fc84ab15ce1fbc0a2843704e6139c253846d15c90376073836901ba) (q (ReplayFast.packedGroup 6 0x38c43dc86428d4321ec37786a090d71c7c571484185e635ca404c66910411f2638e87c88fcf0a6c0c94721815e1c822c5ce8f1cc21cac73a820d0e16162a3e1cd8b0fb91ece2cc817a8c1b3c443e18f1285e318341c082f088db15bc207846c8f5b1bec42c86e08f471664365479190ae1bec37043ad8f1a0eb23b0c39714551d1669088768e3f289c5d18a228e030e5c51546f18ef21d84515469998d22b646798add05ea105c2e683e48cd70d7c34f4659828a19d231ec72b1d161b04382862a8c270fac68c46119c7221ea1b8c3710f2d182e27b82f483fb07ec0fe814c8c1316440ed855685931ecc16442539672094a2ffc7b50dcd08c61188b29046503ce6348ad901e620022f0c2f51a95174e3a184068b8b12ac2ab45bf8c4a12d22dcc85d0e5116de17a84fe8b4b10c416c459d908209522aac4ff1019154671c887b1cc114c641b87e68a4b345c68c81e702d604ba286c8570dc1124e3608f510925140e01c81b0895b180c0a644ab9b0e076a17ec15104820bf21b2c03f06ca0cba252c03f0139125e39584958afa1b04249cf091e3a148431c4485824e2bc2237c3010e860d84198446d851e1eb2203c33316160cc2200c49508050fbe2be86c10b7e0fba1e7c8570bfd0f1e0128ad887533c442d28f12871f2af44e6859c86d319ac0a785eb01c10d6654a8a8f15e50d4e335834f90ba0fec5c5882482772b6c09d85ef13761e8a17fc551052b14dc27442798a0e142a01ec3f905c21d4a012c27915ce12942548025072a05ec2ac8ae4804b00942528ae50e7a2b8a012c27915ce07dc254803d04f219840128add0cc620f425285af15c628d41cb813507ba0bfc3c58a210d020fdc383829485ff009456e8a4d007a198c3308397146a28b441e83dd026a1e2c34082950e0e02ba13ccae3007a29340128add157a19dc330883d0cc628d42ce88a704f202bc17f84dd0d320d2e3ab8194832f101c20f8586807b009456e819700790af60468150832f20f455e88230f7a1f3452680af01c6065c2ce8ae285170d3c16c858d086109e65268a1f142221ca127ce2f058e38c2121c5d10da609b20e8c14f02aa0f3a0dac0d9090905be38e82b0826b2b7451a874c807b009456e883d0079038e05d8744816b1fe43f4403d95ce07dc01e4065870209b201ecae5095212940d2802515ba12a424b84a515c60f7451a874d04de02d42db84d5099e19042d78ae7095612b4032841b0e3e120c06c8707007a0e84176887f011204d201ec4e90ab611bc2dc8493007902263d9863c80cb2b745738a350e9a0f741378349011218a431281530f821d1c4de89ab13720e845458a9109d2110c2a7846f072205bc249806501c505be15b83ca81c710dc3a183f8816b12a425280b5034a2b9205ac4a9094a16bc573802515ba125c2558ae50ab202d41278ae30e8e28d434e874d07ba1aec20d871e816b35540128cf1033a05dc29882f30a7e21e46a08d4d1ac235dc2a380b51a0a343456e84351a4221dc36e8d8d0fba089420f8e6d0952129432085af1cae3a5c7a884970956135c3f88e1b15c63b9c1d08a350e9a0f743a3826f02a60f9435d82ed0c4a106c38f8e07052a16444f58e271e26152c16f8c6904f2158c368856d19023bf4281849501c504d605786c7029d038e2be81db08060da201ec41b137a26ec01e884915b602fc13940b5892e129425584ad0952182457240b395ba1e042e8838e812f0e8427440559a0a2022012c05511fe015401287b515c62a0c4e68abd154629f2023c423080a0fe2012cae300aa273455e8025008e198c33088ff0b2a1eec15780af0d4d011e0128ae300aa2af402388ff0b29011e02a88ff15c601540128abd150627342248047012e2b8c3de87bb015e17240fc8abd092e12ac52680b50bda189c5728701065e135c3c683b10ba5025e02a8abd15c6273454180250892011c2e48a4d15b621742f7876f02d21eec25285e106a6184a023c4a5092e12ac25684a90c122b92012c055157a2b8c54189cd094a12a45268047004a198c33088ff016a29f4550855b145a28cc51783f70d4e07dc23d86e110a2075c14982ed133e26ac27689ef069208bc33c87170de100960238055157a2b8c4e68a4d016600941c383950a1a149457284cf09aa28b45198a2f139a2a0c55e8a7d1542155441181b5106e20cc0eb829302de267c3cb8097069102d63dd82af026a196204bc0890465009652684a9095a00945718055150602cc2558497094a23fc55e85c50c822734121874708da10042078ae5099e0fd404b80b5008e28b45178a7d153a156c41181f70aaa184441b81450c1502ce02a8a6f008e2b8c02a87bd09561eec0fc8abd1506273424b8a4d0d4e02cc1578ae509b2178c2f085ed0bf2189c3c6870107620cba059c4ab094a125c25484ad0c2e2b92023c05515c62a0c4e68025094a125c25584ad0952293450888a70f9621cc0e883950a2e143429285c515ca1d1c23680b316f60a8c0ae82730956125c01c832b080a103c19784ad0c06011c26a84cf157a27343c6886f0f2e1aac0b484670f8e0ac414580d9075102ce5718a4d00aa273450888a710e62af40e88ae509aa12a42568025072a1f2c54187470956125c25285c508da22b43ae85250a1a145c4118555107a06d44108861016603140ae82730072038c0d8826501b2) (ReplayFast.packedGroup 6 0x26441b8669149a15ec41187a50f4e02bc38f8ae281332b74526857b15ca21ac187800707b6101c1a2809903ee1564334819715ba29342bd8ae510d60c3c00383db080e0d1470d88a7115a02640fb85591aaa0fcc74b8b570ade35fc79280b1017a02fc3c685990332027c597813d02221aa20ccc19f0de20abc40488610331067e57180bf017a166439e85590d9614f472b87471c0e0bcc679819d02ee35046a68d611aee1f0c2c8800b0a7221d4713854b05be3b9c634820709f607dc334841f1a0a13dc3ae86dd0956383c1f18e230fba15942b6810b19021efc42e89bb0bde03dc1c0889f0d9d065e56d885d13760fec15382cb01222cbc0e7825082e71e5c088c37706e1042e634820719e613dc6a08e070b7a13fc406850710f6042c0884147886e0594354409996ae29342bd8ae510d60c3c57180070cd2022445688a7015e20d41cb87ad0ec2057440486e515b628cc517885b086e075c22984a7111a0bac4d5865515162a7c4a987eb0fb20ac44f4817280bb007c046805c800f2b9426680070131037614f826a813318a45268ae3152e07dc41b85590af621ac45688a70ff220bc4498adb0e121f1c13487988087199c45988b10169001e7038d7f099a0bcc6aa8cf3033a05dc6a08d4d1ac235dc3e18591001614fc43a8add15ca010c70d8e270a96190474b81f715c615645ab856f083e293479280b10af621ac18788ad114e026409e8d05000e3434541851b139a1bc4157874907b23bf43708147153a28cc5178c6910c2214442e865503ae081c56d8c81133e21cc27b8e3d0eba16f42b086dd09fe12ac4068e0f081a141c308850b10ee398c2b28e7b1d1e1cac11e819908121d4c72b84ed0d660bb430f85151dce27bc745822f0e0a1c5c0cf8196800f293456e857b15ca21ac18784cd0086386c3208ae3083e3c94682827b0f7e21742f7865b07f61dbc1658117000e02bc15988970c3e037408f427b99e606746868add03ee3b9c7a88e071afe0bcc6aa81771a8235346b08d770f861644005853f10ea389c2a58e970ab215ec56d8c810f1a063c27b875d0dba12ac70783e31c46158400388971cae1f7463485bd0aca13fc2b6880d0a0e21ec7308e7b021612fa0cfc0030f150666203832b0056027c01c83710d52092c2388165011e1cc209ecb2f039e134c09e4099880a0ff404c8406823f09bc1a4410b8a1621bc0cf400783ee15645ab856f01620f542118407013e1e5c354847108d6059425386cb0a6e0a045788b1701ca03e40478287000e053401c848b03320caa021c64103ee2b8c2ac8b570ade2934058857b09ca134418084cb04f60d6c1fe840510d61e5c45688cf118e232c12a816902ca1dbc430885d0086042c0a686f10072089a085c4d10f2e13945a381f70ab22b6c085878d0d5205a423584670ede1b2c43086510a6e00dc0488af112ae047c4b282fc84ab1aa412a8091054d184e06880cb0d751336526857b050a2b8a19fc79d0c5220dc0448ae3152e21ac05787090f8e1b843eb87d081131984044428590ae21ac37088ad106909ee180833f07aa101a0abcd691ad60a1413d41119ea20442086c6131a2d02ae38e876e81373c443568f1280d3345c0978d1880872b6c2688b4709c22934135808f02ae119c0af824b021a00fc02180690482054417e84070156026a0abcadb02ae09ac047870102be092c08684cd00861ac224bce61092d065e3608f090b0a3bc47828f1f0a420b9c10781e30b4a146478c8f1b0c8a18342c485d90dee065a45bc42710f309cc13a441388262124302c33f080d10767a884f5083a3bc22a3c3910c0910ee0a9826f096902ee33180bb08750ace4cc82b2844b151c11247db8fb608922a4c5470a9121d63ed8548841f0ad410741f1856a07c22b0c8750ac121de43a8e668fbb21d473241c9839221e20bbc17710f11e7e6c687dc8ebb348c43b42f185e22b6a3a4cabd0eb907be33481ee8cb307cc32c424384862b62353c8fd0d4d0bfe17f8ae681c703040714725899a1d22223c44715cd17e605d85f889b7030c26d44cb80221c92236c4cb08d903b63cf80ec88a3114457142ad933e0ab23c3c7790f0d1b5636a8ada8a0b086412e44038a0a100a45acd550c3a1ff4304cd8b1b0e1f7430448af8a0e142c7314107811e041a0c1c30d0305213e03d834c883b1074382463d934211da24bce8f1cea18f20c1c183109d04762b68e8f092d042656d811d021100ee128803b04b10ace20982b3109122ae6b98846912f0e1c44b489991321ff21b8c371067110767458e6d1ce904ee56d885d02750e0e56d80cf070506fe1c381be83b710740ed48918f3a2242452c3510a7a00d2451c6350969228617a84fc8a0b140428282f28e830e1c3a0489f87921dba1e6cac107991d663ac8876905f1a5c5be882e90f738ec43d489d8cb60d3a44dc8570dc122662108d72912f10241fe48958c9e180a3e4c8650f9110c63bc8a2885b3325c0918c94845b0b9c28c82b50862083c16c81e2833f08b42858c97192a1bdc7178e310dd2067a449c837054620ba242cc95024a1212448c8371055223e024814e884310846aa46998d32100a443c29f020d2216560888391521c7a43ec4f11e1121ce71788f31c6121c647783750806149434cc5b70a0916f66348cf30d320bd400285bc90df173432946439c5e))) (q (ReplayFast.packedGroup 6 0x22455e80271c0e107c5268ae51e4a001c56e85af1dce395c0d18391072635fc0df80ed19e606740bb800b1a82353429c887510ae386c634820709f62b64682803109ee1d746a48d63082a1f0c2c8813d095608f42de8c810cb603a2050c73d15822ae455e8ab515ca001c0d18e6d070e395c1c983910ab2043c7a88e9715ba35546798c69040e13ec56c841f149a3c940ce8177001611b405b878d05e606fc773853f1afe341443a84f70eba353c30e87c30b22082c314819f043a119c0b281471e223bf432788b5008e0bd468b8d190b9a07ac0508795066e2bc4215803c80e7023c03940059a2e34642e681e719020fac00285ef137618d432d885d0de909d629284ab05ea08f212ac08f069a14141cf4227870e0ae2105c1a31cda0e1c72b819d02ee002c29f88751c4e152c16f85630ada081c27d8d0509ee1d746a086dd0956383c1f18e230fba39e4747872b0d821074730861110f638bc7188653076217343df86f71902082a0dfcb2f0306168209ece6d1c4e152c16f85630ada3d4470783e31c461f7473c8e8f0e561b0420e8e610c2238bc718837f07523bf42ab40ed90ae02240768891015e163c15140e990ae17bc4dd87c90b521c82018c5e701d21dbc38e8806804f2b645728add09c21344180802715b600c45ad846b037e0d144dd8255080e103c202879680632b740038031027a2b940138ad9044e009c0858ad8844f156439e8747039506fe0858ad8827b0c043a084090c0900c6560809c804f33cc0ce8177001631a410384fb15ca139468284f70eba353c29c830109a2138456c809d000e2b74213813d037e2d6c229846b08aa10dc023827507f209cc20780390062089c5268857011202ac01342278d521e5a0dfcabd0602381c79281bf157a0c0456c8227068a101c1eb81a2844f109c3a0830104ea104c04484e510ae293439e8747044e02ac2c7802704e605740a785ed01761eba113c8530cb209ca0dfc61d034615246bf87c30b2206fc1eb8345080d06fe6bf84270e82395c74b8301083e011c1fc840f1cda15646aa8f5109a2138470382fd0f2e3b9c0f586a905ea119c3fe8f111dfa1712013ca4d02aa009c1cb8431044d02ae05788cf015504f6560809c8173389c71e85610ac60baa05bc54f0529027656c8ae5000e2b7405b8a83139a1ad4526871f0de228ac18788ad01722a0c3a48aa1153a28bc51981bf01720abc0fb846d0c82156409e852308a611ac22a84370d5209d4132825f0856027401c814d04d621843b1413d81722a0c3a48aa1055e28bc51981f70ab2273423d86e710a20a4c0eb899f135613b417686b313de0ac438b813d0f1506fe56d865b10ba26ec2f78712827b0f4409e40b9914e1cb205bcad901722b9456e81bf08ae2d6c2358adb137611b40fb810b054e09543c3842903960244132825f000a094419c80b7094906fe56c80b9149a2b940df873d013e15640fb874703972b6c4dd8a4d054e16c404887bf039e072c12841bf95b626ec32d808910d6216431f87c1015e0bc44e887b10e061c6415841578c2221ec3dc85070cbe2032085cadb0bde219430040b982162b9405c84611e223b9c77e845508d6114c22b8f51083e29340038d7f086e381c6798c69040e13ec56c8f25033a05dc0058add02221c7c44e84291aaa065c0218c8105e6341474b81bf0a7e13dc7368e5710ea1d741ad410b800e2b9456c80b91afe114c22a843708c23c4477e846b16b6115c7a88e0718d2081c20f8a4d03ee1c7c1ec810b0172115c214878715b207dc56e8ae508da11ac5ad8a4d09c213441b282850d520dc4132825f0ba5042e70d8641050a1f2c74b8d550d521e3472b8e6d04c61f8c1c540b9817235fc56c86411d2e3d447038cf318d2081c27d841f149a2b947928007033a05dc005833f1cda355404f85590d960bcc0fb8e571dce087429f86a910ea059c2338d051e223bf427b889d0eba32041ad40b9800e2b9405c8d7f15b2190474b8e1b083e3c940858ad9149a0a12085c55902f60e440fb878d1aaa293456e810b0396055a085cee71cda027c72b8e0705e633cc0ce81771a8235346b08d770f861644005853910ea389c2a582df0ac615b4634820709f62b6468284f70eba1b742558e0f07c6388c3ee8e7902163a3c640872b0f7e1b04329855108390d6e6a785bd1169055e2d181968173381c6798c69040e13ec56c841f149a2b947928007033a05dc0058add09ca109c68284f70e3e1d746a785391afe21d405c80430222227474b87411902395c2de855909a213847a88e0703ee0bf4736829d1dce064c2338f111dfa22d205ccd7f06ce13442708f511c0e107c5268f251a8211b40fb82fd1a9239b42d780b91ac6105472b8ee702ae1f0c2c8854d05be158c3208e970ada07ac17a823d0956383c1f187dd1cf23a3c39586c10c561c147458e751cc21844206880d050a355427f42fd860211b404c83610ba50bae71187dd0c2239e42c540078952001a140cef31e0a3c7c29082e7041e078c2d285191e3609ee7738588847b35046a484fd108108be73d8e8e83d7345c0f58d18845b3c6411642018f5219dc2e5419f8ab207dc365821d0d5106666a083ed05e620320cbc183029a037610080dc827b1bac24c41118f3a1432058caa708bd027e29e86ca800f001c56c40998a9e14dc0874007800e) (q (ReplayFast.packedGroup 6 0x10540be8391017e20f41ca81fd08ba0fd20bec29f0eda07fc21587f0823f2b6418b83d7012e2b6c21383f910922b8c56c883d062e0f5c1c88a1d1442137c3fb84bb070e0e54507817d082a0c9c2e082730b1e05740fe816308ba07ec1e5814f0262187c08f413982722b920becad901de13140be4139812e2b6c1eb831700da0c4c10583f2812f2af404b844b15c9025e1eb81a71442287426f831715c628d456c883d082a07dc17f85af07060e443fb83930976130425e818b09be0c5c3fb84bb097a13040fb85af05fe2b8c51a8ad9107a196c1218415012e04e4572418b84e604fc0ae80d90906173c0c5814f059204e4572438383ee09dc572418b8316136a09cc1f715c62b64036873d0ab20a840b387470fce09d4277846e812f0c5c3fb80890c7e21645718a350cb620f420a89bb02aa2b8c09c870d0e0e09bc0a7895510fe156c04b841282732b8c24183b909de04e42e0844084eb2b6432d883d059e01920fdc3b901b2058c57241a787ae0e540bd855915c9019656c883d00c901b618b806c82132b6c084838280e320f4042403795ce1ed439c402d95b60a7c02c84df084e10dc08381a7006e00b40e9406d88be01b457388ff09be2b8c5418ae502ce01c40368ae705ee2b62038cadb053e07ec22b8071089e193422484450bc607e403a867304a20ce40478425014610dc01941fb89be01b457181fb15b60a7c02c8ae502ce2b9c5418ad9107a23fc0e18427074e2a8c24085c900d6052c08381d30f0a16540fc8a610ce6094423f826304ce0ce40488a070d5a165c001826f04ea189432b869109690216151882280eb021403a446195ce2b640d4865b107a090c5718ae502ce2a0c47f859503f21ed423085c914c219cc0a5825108fe099c048814108cf258c36885be88c32b9c47f83a715c5117e0368abd15cd06a643081a8884b01c4399407580ea11d2207c43707f9047670783e31c521f742a58e790ac215a408e41fb810a01d40fd43a78e462b9a191c5490c110a862ae82a1084907ee572816708f106a641e865b055506360a88241009e0d720c5c88d0ef9028e0c6840e80db0c5c2bc8ad90c820e9c56c8ae515c606a43fb8a35107a0e5403680a315b6062c2258617082a0c8c1fc843703f6058c22e83f50d960a7c215c21708390fd642b88350d250e9e051842715b502de22580b6859b0a7c21041c783f6168a0d4c5790352112c57240ef8ba209b4077865683530c5c56c80a315b6190402c84df10d2109c191832107ea0d7425d80bf017a01ac20740a388560e9c1ca806d15b2196c41e824303161fdc051844b15c9028e0fb857909be0c5c25d82ff15c6070c57282d10e7a021405182ed038e258c13782cd028205b40d4849088bb05542e7827308ba120a09cc13902a61c3437c443195821cec4c8442b8856112c572442b95ca062c2bc855902f5020e0418338884315640b38250883b15643374415898a05f2192c4fb086a1d120c5cad90c820c92083cadb031a062c0a68437020d0c96192844b15c90fce213884a864b15e418b81c309be0fcc1c3839307220e543fb84bb0ef2105456d8ae3150627341a080d9027e0c942e043f38af20fcc18b84df084e21a402c83f5017e02f4190835d064601ac20784ba87e72b6c56c83170af207bc41e81c304862b8c5418a35139a1b341f944158ef22b6441e81c30cb6090c5718a83139a104e17686cd04dd103e0c5814c87e707dc0e188ff04de0bb41db85fd15c90fae4e686b487af15ec55e8ae684b32a5c38487150c5220dc0b4826904b10f564118b7d10510f466b9879e878f115c51142038406085c14140b98b2202e21c5c61b0ca50e0e091815086ff38f42b04377990207921b8cee70ac615b45718e0f07c6388c1b287dd0c2239e47178e310f723a3c1bf872b075212521b2cee70fba39e42b3856d092d0d6e4458606868b189421d40278492009a189c3130a8d0cfe15187e8841f083c0f1433792aa2e544a9431b83f21ea42734005800a2b8a17ec1f708f50bc62428c9683b7211c21081da85d703341c1423b9d1608ea15cc67f1c4d0a56746823a850b325c18d8c9484eb18944b1893884ab061c3ff4005878e0012105c1ff04ed07c60f8822a83d710dc42988b683971ea441b868c837f1e7442b882a8343381c308887b1c5e38c4438850681cf039c0a941978b5e2d6c113416596b6110a09ec9cf0d4d03b641b868681d3063c27b40b99c4e028671e87dc800b00140fb409d870e009e2048868800f02e42fa8652800b2b6400280a1004e2b942ac809d000e2ae455e8ab5044e2b6c32d89bb149a072c2f7885d11121d1c0f688df15161992050c00502162b62018c273034500160138cf318d2081c703809d083e2b94792800715ba00c45ad845308d6118422a8efd1dce3c440028f2508a6115421b84611e223b9c77e846b16b62b745608abd1d2e3d4473682271cae0bcc050829f030616641398254814335fc70d8cf318d2081c27d8ad91c0e107c0ce817700162b7468280ed09ee35043ae8d4d1a9214e46b18415034221d43e18e2f1c6216441ba88ef04ea155a002c1971a0a2b0455e84f71d2e39b4679819d02ee002c634820709f61d746a785390c3a15247a88add0d522b6413182271cae35fc45a82f5000a16f2018c0271c36381c04e8ae5014202745608e9715b2) (ReplayFast.packedGroup 6 0x144c39587050b0e1b0403c40f195ba28d438382e90eae0652053c1f915c2053c151807102aa2b741be82c3077a082439b81b080f30db4784858280c3273456c8919122e2444792830b123623fc570840910d212dc24f84af0ae215dc3178ba105f23c9424f84af0ae215dc1858ae1081219a40308173059e05743e6843715ba0b0c2cd86c9007e150403c833880c32734792849f0c5e051479284b7093e12bc0408b150cd23c941858409014e03c40ae87cd086e018407a4145846608dc1df87bb055e3c9418580af0cd2102407185ed0b562b740228145053a0caa17cc6e3137a109c42783091e4a0c2c570840902e60cb4792830b15c210240ae83cb107a28d43838413008a0be424144139e4a0c2c36143cb95c22b7417c86c2865b0a8c16743099492021c18489cd02ba1eec21f86e1077e08d401a80d9029210f4158875707950c260a782a3015e05542f680e30f9e038446e8add0e4a22340a2830885f32b8401c803f029a0ce4161859b00f21502167c14f015e0cb402285ed01c10a76161843681eb0b0c03b40f19492053c07185ed0bf201841d88424814f2b943348f25082610dc0ae8659029e038c56e402f85222b6448c891712223c94185891b11fe2b842048869096e127c25785710aee18bc1698ba1005e10ac37180f101ea092c572402f814e0a4479284b7093e12bc317830b15c210242b586690f760abc07180af0bda021c2128add0c4e0cac0d982c3005e219a053c6e3137a108c2138a49010e029c79284b70eda2b92053c43f02a205b4053891702aa122c3018297055e011456e876310460ba440987570cad029e0a682c30b361504199888d0f560be44a8809115ca05443c6824b0aa611a414e8af1014e0b3a21fc02b00661a92215c0ff01f2092c57243798f7602bc52480e301c22b740228287047206cc2a180a706c22bc41bc85f8884b0cb402280af0b55021e57082c50d3e021c2a0441595ba120c51a8ae2863b15c425c42c1863a053422682c085a71ed455e889b15b10b0616082d288270b0c18a440f898a1b0a202c1f70fcd0ff6213840e87f320945c5882087ef19a433383fc87eb0fd457343dd95ba20f41ee43f5806e2e9432643ed95ca166416a877c87d3020411843bf874214f423243838e8a10d43ac437b9a0a2b7467884350c150dce4b3896b15e50dbe57285590d790db677e84f11e1205c20c8c3e90b0e064420f8e58857f0afc16943298b121632193ce8d0e090c262cd814c805f00bc184417384c2098c0b9837306f6054200cc4c5002e006440b425d82ce0a7c12e43198f52053c2c987090b8d0c5e428885f03ad01b60368ae686272b8435f83be85ff352430e8d630bad0b9614881f910450b3e0a883390cf90b26057836884f7081c2968d0d0e8a352c1b6889902b5069e1be8339034d076e1f681da84eb2b6c047888684db053418e85c0848714ac31c852907ae07c211ec631087d079e0f3843515b908e60fc87a90461082e6a08d5505e60fa20c5cd411aaa0bcc2aa41719de608e20b0c99708ed056e103852d1a1a1d1427b82f5047a35041f682f3108d0506208827b1e35025e2d384c5097500a618b802880db1564141402d84e60fca014cae304162b64014802c80cb2b9c222844903f219ca016cadb084e01645738a83012e137c47f803715ca059c14f806508ae113c22684450bc607e437f815b005a090416a835c80cb2b9c54188ff012e01b44e68adb006e0a7c57282a102ce016441e8ae709be111422485e303f219cc240807d0dfe1f9c128815b04ca0b5c0be808f005a090416780a302c2074c06c878509c500a61058ae715b206a4571820b15ce2a0c04b818b08ae0b242b9844503f211242e48ae502ce1f9c1508aa1153a2b6432d883d04ea01b426f867302b6098c1328241059e09b4014883d0cb6090c571826d0da2183c0a08a3908fe0ee4440870d00c900a6307847502e20b543a1833906660ca4027849b0052074a167c4ef065e0ca4202836e8593082c47f8ae68317082c57384df012e2b6416482e505fe2a8454e8ae315ca0b5432d818b02ce20f413a859508c206a43dd87bd10fe2204339814f04c60ce42e7804f04da01940be860f14720b3a17fc3a715c50b961058ae3012e0b2457384df09020e9a164c20b11fe2b9a13ec2af0889082e2bc820a84eb28ec31e420b84162b64571827515b60a7c02c81f7107a137c572844b02ce156420a827d00fa09ac0ad82d7014600b40e981630f0a0f2a13acae304162b640fb806d09be2b942258167054206942ac873d146a105413e87e708f61d1c19e827509de0cbc19484c1097a10142378797013206a420e420b95b22b8c2bc820b107a025c1648b8d10450b26105883d012e2092105c4df0cd2196c3338adb03de109c3fb839307220fe4105844b15c9082e32d8adb0cc6198425d8397064e1704426814c83f70b541af835c834f022c2d6418b83f22174410417d830a04e62cb81d2823f17d43f28644812f025c55e8ae6812f2b0455e809715b6109c18b83d7023e116422d8ae3086e0fcc40287f704e628d40aa85c109de2b6441e8849063207ac510858f05ca120a08fc13915ca025c56d811f15b20c5c1eb8a1d1442137c3fb84bb012e2b6c213866907f22b8c19385c104e605741fb411f823e2b8c1c8843715b20c5c1eb87f7141e))))) (q (q (q (ReplayFast.packedGroup 6 0xd6a1a0c5ef06810de60e1834286e727341ec43139a0a10d4189436d85fe1f0a095c13102561dd21b4c017003e00d202ac05509fd03d6419884315e500ae07a802a84c3098474041c788aa071a12cc9bb08ce09621aac54b0a9a20ec713415982b22b6a1a9c20709ed04de2f788650b5204da1a2c63f068326ec367433d8ade15d45784333830621e2196c6630cc21c9a192c7b709550c7e0de86da862734343a240c991fe178a052c0c1018a03243dd80a48623087c48d8517088d0c26361869f007e2292181c5ad0b390be62fd85d10ea90b8e524888285b735846bb42d39a2e34643c7879515e509163cd8244859f032c06687ee83db28d4515416d95b607b4217809102d90b1621a8adc80330d4426280190cd6054214ecabd07d50a1e3488689069106c65738559036100c60188ae684a71894129427d95ba28d42e78482846722a4119427b8e221d52136c2c5080d08de11b8ae684c30dcc741425982a60e042f286ce84a71b444b188a2847b112c11e40e78f7e039a0abce230c22055c718405f95ba00e402f842d0911092e0c483110c0509162fb868503cd08de4e68236848710e4001802a810b2af4042423d898a0c0c30b4033863e00ca11bca85035d025e18580968213325c0848c9484672b042cf4227803a194a0b2c25304a1055e308815711de38ba09ec8a7027900465738165073d003e008800f0be217bc413860280ab081c02a422189e6105c56e421f8abe2b92108c75303860caa02fcadd0072017a068c0d3019603441a242098606203a0e4c1c91a2e05dc0ce8cf319e22cd468c41db8f4a09620d3c013034d056e0ed815a82131b6408440ef81de2b720cfc19f15cd014622580508297088413d406395ca057c35480630295028e051826c823f047c57040ab919a02aa021cb9b008502ee06180ba814f1ea405340b7816e2b9a102c22715cd065e0cb8ae68133026457341f381a6184a04fc09f15cd07a626286f083ab11540ff867483632b9c16d84e6835f2b9c2328ba1088905fe1718ae681132404044402b80563a020bcc3250eb105c600d801703cd0076010801d03cd05b6430885904a1051630c823c823306bc56e40fd83f20e8452e844281eb05b421c40f18e1a065202ac05506f5036613e8ae68153046407e40a7957a1972052c7170e06171a043c85d055e1d8a040c7a90b9501e678c8f4f0c8d019e42f85d480c309840ea817e80a315e42ac82fc80573a0c1e981788047008c56d802b157a21743dd86e115b100ae0118f250056131456e8adb05ee2b62015c91700462b6c0158abd06a500be56d838102a618d4217402b8056008c56d89171232053c47f8ae1157a19b442e838d055607e4148835115ba14ba015c8ff12362b842048f250616021c48b8919029e0554571802315b60144161837d005600bc16181c315b63c9420483a100c2006456e82f715b101860aa837d15b617a44e68f250cda21741558291101603641a08a1101c22b6434785b2805f19b442e82ab052200d400c8add005d00ae48b8919029e008c56d89bb115a181c4a5802a80a32b842048f250616053c56d832b008a22b41b4402f85ee2b62015cadb0bd219b41cc402392223c94185891b11fe2b8420488690af218bc5d08ae3139a00ac773802280571ea45428464804727346348ad91232245c4888f250616246c47f8ae1081221a46bf85791e9e12dc24f84af0c5e0b4c5d0802b11fe2b840118211010201ec10f8205005d008e14889cd05a60bcc6aa8c69040e14b40bb8d411a9a35846bb800b0a7e2444792830b123623fc570840910d235fc3e1822515b2246448b85791e9e12dc254849f095e15c42bb862f1d2e39645d08061137a2c842118427069a39b470d8a491c0e021c2c88e270a960b7c01189cd122e23fc57084091742246c2f885ed052e0abc0ae8763077e1d941de87a1058612b456e4023804629243dd82af054602bc40386c701c22b7402283af0d860ce41bc40238ec60efc23283d5104601e4430885f10a20c4c1de8a8114fe320415180eb01f20b0c0ae8c95029a014c019805100460e0c19c8d050d861b7416384ab1c62237c7078e3d111a24f471187dd1d062b9477e86111cf215941258e611d1e15b41228e750e5602a40528e8b0d822bc43828f0900ce0a1c2c281711a2e33c40f4407995c20efc41183bd05460b0c0ae814d0916180c0228add0e0e1052030c29115b2246448b89111e4a0c2c48d88ff15c2102443484b7093e15c42bb862f0dc60fdc2b582af0bda0abc3dd842502e60de2015c06103f21b841df8465014e03c453f8a8111fe2b845d0891112361024434862f139a07e41df81f303ea0bcc6aa82070a5a05dc6a08d4d1ac235dc005853f0f86089474b8e5910ba217c4288a491902381c2c8802b03f22b84204876903061e841be835505860f12015cd051a1a0e0c36e84ab1c1e0f8c71487dd0a960b7c77e807911fe246c4888ae10812021c74b8e590586166c2a0804100560ccc446860d02a20cf41638e6d02da386c7188e791c4615a4308856d1cc239d4748872b0d8216047848f1d0486104478c8f051de21c147458e83087224ec3af837280f310dc1fe814d0dc6386c3018039137a388c2f880eb0d8639b464a82c71cf2015427c8e3111be15a40c581a1127a15b42838e611d06142c73a8e8f1d16) (q (ReplayFast.packedGroup 6 0x13e212bcac104ad0db61b683bf06f110be64b86ed19291006524871e832f320420040138026065a0acce1b02b1100602f8400885b38447118130804335ac1338d68803f008400f87e28857032c066864281ab034c06a8642884b381c1f1423795ce1ea411b442384f225b43ad4373957a0dca1f7c72b1ea20fba0b0cac1107228cc0b042b18e120ac207bc4d90896061407b4139807604e220cc18304e5105e45083e0846f2af411b438d9aaa0e3220ac7a50d2d104e02f8610881717840c741eb95ce112c2bc8030802b2b6c21b81eb0299004e00a80130c9e009a1fac669104508d62138234860f0c1c2cd43f1849a255a1f1ce0f06f50e362f083e282f310340bc437b86d20dea166c7a315cd017600b805c844f115c24e877907b1056618f880d1c0e09e41138750818721740ac40c18182030c1c640c79a0a0b3427c80c687d723fc53e43e99aaa0bcc34c424384863bc21f3cc8103310f8e6ae83e185e61f7a1eacd41073d05fe53f817e869f398c28a42578ce20d3a0fec86110ae095a0cbcae703fa065a1e5c3530b6e203470d827900be1d421a1c62108120d0a1e4c31f0b6e1bdc08641fb89ca016421381fa857b0af412d40e795b617bc0738158878b2b740c284c503b103de26280f6852f2b9c14b83f486e30dfc1df83708627081c1898cf28787098c1f442cd9a0a0b321bdc0a106f60efe41d8e22818f178430a8258818b031406387bd00e10ee60f486c2840f081c3a2875d0ee20d4a04ac095078611d21d7c2a301c507b61eb857903d90e7e45082f30fbd090e38282431d150e665708a9709610e36151883d07c10e2621985fa87070ca430e41878ab207dc0c3438189b205f20c7cd5505e635741e840e9831e1d143ae877101d10b361668d0d0eba0c4c67980e8861314d4184431d86460ca429c861d0639014e166805286f738fc3ee43799c7e21da1b8ce3f0ac10db671e887686ab19fc1aa43698cfe38a21b2c59106a907260e48d4c866707246a7400b8392002a0bbc1771a990ca60bb8d4e864705dc0054221844213f218fc22109fd09661108d4a840f081c27d41c1840e14b20c7c18f09f5069e0e0831e801f0c34007415b802e069a0a5c14b02b503be0778ad88177030405d4113817a0962052c9d5014900ce05f803281cf044c07343098a720c2218ec7c30fb50c261b687da85eb3554179853e850722b414142cd831e14b2147cabd139a0a22141c5eb09d509d66aa82f305b509ae39d8a2c84b30e2442741eb95b6109c0f5424b90ae17fa11ac301112d07ae56d805904e906c637b82d908320f920cdc68307ce3c6a0cac3290b49062e0d88ae682e3345c68c81710f260ea2098c6a10c2104b609681310771061e29e8579089614ca0bcc61110f620ec283411d95ca0b5c3be410387120e4c3978ae082031514147840b063903de1858579097503ce3dd885480bf325c64a86f70dbe1d6a02bcadd146a0652003cd5502f231a4103852d02ee002c6a785390c3a20dc41e8b7b0dba1e7c1128379000e0f5c079805715c2395c6bf84ab0cfe107c7928e6d06aa0b7c7a88e071c1e0f8c1b28ee715c62b9c0fb8cf315ca3bf41b8811d10763c4478985f50c221adc502840d0702062c42e852506820bd404884f7059a341202bc837000e2b9c1c381f7052214f4079840900be03dc1eb81f7149204042b78575061e14f422b850f00ae0f643bc830902e608d411886a9033601ec0b4832b0b720b0c08140f780da2b9202fc00700be2b9c1c383f1061a0c1c427814d0d5e0754572405f800e0f5c57383870a7a07dc079805f0ef22b94036845707b1017e41b840915ce0e1c0fb82910a7a0d441b4883d00be03dc2ac8ae481ef0a0c07b8ae48207060c0a641018e3e2b8a07bc45508a6166421b884e81e715e4573400795ca2b9c2ac81f715c6001c5bd8a4910ba061c39487bf02d21aa413380f302ba095422a871f0b5e139c08783fb015e2b841ca83a102061d1c12c40f395ce15640fb8a4910ba061c39481690d521efc0038b7b01e60034047826b04e603dc1bd801081e72b9c2ac81f715c603cc0aa810115ce07dc57186950da61a2c0cb8ae107f609bc08b824d069104061a0863b07920e5c08080f704960fec08b81e0830f2b9c0fb81c7059a023c0c180f395ce09cc2cc81a2800f0de441b8d5502f21b7441e8c69040e14b40bb8d4f0c3a002c29c88151afe001c560881515ce07dc5bd8a211432061c572855907061fc413b825508962b8c57083a1072a0e443a381eb0c0e223435c87bf0bbe0e044a68340800f29243cf8225095619fc1aa8e6d000e1bbc2138ae51e4a2b0457381f719e631a41038f510ab20e0c7738ae11cae107c16f8e070ac6383c2b683e30fba39e4747872b0d8213d477887051d1639d47308611081a062c19181f70be6071c16682f501e60cca191cd050e5213dc0b482f50d52098c19140079cda2b9470d8f2515ce07dc7a885590f1a0e0c5718ee715c2395c20f80068647099c129810c800f3bf43cf8225095619fc1aa8e071c1e001c191418795ce07dc2598187031200c4572438395ce15641eb81f704090dee10c833a8363112c0d843799d2e0de43208ae086f32b9c1bc857915ca027c22b82331d2d0de657381f7032e2b92002cae106f200120bcc179107a33ca0bcc179040e31a21adc2c9015e) (ReplayFast.packedGroup 6 0x10e46ae87df08ae089c773842505122b74679803906a61b0c19580eb02e63984354823108c60eac77e8f111d0239b473a844101f208b20a0cadb0cb62174573838714920b2c12386330575004e5738013013904ee0068ae115ca2b9c29e87f0801b2b8c0068a49110a3a5c7038e1b18d207046a0817706260bfc6a48e591a0a0a3c67983531afe1f0c3fd8ad904960bcc6aa8d5d0fbe2b7455e8401115a229c0438c810342119c730801d0a2a110439583230a92113c16f82af0ec6214442f8373146628bc7928e6d04c204ec6bf8e1b15b2092c23d8d55015a0bcc6ae87df085a398473a870b064e3a0474183d3084504ee289843d0b0e083477984451dfa0a0207fc65b10ba04ea03fcc6915b201fc2db400d801a2b9200ecd0518d20d4c1798d551a82007203ccf1d00f103d63298476803b02b400e400d801a2b8456c8ae300a222a407a40f99c36350411d82951d023a0c1e9851312da1d6c23c40f5922226c43338abf132226544ce8a49139a019c5168a2f01fe20cc07c80f481ff2094428865501f30a4c0bf400d95ca396463481c11a8205dc189800d1afe0c2417f87c3089e0b7c2bc83d71d2e2b8c6a48ad91cda381c0698d5505e635743ef8425087a03e46788cf3107a0bdc0628adb190206847308e7508821cac0ef820d1dce3bc4222824308b208fc107822b0a4203fc5248a35071e3a0474180af12da25a4052870705f2054a07fcad905ee3204062883d086a2b8c0698d7f1cb2386c6a08d0518d2008c52489cd00ce28d41c780ff115a229c057858701b20abc17d82e90e0e144c5408a7f0dce1d5c4288755049e19ec13c8c97079503e67368e5918d207046a08177062600346bf830905fe1f0c22782df15b20f5c2bc80d305e635246aa8d5d0fbe109421e8e071d2e34141a980eb1cc239d4220872b041a03e411c8e811d060f4c4b6875b1d023a0c4b6896900d22b640698d551afe386c68280ff02be196c0a042399cb23a5c0068d7f1cda381c56c83d70af2034c6828c6906a60bcc6a083131a9235546ae87df01d6398473a80f9038205dc17f87c3084a1104184844f05be10f4395820d0472320432d885d0276050211ccd0518d20d4c56c8ae301a60bcc6aa8d7f1cb2350423d80ad01fe161c289801c83bf34146348ad90e1603e420b84f88343386c70383131a9235743ef8e0f1c46341430881a100be13e20afcc6915b22b6c64084170321050652488550f7a176a09dc6350da20d0207fcef3088a3bf42c18f051e3e08fc1078141045503e670d8d410e160c9c7408e8307a6144c4b689690eb601a423b40eb9c36381c7078e2305e635546a0842d03420b141f440d38f6a226a056c2f31aaa35046348ad907d2203403fc5cd063e0f2406983e4804f35040b885b705e62032006c2b715c62b8456c824b14922af409d8255098a1024185810110d2077c0138189017e00cc006803905c203fc07580f907720cac03f8173073a0e8c1d280ad04720544188815e82772b6c32d80f30275057e0af8164856f2b6423d8ae2835b0adc0d6447b95ba292455e838f018a22b445380af055e0ba438386e10eae015a23cc10d08ef0fa413c43cb89f20fa200ecd0508ee00741e544779c36341413c886f0795105e16c842f005508861f084170c2a088223aca35145504de057813688b33bf42c144438bda0fb2005c3e500150a062c182808627070418943338666187203cc44300f1113615c8464856b1594308856d0afa398415a822f08990b1e16388de80132a84004444d841e1cac22644478aca1c2c2b68ef10b063c1478f8458845b204478e85210aca1c2c2b68ef1088e3c14116400b8336002a238cf1307dd11be792852088d710440e4445b9dce17720e4c1c908b5118621682d19cda109407d872b041a3984230407d95ca059c2ac82d100fa20fa233c70f06d91196387837088c33b9c22fce6d1dfa39d4220872b1022160c12184588847108c28942439dfa2b9478e8f1f1e223c4c2fa8f05091e090a058c85b016111760ce820e88b3078c22c445b833a07c2074c43d1cea15b4220845a80a703a4316805288b715f4395849287df158c07d856d07dd116622c81f0889b204422644598a420672227ce0706c9113678e852104550b7674582dc8893162478d444789e21602222c4f11e15110e3608580888339ec748443d9cf2159a191c3230a710ad67a78526847f3d3c295422b9e9e14a20f1cf510a4d07267a8852a833b3d44294400b847e07240ce8d0d06a61d746a488310f861fec0508e791d1e1cac3608f091aba1f7c7078e230c22398473a8e8b0e0a3bc47828f1f0822169400585390a920d9416f85630ada160c17381e3056a3dea0f1c1e30c5e08aa006c00d1129030e0618ada83f70c040fd415b801a056a1f6c6630d890c1e1c283068183030456c422184b20882080c4c3020102ee45680ba84b3081c12c430d90b2196c21e4013861a004a0ffc2010c95014e029874483030b7c2b2413999e603a41038c8101da31aa08ec059053e2b9408e80dd82ce037208ec3ed15ca04740b3855909ca06040ff8138823b2b942cc811d029910fe045825a82af14040ab443d8bca1b4c1a2426d881209b221ccae7022614f416641978c22065c09842f580160bd2219c42d086618421dac881076910ce02f8402877f21840ed43799902))) (q (ReplayFast.packedGroup 6 0x42c77e8e6d1dce004c72b809719023a5c792841f1a8231a41898d49038205dc17f83231a0a011c70385491afe1f0c00e844f09f20b7c37b82d90c1a0fba023c00d15c6008456c800b15ca042c63481c11a8205dc1898046812f292432d89bb0f9204da023c6411dce004c72b8e971e4a107c70d82ff1afe0c243e180251c46381c70740259dfa39b422782df0ac60fbc1688f111e2617d41c58610804331a40e08d4102ee0c4c17f83231a92063c112844f15ca002c56c800d15ce00842bc81f70316395c16f841f1aaa3574179802515ba10d46828cf106a616dc45584250aca20f457183dd089606942ac84e907421d1c7738e1b0c8204d474b8e6d0b620f940a9856d01f61e34703872b0ca6383c71186111cc239d43858ef1088a1164121846b01fe32046bf819a804b2b640068ae500162b9c0fb80210af2112c0d28ae30316156427483a10e8e09542628ae70af215640fb844b09d214ec1d081a5016e09dc0c58a490c820c2c1c883930fe607ac04b800f0072009426784d503860bb44b180470bf604bc0d940478faa1dcc3ba8adb10c205a421b8193008e2bc2010cae518d207046a0817706260bfc1918d49031e08942278d551aba0bcc006841f15c6002c5738e1b1a0a2b647928a490c823a5c77380a507ae35fc3ef8e07057211947078e23013e39b4010409f95ba33c421a81ed054a0d4c22b8197013e119c72b85650ada3bf47038e1b1a8203ac730822f0e56204422c81e3041e06742908f1d04863c4478985f502e2145430d80f4800f196c42e80070e7d008670d8d4118d20c4c6a481c102ee0bfc0c78d551aba0bcc0058ae715b2003432080a51afe1f7c15c8323044a113c2328ae307ae2b947738e9714923c9468280c906a633cc0f682a508ae2b6c6408efd013e068427c8e57004210bc16c8e61075203a2064c00b15b200343208ee71d2e107c70d8d4118d20c4c6a481c102ee0bfc0c78d551aba0bcc0528d7f0fbe0ae41918225089e11942b1856d15c60f5c7038f2501d6119c07d872b1dfa204422c81e3041e06742908f1d04863c4478985f502e239d430d865307d222ba052ce6d1dfa002c57381f715ca15641028e571a8231a41898d491aaa357417981c102ee0bfc0c780a5084a35fc3ef40a598d207046a0817706260bfc1918d49031e0894227800b15ce07dc56c800d0c822b942ac82051cae0b7c7738e971e4a35546ae82f3083e2b8c70d83ef01f63c4478985f50e56186c3298811088e39d473086111c46381c7078d7f0fbd01fe1798d7f0fbd00863e184250fbe008202ec2f307a101463a38152803b32041cf8221192e325437b86df0219002e56c824b00162734571400b95b2002c05d800d15c6007409e82ae803b002c06780cd15b216c456c86e7001a2b8c5418abd07d6087c005842b18d207046a0817706260bfc1918d49031e08942278e1b1c0e1fec1bf8d551aba0bcc56c85d9085e032c0668d0510c2217464080551156383c711861108ce014441e8cf31afe0564731857f088239b420f8641035e10f4105823b1d2e2b9477e81f705ba083402e887d01360072028cd4118d20c4c6a481c102ee0bfc0c78e1b15c6381c3fd82f31aaa357456c800b085e21746408055115610ac7078e230c22119c430800d15062af41f5821f06460894227837f019639b420f813d0c8206bc21e80fb1d2e2b9477e81f70e560174106809b08560bcc6a08c69062635246aa8d5d15b210bc02a88ab1c1e388c3088d0509f217646bf808507d209e47318e750e1621f400e8cf30f02174451a87070ea9007678e857d05e635546a081911de60a047828f251e3201442088e5705ce0a2c107400b95b2092c56c800b15b6292442e865b05962b6c42e86e680172af45248ad9001a2b8c54189cd085203845718ad9001a2af44e6842915062924430800b03f21ef43dd881b03c202bc23d84c5145a28bc5198ae501921e3402e88ff027a0c5c15785ed0e9617e41d8840f02820cba005c85d1902214442f88611a8231a41898d49038205dc17f818f1c362b8c70387fb15b2003455e89cd08522a0c1918225089e35546ae82f3149234141f5821f15ca11ec03f8ae3157a2b640068ae508f62a0c4e683eb043e217464088611a8231a41898d49038205dc17f818f1c36381c3fd8323044a113c6aa8d5d05e634146bf87df0342119423381af11fe07dc028805d0f1a395c3f18e6100162af441e8a3505f6031409d80a505d21c1c3ab878b0d021d52005ccf306a6007428a84411cda107c3208747087a144c07c8e971dfa0b742c3820d10fa3bcc2c18f051e3e3b9c224841105ce083c0ca85f502e2002a03fcf25110a0dcc1478e97145e28cc679835300fe22ac2328e0f1c4606bc0fb805d0f1a1f8c30884671afe0074731841f153a0a4c2b2822f1dfa0a144d5872b041a39b473a870b10fa0a042c381910a26079c0868e5704da0dd415640e18dce07e43de87bb03c204ec0578add15ca03243c688ff027a0abc15185ed01c21d2c2fc82ab07661a8c1ef840f0f1505060e182ec827727340578a350e9d0036572800d15c22b640a08ae3027629244428ae115b231a418981c11a8205dc17f8e59001a102457383871d2e3c9429e8d491a0a004c1eb85750ade10040fb8d7f061e22b445383090f861e44703844f1aaa0b7c179855900da) (q (ReplayFast.packedGroup 6 0x29fc4f689e71cb20a147738f13001205bc14b40099aaa063c1798d5d06ca0b7c6bf8763010e1f7c4288c811c1e093c13081e506d203e4056840c800310240c88ae315ca2b9c56c830b0012002c069816700322b741e284c504aa006c14f811303061cd4124814d139a2924033800105860c1c15f8407111a0ce40118ae70cc60fdc15789bd035e1b8453f8a8110a21dac163402380460d5c030829105ca11a4355402384aa044c0a682490e6a2b9c086807703f206bc1d08a830081006e0048ae715b22b6c32d885d1376030c153863b07f620943dd868f06b500660c8800900162b8c5738ad9107a031400ac9cd146a004c3dd84dd0ed20a32004c009002a2b745738ad9018a2b8c3318593146a004c00bcadd0f761374383834b0dc100560048add15ce2b8c56c8305018a273451a8013815e1d3a004cae50142095400481130035002656d80d3032231a40e08d4102ee09d400a83131a92063c02e82251a0a2b9c00b8cf306a635546ae807f06aa217456c865b098a0c2c2048ae31dfa31fc175801900560ea401281f90f7a1eec6bf8825015a0a44708835106d20dc402381f910ba196c412829106a22b9c3dd87bd122226cc3358035074227340048363153a217432d8825108620cc009899515e6195401140479d2e3b9c703866b02f200d41b68e6d019e03ec2b6872b102201e47828ef10e1639d47308e59076e17bc09e80af041216aa012cad90cb60fea00dc5a70035008e520826a803313141858818802f0bdc56c401583222b9c57180d3002a0f1456c8ae501422b740c2825500362b6c32d885d05d60ea40158c69038235040bb82751afe1f0c1798d5519e6081c6a48d5d0fbe31fc40080ad1c220da4184835506e213140b3830b08123bf400b83fb104a07e4148802315ce27340b38911003219ac2f88339070204bc032402386ae3a5c0118ee715ce055415781951cda0db42b180fb0ada1cac40880791e0a3bc43858e751cc204f472c4023829a02dc1af826c8037044c431401993660e6c335809104b5005e42e8ad90cb63b9c0c88c69038235040bb80d304ea2b9c571801515ba35fc3e18cf3040e0c241798d551a9235743ef83550616061426289cd15ca095408083c50542135c050836708123bf414f829b037a31fc40082eb036602b401583a9007238441be814d04920da41b888250522011c1ab801715ce2734488866b003200d40ad83a10bc5005e74b801700362a0c2f1866b0049006e03d8ae502ce020c08182170bc616b404a808a802f2b9c47f80231cb203e4703840c802b2b940b384d701420c2c56c883d032e005400b82f715b1005e56d842700b207ec089810703a61e1400b8adb04aa10dc0d340178cae01142e080a306fa1cd406a401595b2065c41e816709ae028400b801b009e05f400a82f715b1005656d8427020e00cc0e9837d002a1e140b18a350369065e14f81a915b5034e57380d315b106567038178804b05441e1815b076e150c012814c82070e84081808380f607d404141939282251446e4191846e2b8a02ac0551019050e422814281672b8431481ab016609c20c5ce0707c500be7888f130bea2814017417f827a07420afca3507b1056610884b082972b74422871a81430b0c05041498efe1e0c1c440ab914e22b442b87270156002a029c0530625050e3c085d104f5050670d844c816326e4058413790fa160c09b813b83c614840e483d708b904de22d8f1e82631c7426e40eb87c6033c73080ea825f0e841e1410d84aa044c15e8249058103560a182bc81430e1418a401f81420f8c00f80d50a4a0e32079cd5518d231fc12c80f281f3028415a408b8116054207acae103ae03d202acc8100a903d61ac84a0818f31a41898ad9018e178464b8c950dee1ba408640f39aba0c92075c0fb1cea1cac10680e081d320dc3fc80b510520cfc33089d10e2a1d9c38040e18e1621f42c181e3041e06742908ee70485033e736843c80c3052403040cd817a02fc2cc408384620f0404183bc8197071c20c40c9947e183a02fcabd01e6017c42a40a599e22b746408413014902e655e87bb104502de21f8150814b1844098801f01aa09140cc4097907a1bca02fc7bd03c101760bb8322808f0a4441e81b6804b00e41b08334804302e41f74013922226cc1e680f30f7a10c2006c11f07dd002e571800b15ce003456c80210112011c56e801307ae15e420087c5015d004e0238add00420f3c5718ad907ba2b94085800d10ae002c57386410026009422580a4804b31a40e08d4102ee0c4c17f8323008e2b7421a8d0519e20d4c6a488a100ba08942278ae300422b940058ad90216003432080131cae0b7c7368089012e320474b841f1c363c947038efd0ff600940a586f705b2017c30680a11dce0fba012ce1b084a383c7118ee7004902961378ae503ee069439e87470f16054c4cf89a10c6e0cdc54f8aa70fea06b2023cad9001a002c5718021008e2b94573844b0af207dc0d182550216022442b813d06161fcc1c88273086e055413f8602808f0084571800d15b204f402383d7013f10044568790808f0084572800b15b20034320810b0026395c04480971902386c6a08c69062635246828047013e350418981c102ee0bfc6bf87c2813f109470387fb0142017c27c8d7f0441011e006802115b20224005864115ca) (ReplayFast.packedGroup 6 0xfb4514831f1c0e115c4e8839711560d9439e82a3009204141f182df13c211c2006c0010af62b840038add001200a457284e503f60a7c0b3842706022b642ac8ae303ee1e3437f82bd02ca06340018091111a2b743e2813d054620f409a840101c609bc46583f080132b8c0038ad907ba002456e8427060220f4570800115ca15640068629152e004c0fb813515821a741378035007a011425887530e8e02f405f81c302a61664198816b0031004e56c83dd15ba0c0441e8ae1000228d409a869d029609bc00b839511fa07bc05a400d9cae31a40038cf1040e2b7421a81c106521874682835308160c8c1128d550bc235746bf83e106aa0b7c56c83dd0012109c1808ae1083e000477e8ae51a8207dc1f48e1106f6004c55e8ac11d2e00d47738e6d004a3c94011800c8033018c120401795ba173c5708a970c5202cc258868110fe02d2009cae5000215640fb8e5718d2001c678820715ba10d40e083290c3a34141a9840b064608946aa85e11aba35fc1f0835505be2b64004842706022b8400c8e97006a006c56c8add146a273406280170025006e73680251e4a008c524801a804b0f745708add107a04d413781f7084e2b942ac844b04ee1fc439e83910f160bb420d8849038610dc0a3836f042e024c25181d480332b843208ad880132b8c00085790af62b640038add107a2b8451a874d07ba09bc0048629029603a447e802a80132b640038add107a00042bc8a350e9a15ec57080191d2e395c6348cf1040e10d40e083290c3a34141a9840b064608946aa85e11aba35fc1f0835505be0a946408f25083e2b942ac8d4103ee0bcc3c683e9001206c470881cd06f63b9c05285650ada3984012402b90fe0e6200ccae3000215ec56c857915c2266447d800715ba20f45728a350e9a0f743c5873d08ae057a003c0010032001c571401983060472003c00103ee35fc016800115ca001c00c8ac1084e0c0455e855915c22b64015841b109221a405e80bf07220b3410e814680572b94000800700322b041808abd1cda2b8455c8ab5084e00b454b802b027a292456c80350e8e395c634831303820c7468283330f86381c1b282df0c5220dc74b8559069207cc00d895d00d20e341a98cf30e2228d4060814902861fe43c587d1100604cc09480f51186131a01ac1a5019a2012015c00115ca00ac0fb402d98d20c4c68283330f86070418e800115ca001c00c8ac1084e0c0474b8abd15c215646aa8e5715b235040fb82f31a9200ac7368d5d1e4a1f7c1aa82df1492008c00d81a5100a114c22a80bf0059008e6aa8ae1083e3a5c57280010ab207dc3c68ee71cda158c2b68e571dfa31a456c841b1092381c43483e31c1e0e441f7845f028e17d47308263036205e404d802701fe0de200dcf2515ca3b9c570841f1cae3bf400d878d1e223c4c08f848d0006179c011401b83160fba00cc0010032060c08e401995c62b8400c8a9715b218a441b842706022b9400080070ab2006c01a8ae1152e18a43338161105a010c1fc831714821c7a01ac13d080222b43fc80e90dc20fd45198a2f100a0c5c01e401b95b220dc180800115ca112c11e87f303de0c6c411401998d20c4c682833305ea35046a4818f044a35546ae8ae5000215640fb878d05e6001c570841f1cae3bf456c8d7f0fbe0d5416f801b1dce29243208e971cda158c2b6802b1e4a10044678e0700320f8c707845f07de39842fa809b02f206c407f8054805708f43f9827680372b94000855903ee1e342138301000e2b8456c8a490c82006c22584d7047a09543f983f307fe132c15f82d706420d742f8804d004700640a840078002001c0c1811c800f2b8c57280010af215ec2ac8ae115b2001c200813d115a02d407487f905462e8c370886103ee076a003cad900022b940118007190215e46348313038235fc18e8d0506661f0c792856f0aea15ec570841f0ab2355472b8d41005600042bd857905c500ae0fb82f30f1a352474b8ee71aba1f7c1aa82df005633cc21a840114920a244678e0708ae00641f18e0f013215942b680251cc205e41f484f9192e325416c82f1024e04940a884c909a20b5402d836a80573c9477e8c6906a602b4708837b0aca15b470381791cc208bc39580e11cda39d2012cefd045e1cac0708e6d1ce9008e5718ad9000215ec2bc801b939a2b8454188ff0b3e019c09e83d9119622e44568a33145e0abc3a486e1153a214418b8655133e12641a486b30cf21a2c05c4009939a057a000cae7157a2b9c571800115c22a0c47f8ad90e8e2b9400d8595074e2a8454e8a8311fe27342f18adb0b62292400481670f7d006e5738ae300022b8447f89cd0b2a1eec3de801b15ca2b9c0008ae111fe2b8c2ca81f9150600dc4e685e30f1a1ef43dd8429074e2b640f08a49027a02bc15180d90f9e21b42f68627146628bc00c8023098a10a457088ff15b209041a380db03860bb41a183170d360aaa011c80703260ec417681c301b5006e56e8a3500250066046826303fa0c0a004c7bb0f7a07e44e68adb0cb62a0c09e89bb015e0b2415780d70daa05b436b868f0d2219540ba80c9145900065718ae7000200241478adc80130004573819115c627347928c690382350402e81771dfa2b6414782e30802019c1b98cf31d2e381c45388ad145e28cc10382af05fe35240d785491506)))) (q (q (ReplayFast.packedGroup 6 0x5740a780bb0bda21b43b783b30d221a8c0a9882b0c6e1f4c068401795b22b845718e071e4a002c1808cf318d234141a988571d2e081c6a08d491cda2b740008849100a00645458ee7002e0f5400e82d30cb617bc36b8344802f39b4570841f1cae31a410381c10652350418482ff0f860d9416f85630ada2b8c77e8e0f07c60fbc22f8f111e2605c47308a05002e05e200ccae1083e395c6348cf3040e07041948d4106120bfc3e18ad915c6381c1b282df0ac63c9468283531a923bf43a381f300d20f5470783e301f61cac10681370e1639d47308179002e3b9c1f7401795c631a456c85f5023e0f9418683e6802b2b6457080890156215c524813d00022b942868791080202ec33185ed10da112c11e88250ede0ecc34d868f0fe61a8c3f087d304de03f41da843a802723fc4e68a83157a1ad2004cad9106e000c57081bf15c604f41964005957202c2001c00915ca0004002829f03ee107413282671cda355463481c11a8205dc17982db00ba15640b38165080a1bfc57180dd0006386c570841f1cae3bf456c8641027a3a5c0078a35002615ec2ba85790ade1f141448d7f00e23c9414782a30f8608942278ee705be158c2b6801508ae00042b7857502e62d5c572816715b2060c0e385a10c9e0afc19c8597007e012c524806f0532048c06f80e5115a0acc05486fc802b33c41038d491aba1f7c21280fb0e56204407085831cea04ec7308f1d085a0eec04d802705e2006a009c0010006001457280dd00122b8c2ac81f70dfe059c202829f083a2b645708641001e3a5c1338e6d0f1a355463481c11a8205dc17982db00ba386c20f8e571dfa004c67882071a9235740c78225089e0b7c2b1801508963b9c792828f1afe1f7c21282d1085a0fbc01385f5013606c400d4015800a2b940048e6d15c2107c72b80031aaa31a40e08d4102ee0bcc16d805d0002156406e8ae315b219040fb86ff02ce101414f841d001e004c67882071a92063c112844f05be158c51a883d1d2e04f4133816501221e343f18e1b1dfa1cf40d28747002e2af456c883d018a005200bc1a3021e0e447738217002e355463481c102ee0bcc16d8cf1040e35240c78ae5000215640fb878d01ba055400c813f1e4900666348cf1040e35246ae8ad9107a09f4141870d190206c418f8d7f115620342304017802e00641c88ae509b21fdc09f803300f90066792801913a204542e18057090e120c09686f904de0a1c068401995b220f4570841f1cae0a8c0a780ef0c3e00647038020802f20f457080170e8e28d457089d105de007c24386250df1007e51a8ae113a20bbc26e85c300ae120c08d826f050e10ea00dc25306ed00663a38ae11e2617d408f826f087612c434889eb0905005e151888e802703dc0c180cb051e1eca007c26515ca059c2ac8add030611b40e380cb0b32053432782bf0672165c01f804b1492003c2ba817300de048419e84d3099211cc035832e801f2b740e381f70ab200c42998abd042e084c0f48118801300040fb8ae50002001414f841d15b22b84314883715c62a5c09e800915b200045728559000a2b8c0078ae1027a20dc14f87a9139a076c042400f82ce03740c18599033d002656e814b0e221fe41344005800207dc56c800315c2002c0028add00121e943d380af08861fe409e8ae28013001456e8ad900062b840058629106e0004572855915c60f7409a8a97027a052c38882690d5205a43e382a3029e09340a28050800b2b8c56c800315c229240058629106e00045728559152e04f40028cf30e22004c13486a902d21f1c15180e3029e09342da81450e8e02442fd8016800b2b84001813d00162b640008ae50ab2003c006800f000a3c94001800b15b2381c0048ae10c823a5c41b841f00022b942ac8e571dce1e347368d0518d20d4c189833305ea15240058e1b1aaa3bf456c8d7f0d0e1f0c640844f0ff6031c16f801f1aba158c1f783250bea05c470782d10362055a00bc1fd0eed003e002800300162b8409e8a4900022b942ac87a90f4a1e9c3fc80af02aa17b4200881d0ede05a4354819f08a611542cc843704e601cc10d400595c2000c09e800b152e002456c8a490c5220dc0008ae50ab2112c26280050e22004c13482550d5200340188169021e062401c800f0eea088c11481ba800b002457280010896131456c80030616002c2ac801715c2112c0d2813d152e292431485590f521e943d3831b0ff20a8c05787f302aa02ec2f68627097607ac0ac800503aa2484137812b08a1005e00b8ae1027a003200bc277021e1fcc2628255044608a4281803080271e941d787f8801b273455e833f077e1d8a004c00103ee000c0008ad915c2002c572855915c6001e2bc857b106e04f420088ad0ff203a434b889317460efa001c003001a001c0048ae50002059c213830115b22b8c570862915ba20f42ac8a3502962a5c38881f7028604d4354826f04d220b43fc80350055000e0068ae1000e2b74004802915ca139402c81fb00020a7c0b38427060231a40e08cf1040e0ca430e8ad90ab2350457181f705e61e3437f82bd02ca3524084818d0c82000c048818f111a00d47738c69038233c410383290c3a0c8c1128ad915c2190474b8d551a9235747368add051e04f451a8f25107a107c72b8efd15ca04d4524826f12ae26ec46c88cb1902) (q (ReplayFast.packedGroup 5 0x39b407d400d80062b6c57189cd15b2196c02f400b95ba28d456e85fb01e2054a004cad90006042a003cf1d08dd001679281e28007000c0008ae5000a0e1c0c3400595c6001c00280030002273400489cd0465002604e830f0c95001e00280090002001c28e857b00062b64204842706020fdc298400995c6001c00280010af2147c288851b0a1215ec0018ad9051e2b7420483011492092c0f48063103219ac1e18150800f2b8c00080050a3a2b642bc80030812001c04081ff061e0fdc0e58e6d0f521d8c430857b0f12029c6408661015e229c70386631d2e092c6aa8201149228ac03388371afe386c792851f0a223bf463481c1150a07b40048a33145e0c64006870919e604e4682826102d21d5c72c835307060c7423e803b04a23464205826901ca0e34227818b0c4632540a080fb0eb6026c201872b1dce10b413c834f0459002656c8001000e2b94002851f02ce0a7c288800900162a144e687a9053a245c2ff88930fda0ac2005c0dd0076107412f800e800f001400085790a3e144428d851d0a1215ec0018ae515b22b8c00589cd02ce292423a8add0786071c20481130306092c32785a10f1a0b0c0f48076800b000c000838715ca000400280030a7a00440fb4005800215ec56c8007000a15e45718a35051210044e788ad01d1001e57180010af23c94001857b15b229246bf8005022231a40e08cf3040e0ca430e87c3063a22746408ae50ab2355441b8efd0e3e221445388ad1d2e381c07480b505461fe41b28a33145e19a420a87c70f1208d4736885f0ed21d5c1308e1b1a0a34643fd8353071a11947078e23002607dc00340139cb210cc07540098af215ec3e28289139e224c15187a70ff20fe4057876b07d90016000857b03ee000c29e8ae315ca29241c3806d030e115c2298455078e221423a830f15ba102421c83fd0306002a001cae315c204f40048ad900060224002883d10ae004c415866305460e5c0984013903e038c37d400995c62b840018005027a2b6404b86630f2100160018ae100022b64571813d000a15ec2bc809e800b2b940008add15c2000c5718013000a060c0658009017a16642ac817a8013000456e8ae50306032c0fb8011034616642ac834d011e086412e400580022b84001800915c6004c56e8ae500160014225823d0fe615640bd400580062b740048ae30016005455a8ad915c219042138001002635fc0028ae5002e02f405f859900322b8439e8ae4803300641ca855902f5006600180091afe2b645708641000a2b8c09e80890002004c52480ab0016109c56e8015156a005c33480bf0602215c74b8e6d0e8e006420d886904e6) (ReplayFast.packedGroup 3 0x2b9456c8adb002207dc2ac8204802315ec44e400f80062b6c00680a715b100365728001001215640018adb15b22b8c0fb800d10ba196c007857b0ade15d45ab873f0c660a941488add0bde26ec52482a708020eb4048863b061e22b418180af0e02098c0b981170ef21ca43bd8167084207740e281cf036606e40ec8039040608540a8859900ea0cec1ed8406801f2b640018adb0cb62174175800d18d207043248c7f00a60ca4004861d064635546a085bb05e60f44112800103ee2b8c57285591dfa3b9c1028ae11cae107c2f789bb0c8200bc74b8e0706ca35fc3ef83e3030215b42be800503e2067400388110e56))) (q (ReplayFast.packedGroup 2 0x2b8c0068ad900062b6c000801100062b6c56c85ef13760024007800d00262174154863b18d207043248c7f00a60ca430e83231c0e1524570841f1cae3bf46bf825701da196c3e18e970f4a0b3c017836502fe33cc07983e303023b9c2b6857d000a07c40ce800710221cac73680fa8027003c00680030002) (q (ReplayFast.packedGroup 1 0x4002844b0ab20bf2001c001000a15e45718ae500020014225800315b62b8439e8ad90cb6217452481f7034a1d1c4dd80ff05d6002c07b80e6800b) (ReplayFast.packedGroup 0 0xa00042bc800315ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840008090000800840000000000000000100840200004a0000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840008090000800840000000000000000100840200004a0000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840008090000800840000000000000000100840200004a0000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 55, 58, 77, 86, 91, 100, 170, 175, 187, 204, 207, 215, 230, 235] 0x840008090000800840000000000000000100840200004a0000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
