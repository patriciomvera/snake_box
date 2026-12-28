import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19631461883)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1021fc3b86f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be3746d8cb)) (.fork (leaf 0xf21a432849) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023f44087d)) (.fork (leaf 0x1131a7) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32c4784f)) (.fork (leaf 0xd619431823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44a893) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c638a7)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc357f2fc)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d234464889)) (.fork (leaf 0x1b21642b855) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x110a1f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1b43584d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb2d5e2ba)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c23827) (leaf 0x107607262))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea1941a825)) (.fork (leaf 0x14227448821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd2d9e33a)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x1ae17c2b853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15623445883) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xd618c2582b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a233c66851)) (.fork (leaf 0xda19422825) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13a2544681d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcad8e240)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ba3346284d)) (.fork (leaf 0xc217c2b81f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x5)) (.fork (leaf 0x11518f) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3a472865)) (.fork (leaf 0xde1ac3382f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021e42c839) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12589a)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0xee17c2c857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf61b43582b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da394568a5)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe619c31843) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1322240c809)) (.fork (leaf 0x114197) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61cc31853) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc758723e)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b633c658c3)) (.fork (leaf 0xc21742a84d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023fc78881)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e639471863)) (.fork (leaf 0xfa1b42682d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x10c147) (leaf 0xb6d66234)) (leaf 0x17e2bc5588f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c69853)) (.fork (leaf 0xde19c23827) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x15629451883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13d673282))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xd65a5348)) (leaf 0x17a2ec5683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15a2744688b) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2b45282d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x103e00260))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xee15c1b817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d432855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xced96242)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be344678c7)) (.fork (leaf 0x1021842e859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x5d03a)) (.fork (leaf 0x1a228448889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbfd782ee)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee35c4b857)) (.fork (leaf 0xe21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x102a03) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdd5b324a)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 12 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c632c61883)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12781e))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14622c41803) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xde1b435863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345688d)) (leaf 0x1d22c454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de37c6788f)) (.fork (leaf 0xe61ac33863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x12620c09803)) (.fork (leaf 0x10f195) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c63867)) (.fork (leaf 0x1e61dc39863) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11f80e)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b21642b819) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc778bf)) (.fork (leaf 0x10e18d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b42682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb4d62234)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x620bc1682b)) (.fork (leaf 0x10e1a1) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1131ed)) (.fork (leaf 0xee1cc33837) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd4da2246)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba36c668cb)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e234467851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a2540e815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d239c54869)) (.fork (leaf 0xea1cc2a835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x121892)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3344684d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x4e01c)) (.fork (leaf 0x1a224447889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d239462865)) (.fork (leaf 0xde1ac2782f) (leaf 0x128649276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xd219c32849) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba15429815) (leaf 0xdc5b124a)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 12 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xb215c23817) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15226444809) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61bc3582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2ec578ab)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ca1d432863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xba1340e80d)) (.fork (leaf 0x1422644a889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x120810)) (leaf 0x16a2cc4a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3346584d)) (.fork (leaf 0xba1542681d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023e470881)) (.fork (leaf 0x10d18f) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1da39471865)) (.fork (leaf 0xe21bc3582f) (leaf 0x125643274))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb8d6a236)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x20230440841)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd85a9248)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ce33c63847)) (.fork (leaf 0xc21642b855) (leaf 0xeadce252))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2344580d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6785f)) (.fork (leaf 0xfa1b435865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb0d5a2b2)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844e899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e32c6384f)) (.fork (leaf 0xce19431843) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x79072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021c437851) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11e80c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433849) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xde1ac33863)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e638c59873)) (.fork (leaf 0x1021f42e83d) (leaf 0x145683286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdf5b724c)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a631c61883)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x20220438861) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d21a432849) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a453889) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c6384f)) (.fork (leaf 0xe619431843) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1e61d439863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc4581300)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b21642b849) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2744680d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1e639c728e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11a804)) (leaf 0x1622bc558a7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b635469853)) (.fork (leaf 0xee1bc33863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844e821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123896)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e324638c3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15623c45883) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee39c6b8c7)) (leaf 0x15a2ac5282d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c64851)) (.fork (leaf 0x1ca19422825) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc32855) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xcbd9031e)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3746684d)) (.fork (leaf 0xbe15c2781f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7)) (.fork (leaf 0x14224447889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13b846))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21a433865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ae17c2c857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3184b) (leaf 0x13683c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1622bc568ab)) (leaf 0x15e2b45582b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe61ac31823) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x19222424809)) (.fork (leaf 0x1422644b889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc7d8830e)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b633c6584b)) (.fork (leaf 0xc21742681d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023fc60881)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc35867) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb7d68236)) (leaf 0x17e2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1722d41c835)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de39c678af)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x124898)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x112a23)) (.fork (leaf 0x13a2344580d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21b43584d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728e3)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10e1d1)) (.fork (leaf 0x1ce1a433863) (leaf 0x131832))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0xea1942a835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122814)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be3446788f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x73066)) (.fork (leaf 0x1a625449883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x108a0f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc0d7a2f2)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021f43d85d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12689c)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61b435863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2d44e895)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x18620c21803)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61ec39863) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21642a849) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15e2444788b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x101147) (leaf 0xb5d64234)) (leaf 0x1de2fc588af)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1141a1) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc738af)) (.fork (leaf 0xfe1dc33857) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd5da4246)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15a2444688b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2c45688d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233464851)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23a472869)) (.fork (leaf 0xf21d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcdd94242)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c658c7)) (.fork (leaf 0x1021842f851) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x5602c)) (.fork (leaf 0x1a224446889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xde19c2782f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11d88a)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee35c69857)) (.fork (leaf 0x1d21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2b452825) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdcdb224a)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 12 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ca33462845)) (.fork (leaf 0x1ae1642b817) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61ac3184b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344678cd)) (.fork (leaf 0x1ca1b434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xda1341680d)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc9d8c240)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1742a81d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c470881)) (.fork (leaf 0x11218f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xfe1bc35867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda19426845)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x114a27)) (.fork (leaf 0x1021e43a859) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd95ab248)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b232463889)) (.fork (leaf 0xf21642b855) (leaf 0x12a824))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2744888d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x116a2b)) (.fork (leaf 0xda1ac3282d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb1d5c2b6)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x106605262))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda19416825)) (.fork (leaf 0x1822844e891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c6588f)) (.fork (leaf 0xe61ac32863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2644a893) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c434831) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xc2d7e23c)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b23544c859)) (.fork (leaf 0xe21a432849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c440871)) (.fork (leaf 0x1101a7) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdfdb824c)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c631461883)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c698cb)) (.fork (leaf 0xf21a432829) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023fc4087f)) (.fork (leaf 0x15229c52889) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1c61ac32863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2744c895) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c63867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc3d802fe)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d236464889)) (.fork (leaf 0xc21642b819) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15a2744680d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1b43582d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb355f2bc)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1a433827) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844e821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0xf21dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214426849) (leaf 0x123816)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10f1c5)) (.fork (leaf 0xee15c29847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19623445883) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61ac2582b) (leaf 0x118629450))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c678c7)) (leaf 0x1622b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ca1d432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439855) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xcb58f240)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19a3144684d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x85)) (.fork (leaf 0x12223c46889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbc5712e0)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xde19c27847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdb5af24a)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0xbe1642b817) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61bc35863) (leaf 0x115623444))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de39c578a7)) (leaf 0x15e2b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe61ac31843) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x15222414809)) (.fork (leaf 0x117197) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc758730c)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b633c6588b)) (.fork (leaf 0xc21742a81d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023fc70881)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1da1b42682d) (leaf 0x13a844))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1622bc1882f)) (.fork (leaf 0x15629c51883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc738af)) (.fork (leaf 0xee19c2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x102151) (leaf 0x124818)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x19e31c61847)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x19a2744688b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe21b435865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1d239c728e3)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d239454869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcf597242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c6388f)) (.fork (leaf 0x10218428821) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x72064)) (.fork (leaf 0x1a22c448889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x10616f) (leaf 0x13c848))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xc05792f0)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21c434867) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021f43d875) (leaf 0x1438d6))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12681c)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 13 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c634c61883)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12789e))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61bc3686b) (leaf 0x114621440))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de33c5788f)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619c31843) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14620c11803)) (.fork (leaf 0x1ae2644b893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61dc39853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11f88e)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19e3346588b)) (.fork (leaf 0xc21642a849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x10f18d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ce39471863)) (.fork (leaf 0xfa1b43284d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb5563234)) (leaf 0x17e2c45788f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0xce18c23827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1101a1) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0xee1cc2b837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd55a3246)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13a2444688b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746689d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1378be))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1be36c678cb)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c48851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xea1541a815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xcd593242)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe17c2781f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x4f01e)) (.fork (leaf 0x14224446889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239452865)) (.fork (leaf 0x1de1bc3582f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d80a)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae34c63857)) (.fork (leaf 0xd219c32829) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdc5b1360)) (leaf 0x37c3005f8ba16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 12 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ae1642b847) (leaf 0x128820))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19226444809) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17a2ec5a8b3)) (leaf 0x1762b45582b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ca19431825) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722844c889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x120890)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3346584d)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e460881)) (.fork (leaf 0x11018f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca38c52865)) (.fork (leaf 0xe21bc3382f) (leaf 0x125643484))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb956b236)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xba15426845)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de33c5786f)) (.fork (leaf 0x106a0b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd8daa248)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1a232463889)) (.fork (leaf 0xb215c2a849) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023e47b8b9)) (.fork (leaf 0x15a2744888d) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xda1ac3284d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x7a0d416825)) (.fork (leaf 0x1422744c821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21dc39857) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd159b244)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1be33c6588f)) (.fork (leaf 0xce19431823) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2102202402803004)) (.fork (leaf 0x13a2644a893) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021c437831) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11e88c)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf61cc35863)) (.fork (leaf 0x10d1a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e634c59873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdf5b736c)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a632c61883)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x12622c41803) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d21a432829) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ba3344e88d)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19e31c4784f)) (.fork (leaf 0xe619431823) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11620c05803)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc4d82302)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19e334658c3)) (.fork (leaf 0xf21642b819) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1da1b43584d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb4561234)) (leaf 0x17e2c4578a7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee19c1b827)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x10f1ed)) (.fork (leaf 0xee1cc33857) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd45a1246)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19623c45883) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1a233c668cb)) (leaf 0x1da2b45588d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c234467851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2744681d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c64869)) (.fork (leaf 0xea1cc32835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x121812)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x87)) (.fork (leaf 0x16224447889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3a472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21a433865) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3983b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xdbdb035e)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ca31461845)) (.fork (leaf 0xee1642b847) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19224444809) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2ec568ab)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xd219431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722644b889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc8589310)) (leaf 0x1722d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a23346584d)) (.fork (leaf 0xfa1742a84d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023e478881)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ce38c51863)) (.fork (leaf 0xe21bc3584f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8569236)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10813d) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c62ac51883) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd7da8248)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1181f7)) (.fork (leaf 0x19a2b44688b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21b43582d) (leaf 0x138840))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1101d1)) (.fork (leaf 0xee1bc34867) (leaf 0x105603262))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844e899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x140850))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x122894)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19e32c6388f)) (.fork (leaf 0xd619c32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7506a)) (.fork (leaf 0x16625c49883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1021c437869) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc157b2f4)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10ca17) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x1021f43d83d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdedb624c)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe1642b847) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61b43584b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ba3544e895)) (leaf 0x15e2b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1c61ac33863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x12222408809)) (.fork (leaf 0x111197) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61ec39853) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xc6d8623e)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b63346588b)) (.fork (leaf 0x1b21642a849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023fc7e881)) (.fork (leaf 0x19e2444788b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e6394718a3)) (.fork (leaf 0xda1942682d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x107147) (leaf 0xb6565234)) (leaf 0x15e2ac5388f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x14e29451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd5da4346)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x129822))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x19a2444688b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be36c6b8d3)) (leaf 0x17a2c45682d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23a472869)) (.fork (leaf 0xf21d42a835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xce595242)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021842f821) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x5702e)) (.fork (leaf 0x16228448889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc2782f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbf57723a)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be35c63857)) (.fork (leaf 0xe21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc2a853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc59873)) (.fork (leaf 0xf61cc3583b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdcdb2362)) (leaf 0x1141bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca35462845)) (.fork (leaf 0xee17c2b853) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11e23445883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61ac3182b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da394668c5)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c66891)) (.fork (leaf 0xd219422825) (leaf 0x130830))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2744a88d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da344668c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c460881)) (.fork (leaf 0x11318f) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3a4728c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x126645274))) (.fork (.fork (leaf 0xd212422809) (leaf 0xba56d236)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ba35462895)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xea1942a845)) (.fork (leaf 0x16a2b4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023c4768e9)) (.fork (leaf 0x1021e434839) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd9dac248)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b234464889)) (.fork (leaf 0xb215c2a819) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x10ea1b)) (.fork (leaf 0x19a2b44888d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846f8dd)) (.fork (leaf 0x1da1b435865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb255d2b8)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd259d338)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de33c6584f)) (.fork (leaf 0xd619431843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2744a893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc357f23c)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1d21c434865) (leaf 0x13583a))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023e440879)) (.fork (leaf 0x1111a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba15422815) (leaf 0xdfdb836e)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 13 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29ba1b6c89b113a2a121b4c83914e90d965148a2d15090d8e2568adf095d09d6675827519d90d864478b2711190d7e53487cd06a50d7653a8317054d0d6e26e8ae509bd0d66466893312210d5e46b81e486ab165c53c435394d224943554351895212c405884e903d50d2e537816b0ac20a4a185c37106150cee50e89fe866f057c1314335887e10ec0f5433383e229ba190c00913a228ac526431f91222c8c44a431d943a287c2014319940a29e218bc95312aa079218ac89f113207e2189ca2f14f1070e0e181e512ae255453c85a50b290c463578a68861f247448a8a84861b1acc534430b86de078a183ca6f0ed22c4c3b14305823604740f5430387c60f840f1430187be0f740f1429d91720a7217fc3b1076e07aa17ecef51e090a5614a8d5085f70a546a742f9852a353217bc2951a950bc614a8d48846b08d463342ed846a3192175c23518c50ba611a8c6085cf08d462f416f82de3162172c16f18ad0b8e0b78c5485bb05bc62942db82de3142129c25318750b661298c3885a7094c61b42d184a630d2166c25318650afe0058c2a851b0a345ee42bd851a2f6a15dc28d17b10ae61468bd684af095c5de4285850a2eb215bc28517550a1e1438b9e84a30a1c5ce4239971e08e41288b80856b08e45be42b394c61a1a158ca670cad0abe5318646855b29941a542ab92122cac48642a9925224cc48642a794ea28bc41b898a854b29ac056846502190a8e1b5852e854328bc4fe429f919a0a764998906853729bc3b48b0b0ecd0a660888a6a852f359441c8d66852b35140008d46852707b4537429194d604340178112851f02340424051872a01441ce428994da1cfc582873c85070f5421d8339086509ee5da809b176d094e6178219186105be6268c4f02db05b437b816f14e905b60b68a6e847b30f455f8c3e846b316c1128c5c8467307460d8bf315722fd2005c00b18163062005c28f05220a345ef828b17a20a245e0828517660a0c11a823d04a609ec119800b1e063c045a1400b80162d42119c23316bd09ee13d8b6884a7094c5bb423d847a2e1a11ac235172d0a0e1418ba485232f845f8428f851a0a2c12b8c05180e2fcc5fa8be117da2f745e78bbd176a2aa45db423984722dac1068b6c847308e45b7428d97a6087c5ea428b84ae0a245df425785160a3412b825104722e445c98b8b16fe2e045bd8b6f02ea2db2146c28717410a2e1428bae85130a24143828317450a261428bb0850f2e640018b9a850b2e9c1098ba8850708d412b8b94846b08f411a8b84847b094c11e8b7484a709ec1298b6684f709ec1418f011dfe2d02141c00b169d09ee1198b5c84af08d41288b82846b08f411a8b72847b094c11e8b6484a7094c12b8eff1dfa2cfa12bc00b1699094e1198b5a84a308d411c8b70846b08f411a8b62847b08f41288efd1df62cf2128c00b169508f61198b58847308d45b08239047a3be477b8b38847b002c5a3423984662d5211ac23504723bec77c8b3a8473002c5a4423596ae08ce5328b52801729845a2400980122c0c005423180122c04005422d80122bfc005422b80122bf4005422780122bcc005400780122b640054005800a2a540034225800a2a4c003421f800a2a440034003800a2a3c003400180022a34001421980022a2c001421380022a24001420d80022a1c00141f994ce298c54041eb94ca298453f41e594c6299c53e41e394c2299453d41e19496002a0eeca490015076e523800a839728ec00541c5927e002a0e1c80b000507064048002837f200c00141bb8ffe000a0dac7fb001506ce3fb800a835b1c2c00341ab8e12001a0d4c705000d06963818006833f1b4c001419d8da2000a0cdc69b000d065e34c8006831f1a5c003418d8d2a001a0c4c6750005061e3388006830b19b400341838cd6001a0c0c669000d05fe332800682fb198c003417b8c4e000a0bcc625000505de310800282eb187c0014173800e186c00241718006184400041578006183c000414780061834000413f8006182c000413d80061824000413b8006181c00041398bfe002209bc5fd001104b62fc8008824b17dc00441198bea002207fc5f3001103f62f0800881f7177400440f98af20022072c4710011038e236800881bf0d9400240dd86c6001206bc361000903561af800481a70d7400240d186b60012067c359000903361ab800481970d5400240c386a60012060c311000102fe1858000817b0bfc00440bb85fa002205cc2f9001102de0c48004816b061c00240b3830a0012058c1830009027e0c08004813b05fc002409982fa0012044c17b0009021e0bc8004810705dc0024081827a000203fc139000101f609b800080f7030c00240798182001203bc0bf000901d605e800480e702ec002407181720012037c0b7000901b605a800480d702cc002406981620012033c0830001019603d800080c701d4002405d80e6001202dc071000901460378004806f01b4002403580d60012019c069000900c60338004805f0194002402d80c60012015c033000100a60188000804f00b4000402580560002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0xc82310c0010635187e0578a670d1911d610c8140844f089c23a461d84260212075c0eb14d103d607a8a6881df03bc53440f381e629a201cc20d007107ce0f98a6e86cf00141b344d989b229d2270c4e114e9137e26f8a7489bb137453a457f845615fa0f7c1ef14dd075e0eb8a6c8c37074453641cd839a29b230cc1d314d907560ea8a6c8a5b14b453b45278a4e29da295c52b14ed14a62948a768c2f086436c4309800e0c22297c52f14ed185639e8a6c8c271cdc53646118e7e29b2307c73914d918361188a448c17281453c400980122932304c9fd14f1181e3dc8a708c0b281c53c4603940629e2300c9ff14f117fe0878a6a821b043453545958b2a29e22fec2130cf117e63da8a7085a71ec453842bb8012180a143c2d3057630941198c271816303c5fc8be1050d0aee15d85f90bfa0aec5f0828717f62f8c15c854904f60adc1288571056a2de454d8b7a8bfb0aec5fa8bf917c20a1a2fccbf317f22f8414345f794e21ecc58c87b68beb29c43e6845e839f073c5364377923e0aaa1bac37506ee078a2f9ca6f034e059414945ef920e2ca4486459194ee164429545ed94de057c0fd81f68bd3327c3b98ca08bcf12040f14113822629aa2f1c20d1096194c31445718ae22e321c3c3871d9117861c38ec685770aec60a427b84f62ee22a4c549178d177e0238063072d1776135826903d60cac278839c8bb702b417782588497091c560824a877336dc1dc8db88bab381447a8e068b9f0bd4234810e8b9b24942258909109e0792068c39501a20e5a2e0c77b043a07e42d5c00503d5167669582f51a51166667c8cd719bd165e6db88a11b7103b653480ed156603aa2c9c7c50f65164642a89068ac7275c2b18a748b130e7454c83988b0b01fc03e82928afb0cbc201406180c229aa0fac1f514dd15ee187890c8af30cbc2da84a88aef0cbc2d284a88aeb02b42e982588ae7099c13044fb947e192217aca7114d60bd43f38a6e877f056424342bf88fa14ec254428b8ada13ea12bc20d0c51094e46188bf03c9045e5358299155e045a11ec43d08722a0a11acdb7077e36e20b7c90b165a241a005c23d0ae608d40b782851896094c0058be104ae2fa415f823317f9002e15f82330516300460b800b185915ce0d18c74847b3224643857318ee08f463c4573850a311c17282ed05b3068c639428585b215cc15d8c17050a0a2c601457398520aec6058c1285770a145ff8be1050f08e45f242858472095c5f54239857615cc2ba8285050e15c411c457584f62eea2b9c549179115c65358b8900c22e2a2b7cd37000e34e22b5cd73000a35d22b2cd8110aa360a2aeca6b1c6a11a4719455b9d32121474d42bd9dca08c4773428d9dda0024777428b84ae2fbc146854905162f3212bc2bd0ab609ec12b455b8a922f2a0d1cc69034631a4538871b18d5068e5368c6b034629da14bcd67052e29d41a48d648aaf09ac04a82468aa70d5c0f28851120d154653785610a960cd42a6c16103f607d22a5ca6f03fe014c1994549978602bc5e245419836307436086bb03f114fe6d88dc51b8e36dc6dc8dab15d6368a0f8c6310d5507b653781ed010e07c2298c1f90a4b087c0f544ef94f22304277450d8c761d0213bc3cf078a07aa138c26104b202940f5827704e22a0a280c5d30a0214262528503814a07aa280c16309690a8e53b855f054513fe2cc8a7889fb10ac066843089f70d1c26b44f78e7629b227ac71b14e113c6133826904da07ac1e084bf1505138e1ce8051096212a406e84e289df285c4a28a0689c702c40f544db8fa20b2c53644d5819607aa269c5350a822a0a268c6b114d1133e5558248899329b40c984c794da053c0fd81d4898b09a40a7824a897f14d41e1839c80c319540308a6e897b14f423f84a8892b13a427581ea8927125424981e2897714dc2a18a82897322b445881f8896f169423e859e896b09a413044a584b2097c04484a384d607aa250c2cf0f65127e35e86bf150912764cf899b133226740fc86b70d722a12248ce7b134239f2247c8fb11fa07e2243c245154a0922242c53f14ed0d8e0a8836288f71d7c537447989c22b1426d43ad87ae0eb2239c931126e2a12238c5cb0b3d11be241852688db2364483427f99d609fc676446b8f061e1c5424463810e07aa1abc8d906ad117e53887170f261eca22eca2f069629d2229ca710f9a1c443f387b4889f21340f2444b91ae112a226cecb0bb23b32225c84d121110a646c8908884f1f343d944258b6a100a211cac303e510866528cb8883f33ac1378cec822b045453543e5924a0f9220eca6f03ee2b14199441b931e2c8c4c944158ab22a0a209c7170dc21b62208ca770a4a2bdc29443ff9d5a08ac75743fd88fa16721f8ce050882381a1f7ce7b1cfa269c4d481f887db0f5c2cb411194d62ab408843eb9bb637ba1f4ce3f044e39021eececf07b90ed623e8594837f29d441881bf07690d3e2ba834e87cf1edc53843e59092242a116c22d1db10f761168ed68777266c4cc8a84876b264453a43b394ea263459b8990875b16942cb43ab8b5216621d4c40715be10221d1c7110fc61db43b343a194de15a419943918eda1dc454243899cf613b473e43879d8616dc762422d9da608b476a43838f2a1e4c0f2437991aa0de21c0c6ab14d10df6424835886f3234c0f241f783ee) (ReplayFast.packedGroup 6 0x1d0e2e9816b0bb51d0645488a715091cfe48c892707751cf640b850c8e77151402483948e730974561825e8e6f079438e82568e6b1c443de45b78b4a16da399c32d0876102a387c7950e2a1c3c1c147318e420b4a397c2d3162e1892395c63304ad1c9e26d86248e4b09a40af86fc8e3b1c7c38e81e48e3706640f1441b883629d238ac7190e2e0792387c63704ad1c361cb8add07351c2e13580a504b91c2640986468e0f251c37c420b8b9617643044205840a082c19a47058282078a381c99d133e07e2380c19314da13d421346ff94da07fc02381d08dfb09845588262884729bc21183328df716a42dbc5b70c011be640a850c8def149c566852e8bcf11fc2f346f182aa153c197857915ea129a377c3230c411bb61a286208dd316a4047840287570eac53c46d580821b52372c3270c411b760fd81ff06691b6e536854f02aa1b660e68ac9039d1b5e0fd81ff03d51b56197854f072911e623c8a748da729b402381ff0c311b4653682c70292073a367c03f035e00e2365c94d129e0792364c82f0c8d1b161f88e0e8b7f29c438887c50c0d139e538871f05a50a8e29d8a7708ee0a8a07aca7509ce16fc27040ef94d203d455380ee8d8714ec1b5852a8d8329d42e9816909ad1afe72d8e6c85ef393c71582f68d7b382470c46b99bc637ea35bcde31be91a4e6de8dd28d1f0a5c6d346719b26369a2b7cd931b5915962b785648cdf33c4682466d99e2342a173c2e719b519ae6638cda8cd3331c67042db85b632e20d1c1a3192d199e63e8c968b3b068c648456b98fa3242178c2f10ce23792178c2dd0cde375216ec2b70b3a36fa15bc2970ad636a214bc297056e0b741788d5a852f0a5c6ca42b78cca0adc3368d1c8ccb198c3358d068cc7198c3348cf28cc70b9c3338cdc85cf0b9c3328cc885cf0b6c3318cba85b70b341738ca6859b068c16d8c92851f084c0088301051d068e16681a318fd164e53881930362164c5364531879e229445583c50a6117063ba82150b81104e10c894f0f26104a33ec7f30d25198649e86608cbf277432f465b93ba27222f8ca350d1d156e52087ec87ff290432d43d3947e1b2217ec5f107a508e611c867c84f708e4607827b0ab6308a166c239059a0bf4608438787fe0e1a33bc3ff0ced19ce33986768d6739e474446b19cee3a22357ce791d0d1ab673b8e868d57395473346a99caa3992353ce2305f51a967008e148d47380c70946a19c02384a34fcddb1be11a6e6d98dc88d3336d46e446979b6a372a34ac2eb1b3d0a5668882948d23344c14a468d99d233f2343ccc119a5002e0058cb28d03002c658467d981e0b3211cc67d04722f9a33ecbe317f50a3676e828c85db3b6c14642e59dba3b8216ccedb1dc10a161428c9a856b0a1464c400b850a002c64e4287856a3202142c67d05b20bb41728287050a312233ec2b5190919e615a8c82851b3b7c146422d9da208b21c3cec1070d19de75f83868bc33af42f046759d7617821ffce9707fd19ce74a83fe8ae33a4c2b8455d9d2215c22a4ce8f0a910bee71882fa85f338bc17c43e99c5a0fa42ae8e3887d30fa472246719ba219be6dd859d9b4a15ae14b8d9085d7358417542e99abe0ba2171cd5d05c515966ac82dc852f0bc42b2856b1aae0a5c6b4456b8ad635da2b2c5651b090a56692829485a3348416842b99a3e0ae22b7cd1b056d0bc633682f10ade34642ce8d2c8adf15bc69d466d9a0619ae677866999b2199e6628665996e198e65182e7991e0b6e0d18c7a859b308413d41a38ab6068c17382db1882307c16641a3834631b22adcc0d05fb2f8c5fb425196f6094215ecb7904a10a3617e828d057a3baa146c28d1de50bf617e855b057a3ba22adc28d1de10ffe1ff8eab0ab63a821ffc3ff1d6915c62b88ea90ab63a7a2b8c3ff1d6515262a48ea70ab63a722a4c3ff1d610bee17d855d1c790bee1f48e4885f30be42ae8e3a85f30fa472342f785ee157471b42f787d2390a175c2eb05ee0a5c6b842f78ad635fa175c5651b190ba617482eb052e35ba175c56b1af90ba62b28d8a85c70b8c17482971ad90ba62b58d7a85c715946c442dd85ba0b8c14b8d6a85c715ac6bc42dd8aca361a14ac29505ba167469a42dd8ade350a168c2fb05a2167469942d18ade350215cc2f90572167469842b98ade34fa15bc2f7056e167469742b78ade34f215ac2b505d60a1c62282e2856b068c638427b84f60ba416e82d1188509ee0d18c6e84a30ae42a4827b056e094415a85708c87190c0258a688caf3a8c2b18ea489e3389c22d8e2888d311a453544d584d613c218dc001073a014426a831a828308640d3816502811436000885110622032042c21301160212267ca6d0ede1432262c213018e029c04244b584d2053c26784c487fb29e42d283fc875b0eb453c436389d60d8a24fc15f096912764cc899b093e12721b9c373053d195617a87e88ca310c4572843283a710d4557842e83170894275816103f605440c541d194da074455d81d28223044408a43a3874629ba327c7b514e1031610f80c48b37166c53c44d789ae29d2326c76514dd19263a08a6c8c8f0004406463f8456278a31cc98d14e918be4ca8a748c5b263c53a462b931629d22fdc99314e908c611885fa81e303c453446298d5629a2313c6ad14d118963db8a708c471ecc5384321926e))) (q (ReplayFast.packedGroup 6 0x2a7c0fa45738ae620660a28475011209122b9ca710f1a05742b9872e89b7136c4118a710f1a10ec3e3880b0bee0cd453786d702ca2062411c823104e29c43c6881914d2010c03e861914d629c43c6885910ca1cba411c823107a11d226dca71029211d41228243011202ec26d8335047a086c23a816d14d615dc1e5857f10ce27e44fa87e914ea268420d486787ce17dc432c2f50a95218e492890890c3116439d485f94d2011422c80f290af13d429547d194e2215c29581a7033201fc5378a6d0e42216412187d10bf2216e1268a6a90b329c43c687c50bed209e10b821b0479206653885730c4a1f1c413881890af0204295483f859e090a41dc045072d093617a883a817300cc53885e50bd6160c2c68587049a29b441f8857017215cc3974857887210f4269457385ea20ec53540b98f1a15cc13380b9048d21163e887cd01d60114534483f80fa2114126883f14d921161228243017614d411e484393aa0a9a420ca7113f60d5c38c8622907f29c43c687c50bee20b4537483d82ba0cd2126c537029208f41608267049920ee0568258905b01f40a04827808629a2019c0330a75207e029803785de0a4a019c5830b1a161c4138a71006600dc3408a6d03321fe201bca71043200dc04d809714d20d4c2fb86410c8a188c5378a6d032a207a413c09714d2056c19a435f94d219041af482589ce079240dca2f1035208e0a18334904325145178a088ff329b426d87f8903f07fc0e8481d8bee189417a81f690371fa453a4817806207d23fcc1490f3d00de3ca89fb012e173453440338b0616342c387f91036148c28b885507ea0fe42c1858d0b0e20745388033008e00dc01a802d14da1f3440789fb102e241a019ca710726018c019805d103e1f54340861a903f203c4fd8907102e074240ec15b0669206e04b8a6890331f143e5861a902f108c2348a6b08a6204e05685fe901f0f9c2fb82f506651fe61fa83f9073a014406b81eb02b6025c534415b94e2056c3c68145028209a40ae8a6f049211d439087f9101d056e538880b14da1f3431185f709ea056c537480f89b617e20adc14502b611d2405ca710332050c23a808902b629bc2fb87c70faa0922148c80b052213f40f54379945e0de4504480d9b4637046e185971b1e19c2405ca6b0236028c0894215993e328410a821d03d520262328807815a10aa402c32f0a760e52401c1cf013a186a400c849124a242a3ffc243013e091a3fec3290739047e08f812115051bbe1ea83450ddd0ed653c85a507691fee29d85788ff30bd413047f787262b9c1cd47b58f6a10023f3c0970fce16d43dacaed08051e0e1eb874d8b52100a353c45b08d2244205ec0bd01720cca112c22503f1195e495892d15090af615e8782850f195c6468a6f14da31e41018287192a32a233cc2bd0e9913c627886a685ef1ed427882f68a930af42a443e989e20fa22b2c6570cf10a5e3a9856484a3195c3a98251052e36b2171c75305c5198e32b82510cc6342a174c75305d11a563a98694856b195c15a47f58cae0a1a0d1c2510cae068a142c65705090bc612887530cae0bc46fa42b78cae1d4c12882b68d1f094432b87530d1d0b9e32b825105cd0b7612886570ea60b746e9459d84a2195c2ce46658cae094433247f384a2195c3318d0485b7195c12882da859b195c12882cc8467195c12882328d0f002c3434673857a19ca1c3c2bd070d19de15e86768ae30af42b8455d857a1572355c7b50d551aa63da86a885f313c417c42fb89e2389417d47ef8f6a39423f6c7b51ca51fae496860c8fd305a423a47a1868a10aa3cfc1cf006e07523b7ca7502d609821c0ca6d0a9e073c024804d070118ee20f8cf689ef29b4267863b0ede13da1b4c7a10f3e07e21a4c34906d11d8e418876282cf15840b3829289ef2c4427b41ef83de2b340fb46db94da012416386da8a6336dc2988db8888f110c2238a828fcf025c2da84008473377c1f882388fbf094432b82cd08420b6c2f48c8c8fbb149c57c85288fb324cc48947d7909e1efe48d89088f7729dc2a281930a551ee615e8e7509d61acc33b855d0f6708b433a83dd0f651ec6423884b03c91a063e6809714d1002e32b86810f72322c3db87b100151ee615a800a8f6f080c63b47b594ee392c2418e4c8caf30f40ac8c3e857b195c53b42518f6a094432182bc8f6b29b415e804d04a11ece771828c8f630a1c14247af8bd231e23d6ca75068e157c26b47ab93ee27cc315428b851629d23d3c3410876074a3d1cc1d0246306a3cdc03d00711e6658686268ecb174c3b243bd877a07aa3cbc08d09891e1e2998a828f0739d4359874d09d73a0c74283891cd239ba1e7c3cf0725084664f821119410d6e53a816109d60d6a13dc5e9191a15aa11ccde71bf2382a119c239046609ea3c0c0930dad1dfe6cb8daa8ef3327c3c08ca08407327c1018ca0889338142248e068ee73974737476d94d602b40864769907210d23b3c5a70b3d045608a84fd0609123e702848f1c0d1d961a284d68ec720443234761814203123afcc9f0eea32822ebca2f0bae29d223cc47914e91d6e30b81e488f30d1423c47599bfa383a3a9cd53066235523a8ce731d051d36339855d045a19d416c83dd05d91d2e6658cde8def1bdc53b47498cfe17f23a3c5a90b291cd63e687348e8b176c3a1816d0c55) (q (ReplayFast.packedGroup 6 0x18d222aca7509be13cc27c8a8303d611541e3883a81f329b416380f888eb29c42fb87cb012e20fa12ac0ad0455056e53887110f1a121c3ca821908ea1fa412a8a751332266c40b85f90fc61f940ad8469104610c20adc90d0af6056a40bc78d012e20fa3e5c7c50f9603e6536819901f118b60a280330b06163c31688c108b2025c20347d590b6139a3e4c7c913721832316c8170b1e160c01981450432207c538858f0b0e160c01981450faa18b240fc1e5109e1fe4484462d8bde11a41558933101610c404d862c902f163c2c18033028a1fe422547d593f61f543fcc09710151f562258909109e0e0a361c32903d5136e50b887c82b7116c04b8406828b05342c68583017a29a42c78587006605144fd84db0b1e161c2c68a71006629a42c180bd102e05144fd814114de056c36187e902d206643908a6d0f9a17e41268a6a8d8729c410c8a750c6b1cf443683828ae72b6c203415b829a1fea0a2c14d028a29c4534886502b620ca25fc5690d85056e23a87c70faa1f341248a6d011214f425787f90a0a07aa0a2ca7114d2219440b8219103e11d441c857308b6247c205815b097e05122b9c81f106629a440f8a7110ca11d40b682190f8e1f543e987cd0486026c4208169055629d446683570c6a12740ee857314d518d65368a6909a218d42a281ce9083210410c84e706ae0aaa420c14114dd12fe3e684bf108228222b9c5730f5520e64f682ab142e29c422d840b02b605143e685f7028229ba419c5f7028229ba40fca7114d2207c31282f500fa09640568a6a903729d42b084d6903329d42b084de89f313e44d08a74902f053453489f9102e0cbc15f481790ca25143f48a74821b043455985fe9017116c48d8406817b02f40a6476994ea01f4538872f05ea15d4535407f94de01f403f8a7114ea158426f84d70162033c0f587690e5e0bd440b85848ed3052453640bd817a161c3b48081033229b44fc8a6b14e209343974769817a160c2c687e914ea251419782be8c5b02bc2fe45738692074a1bcc8510c8e20bc41981d2817b02f4534821910e60d5c01985830b1e136c05e8a6910e600cc53885830b1a161c2c7814d06f21f345358573010213d412685f88ae729c43e68a6b08ea1fa425f8a7508ea05b4538862d1072074c41a83830bee0504537437994da066423a816d0ae627d41bc457394da202c0a244db85560ddc22d840a897f27d426d437982d2106a115c43115c210ba0a2ca6d033229c42a2832903d61bfc3fc8844817b0cbc05e822b043221cc1ab803314e217942f585830b1a161c2c7814d097e0514243857309aa11d43f4816d14ea0954218881b06f218b43b4838289ab020429184d508b60aaa2b9c21906ae038c48d82aa897f038c10c835710320aaa071c40b154e101205ec21910e60d5c2f285eb0b06163423485ef120e243442a845b065e1cec53680bd029a1cec5368145090e09b413384bf008a01443fb80e309a512fe133826d03d612fc541846114d5135623a8511073a014426a41458ae6216423a81a714dd02f653885830b1a17740ae80bd0f8a051431184f508e917763c680bc845721cc01985e50bd6160c2c6858f13de279c443887d143a285c0a684870bba29c443e821906ae28740a68487141a1cbc115814d028108ae53787e50fc608ac42a8523121211d43f4830f02da21fc53a422b84560aaa2eeca6d033214f41638475095e1e7c04485dc910f160c2c7803310fa285c0a682be8bbb03540f5422b84ce09b422d891b061e08ac29d8a830bba0f1c386487f939a17ea3b4c8350ed121f622c8097080d109e5388715084d21ce09f813b006629c42c3858f0b06163443980330432161c2c789fb10d921ce43e8a6d0e2a21cc3114445827e04ec2228a7090e71f34534868110e521f60cc814908ea05b443e88cd13e605a453a862d1072074c535487d843221b243cc45b121121ce22c840d065d21c653a862f162618b2436c13b1046214c483846910d329ac433c0ad0861219653881a7033229bc53687cd0bed20b60568a6a903f1f340a48a6c81f329b42a280f8903329b40cc891f14d201242a286d089b717dc26d470d8e1a01142ee457390b2136e4168a6e888b1f1438a86228287207c5374135800611140f540f98092073a05ec14504d2121a05cc00303f100ce05e8519006629c42c1858d028602f405c80330a2e17942f580f90a3217942f581350a3217942f5858d0b0e29ac53888190e2229bc17780530ab208f426d85729033086453887cd1082158c31185f913f227d417a80ad04b205b403e816902ca17ec2bb8a7514de0e8c3f2873f055504d65368047104e074207cca6908b2011409a823d01f20e7c19741439032050a41ec32f09c51bf62ac823c82870cd4538883d08ea050c04f8a6d0e5e0bd437e48198f1a206419a48458bee29ba411c29f12661f464298552826b29a409a82c301d515ce10281f689b71c440b28a6e817b02e4019821914e217942f585830b1a161c3e888550a46136c5368573066a02f43e6884105560ddc22d87b5065d02f6538821914d2116402280bd023a29aa05ec84501d621044838a6b10461c4453782ef00a60ccc05e820f0479208e31185f913f227d417a82c3015a08f412c85cf079605b403e8169006215dc53a841b134215fa130c261155a09720f9ca6f03e6) (ReplayFast.packedGroup 6 0x1f9e19787e686a307ac1968350927b174c403493b868e174c404493994e21f1c2fb493594e21e342fb42779b6e09dc6dc492f815a243a496c2b919ea3422112cdb7044a36e2495c05b006217fa494c45b055524861ea81e2922f205c72e490f921e10aa1b1c36311fd243e576842c920b011c481c82703a1240611c881691ff0cd43d38431014607aa47ec14b095123ee201807508150ae63a982b8852f1d4c14b42d18ea60b42348c7530d210a563a98294856f1d4c15b468f8ea61a3a16ec75305b910260f583350652102247cc53b14ed23de19c862091eb021c04181d4857b39a453a82f91ce60af43598e5d0cf239642488e828f03102c20383290f0116862d085a30fc123ce181835491e329a402180ee91df29dc23b88ed8a7a14aa475c08903d5237e21a806f085510462b4841091a70f6c155433b94f2230419d48d194f22334304408587c602a404248cf8baa37ca465c5b50485120e2418a768f0b327c3c28ca0918b36dc4558db8917b107c67a48b790a6194c44648b594ea18ac59986389167246c4248910877b39fc74084911cb21afa040ce7b1cfa26a404042359b6e36e411a83bc91630b2c31447cf8f821f3c54248af88b6246c39d48ad827a04ec41148a7857e14ec05848a1813618a2058c0b10961177e04885de903729d40b5881a913f05b4130489d84da099c541489b84d2058c130478f8f1e1e440f244b99b6e12e46dc489987b618223a9cd1705963452142c753050a225464a4285850a32b244acc9f194232345698c8a90d7373c1ed8dcc810339ec0408e7c909f1b2c3ad40bb848602ec12245818b7216043054847812e0b1c12148119236116c40580d308051fbe29d832507291d1e53c83010e8d1fb65348459009203b2147c07f051d1f8610081fd15051efe0f584a3012a15b63df87cb00da0312145ca75051615b41a38af509b113b612984ec8edf204412986468ed70d5c48346e7902e382c70685d51be61ada308ca6d0ed61b9c3084763809a095a107c0970485081e103820f06691bf62048aab081508c62d982308b3729e42d3859a8d1b1a3466b8ce28d57246c4608912832f189c0cb86288c6f21ac31986370db629a2354c5670df916be11e8a830b5e1012278c4f10d550bee17d86aa85c70bec35442b985720b8a15ac2b519591d4e1428cae8d571fb435542f98fda398a175c2f91c123872174c2e90ea60bac6d043e985d236721bac2e91b350be61f487ee859f388417c42cb859629b416787e114d103ce534811d00fe03ca1a1c37503c6179c1a1473d88b6213a25fc4bf14ed175e51785d70edd1cbe423876282cf069c0b34717928e1cf2377ca79142e25144ff46cf86e21b3a147c00d051d064602c819089170dbc24586ee844b229413b88ab044915d631b85748103141c04041ef83de29ba36fc72f14e1185e3c486df0e2e185a383c8bf0e0d0a8e1518a768567026c15946678aca199a448ca6b0142044a443ca2f0c0921fe50e8602891b122c24681e290fb1e3430048738c62189a436c4930c41219650b8a78848309040aa8a6c90b70c2c310484f923e2102293c53b0a4d211670f82f8908329a401f80f2907719043218394907322f453c479b89e21aa20c8c0c903221e6a1e6c49114e90f261e483cd150520ce16682db0842080c645406d80d201b4123481f9c16205e3f78e1b07d11fa600f80170bf20bd405084a48fab007c00b84a301421ce23e8c9ad1cf911ae64f846b194104a60948a6a8f9701d403d82468f7f01c403b82468f0f116c48f832f0801177e00f801d002e128c2ef4769983a306c0948a6a8ec32884306471387120fbc53a43cd9b6e0f346dc43c99b720f246db46bd9b6e2bac6dc42f78d7a0bda372ca770a8a1b92386c5f905ea097a37cc863089f213c22746e58a561eec3908a6e8b3729e42ca8af10b351aee53681d7153a0752091c1230d7629a231ac0d703d518b666f8cf48a9b153453745e3808609fe0ff81d884eb09fc13a8a828bbf0c143b044a384d2128a075ca6900920b1c07544df89ae033c26f45dd9196233c0f2458d807e0e5229cc5390f0d12de1eb85cb096d0d0e1a183d50dc915f646087be8af7122c37645778ca61c4c31882568aeb1c4c2f144f994d22494320862689e72304276c91f1211135622d89250fed0da6675836919d90c3e3e8890684330e6456d8396829314442858332828b14ec38640bd88b6247c2be40b98152187203fc0c70192078a019c58d006601fa040c4ed0a0a29d40f589a7017101fe29d8577029900ce0a280bd006608642c1858d0b0e163c040807d061e05244fd83570faa01fa0a4c58f0b0e160c01980bd028a020418784d513f21da40a48a6c89ab163c2c38583006602f40a28081061e25a4279821910da29ac17a8a7106f20e0c26a44f394ea01f42ba8a6a89b7034427944d58e5e0524536430f9666135410c8a7110da0aac187863507061be4071430f9666136c504897b145625fc22d899b133215ec03e830f09f20524536457b812e101a27cca710746176c53544f38bbe07aa26ac8c108b2025c203447588b6243222ace0f02b73a0c70f8e7305f203e63f68e60810316340a08a6f028a18b405e80330bca17ac2c785830b1a161c23a89f913f603e4538878d090e099c13685dd02b6020428885230a32135422a8a710432)))) (q (q (ReplayFast.packedGroup 6 0x1ae4373499187ae08f4218484d926622ca3c0ccc3199619a451b43c79bfe383a1e0c89d078e0f023b7c01f014212922e0c5c1193d0a3e22c878080230044009828e8d2321340b8876e896304ec25842e98d220ba214ac29505d11a56348869485cb0a5434a422d845a0b9216cc22d05b11a7e4c8869e931f26446f64981932237aa15ac2b513290a16142899485a3343c16848bb9956264a1f6c3ed14f11b2645d86c892f7263c5364943930229e21c3c94314f10b5616582d4818f25ec5344085818e02120b3c16714dd02de03d80b6852f0e1c14b464b94d6047c3258a828117022c26249a3934639f2528c30505310f3e02383ce949f02b439c47f38fe60a5a526c7d30f860eea2bdc57b1cf5262653581291311292e15b8de8917b0bd4169466d99ea19b2331ccd711790f061e084a28573198c15c4a49896a16a43df4a478b9626fa522c17903c918e608f80ee835706ac31c47518d5a1d4251ec4210cd119be72e87b8870f0b9c20f866e861315741c342c5858a0b841844a39809e07aa4cbc1d5152e1862143c2871325237e2b78a308bc3370c4cb45499b2e28e207dc0ff01f62a0a276c8df08690f7660e812f18350e1e1c38549045a178417283dd051912c60a384ec826712c455e84aa826304c409942a5854a29aa4ceca3d052d149604680b887df39ec73e83ef0a0e1414292410d821a29aa4bfc97f14d520ae53a899d105618ba4e8c1b50ca9043605682ef02191ace73987b90d66397472c849113a1271e0fe89c694870be47394a41809a18a2158c061056128fe45283c5052e19e451ec9e90cdd28ee3af85308307060c314480d8692243a35ec9970d7a203251ccdab146128de20f8cf4946b160c12149bd937a29aa3d0cd0d05a10c0e2e381e306061e8246fc8df0c6b018c31a4a339952264a1d8c3b10ff910ae1f1842a87db16a41f645c18b8232823c5c3e30f1528c66e08996854b0bbc1524a2592360aaa1e0c3c1113928862b58420943f11a4488442b815210aa50dc12b0bfd28160b285da8af715ec73e44559b8a1a844c8879b1bd61ab46fe84549407091455d82469403108466649ff8dae07424fec4fd08560ab61a482ac93d71ce427e84a293d310843354503866a140a1c6c38f071a186a4c1cd991b5509764c1825c93cb19ac4b449e39b82265c6f347758082074233ccc9f1942085410f877488ab115433c49e1800a15024efc041039d27766f38e5d13b737e440f4503886a10c419e850293af337c4968d9693a7342415c436783d60bfc1b349d19d06157435d413382662a0a4e6c39d153a0e6a332c665052d1d463a886788af7141428381ea87c30f842bd49c99bd237e41f88e0a938f0b1430d46cf80b20324367464b85c20a621ffc3ff0c95270e05481e292ff02b4086442d94d611a44998113060a25fc065842c8d2719c434949c1821a29aa13ecceb04fa33b24dfc7250a11181651386048e8336dc3a08db8937b047c08b448f9916123c537418383060c424dac4fd094926ce48f8628891f167424749b18ca6095a364c8150d9126b62b886ba8ef7066c0fc448f88421ebc3ef444988e6244a09ace051c0e112409a848e8eeb1dd43bd81f881670b2c3e680b2934b087c0fc47b392f61ecc188498b8076262a347c68f0d25268e4d189a5150921ae60d8769073207aa3b1c6530ec50ef653a8e691cde0ef233ac67507b920ce2dc8a17095111361658622857b113415e47df996a2f8441947b9889a1ee23a9ccb517c21f7a33cc44d0cf11a4e435869284a332d45f0875304a1198e5f08cb50cc51a7e435869e87d721ac1f541a397c2068a178c86b17c232d43a982f08d1f2f8465a868e85cf2f8465a82e68b3b2f842ce466597c232d433247f397c232d43f942db97c232d416d42cd97c20b32119cbe10465108665a84208d0f32d4343400b996a002c6608cd4845b113411643dd889a0f724cbc86b1bad265665a8cbe932732d465e499190d637624c7c2c103fa07524c6c8370c5d262e0278038931302842ff47b388b60e5216ec1550b4e12a215bccb510d62f8415b86930b320b7235dc44d0cee1eca059ca6d029e1aec0598248930b16e404b87b48cdb19b415c498382da11ea43eca79143221f2465c14d119526063018b35113102de06f80b703d500be017805b083925fe03c805d0c6921fe53c88c110fd25f60aa88ca8b331af46d1420799ca1662102c205040e08f22dbc5a514f216e42db8b370c0525ee1888b07061925de53b85450ded18ee66b8ce30c7525ae4b58a6a92eb0c94256c4b1158212b24b9c12f0bfd25c602383b7043125be07c8e7292db214442981e4875b29e423e8a790b960eb24b5c24d0bf1163622c858c92bb11644ae471b865e0afa0d0c1a10e3525a6337829692cf00ec10c404d8c860134536495f865e0e724aec045073d256e429857692b31adc17b443388662ac421a4957866a0f5c206427999d609e467649519986107c665862c929f11643f3415182a218624a6cbe114d6302c3d182cc8bbb07942ee8646828305340a0494197c2250245ecccd19be22f24a5c3751b5d25263f289d30011250e2e583d70b520d5457d83aa8f1702ac21547898f121e2c0f2459b88fa166a4a0cc0b046524fe32381e48cfb1f342fc41cb8a8a14a20c7c18f0396187c519867d146d0e6601a805d0731) (q (ReplayFast.packedGroup 6 0xc8c538878d000218841a483450d16236402189d514d61eac0b686f5049a2092021cafb14e2160c2c7876101820c8c2f585e50b0e0e140718a6f0d1618841a288f706921e341388afb14e2160c2c7876101820c8c2f585e50b0e0e140718a6f0326000447b868b11b210fc21e87150dca142c207804303d6039453542718c460b4c3e288ed05ea064c21c85870bca17ac2b18559081e1eac021816d04e110660ac86eb03a9103e28589c70d510e1634588d90c4229c447b878d000229a452c8427070a29c43c68a690f8e189417a8a59068a0d242078419087222c45348a5914de29c43e3878d0e6e298a458c85b06690e16202840b0136116c04a838490b729bc0c98a6b0a96014c50d86a88e6f0064538862505ea1b942b185590f5605b4138468b94e218843c6868b11f6102c20c87370d16025c201473794d229643e382ab14de189449282f50a8a0c6c0af82588dc7064c3988a6e8d17116c15544c994320ce2263c78d03ca1b2c371875a8673233441042c594e21e343e3880e81cb064c36b852b0d161564354809f023e0b12060c3230ec2163c2c38afb01821bb415588cd08760ce40e98a6a818329c4072809714d2025404d80010b1e161c57d885b018222c422d89250a8a0e54028831b009a131c53884c90f2a1e4c1c1896d0ca61cda263ca6f032616bc26382f5093d22c61a48a6900020aac4fb88d913e627ec2138345070a20b4569485b8b1e2bec1b786208ddb0054009845b0dfa033442d44c794e21b7c39384c68b5f27ec3ca879310460c3c234882d13d513262fb82cb14910e1653786d70326151437f81d103d6013445884c881cb1d842c785830b0e2bec50183850b06280c3b0858f0b0e17942f58afb01c90e161918403156a101422d80150002004c2a2830b08b218845348349019a0aac4fb88d913e627ec213848b08322b4c53781930dae1bfc0e881eb009a22c43ff428194de064c2b48a9c8313074c405837c81cb005400080130a8a0c2c1918573157e188420180cd01ca0d2422d845914d20a041c282ab031227dc4f989fb084e1bb420c8ad314de064c4ff428186460054009830b0c420d24066854500020aac0c489f713e627ec21386ed08322b4c53781930dfe1b5c0f580b7050216bc2ac857e95a729d453889d50e3a18ac16982f515791d861918760900f23043ca879310460c3c5358469100d2b3e538878d0bee21641658802959b0b041244ac58ac21eea148ca6b015a0bbc555829093771bd43ad4761802a004c18588c106ee29a445782aa897b055425e43bd93761d82184ce691cbe39bc1de8e8506112b0601f807f08b2247c39e80f3060a0ca44ab46ab90921aaa034c07500d210c2035c07900d610c22b9c57308092afe03d857315692af60b682589573007400b80a3066a10c255bca690d0a247c1884ab580f601cc202411b887e028c08d80c495630cbc2064a9194d6028c32880790bfd198e4a08565192a28cc33149c7938e29b249ec3451279268e74186bb8aba1aea4cbca79118218023f9ccd70fe51c264d18e7a8d17265c53646498bce2a42296ca7708ee1584296461d8d1617f2180ca6d0e220e44324421590621c22006c00d0602023c30e4209993e328410a8a6d0bd229bc1088208955b1f1c2da809504830b2c3e682409557057c2ed4aa9810602740f94aa58bb202b427e48d194f228bc4684aa187b610ec0714a9f886211a44464a9d83fe015c211415194da0cd436e81508fdb29a404b82c70fd927966618cd7083e27923b0c91d0ec12a6e1c1820a816302c42544a998f9a188a53eca7d14d20e1c4608376952f0fac35045bd8b7a09b412f47cf8b52025c22c8301081919263e78648867729e43c6833a952b29e43c68989943a2992048c4a3012207aa097ca6b131204ba549c20d07052a460a081e2951f1f343114a8d85de117240cca7502d62062104c20903d5035606a80c309b12a2e0c988ee95130bbc1a548ed832623b2543c96d0539069e0d781a69503026405a81f2907f1f1441f426582be0992539c2ef14e529fe3db8a3294fb29ac02f82ef12fd29ee746855c8fa3058440c456d8fa239ea048c0910ad917162e28a828397064c0e54a738b9205ac12c47898f8a1e24311462d999618b44e9427b8cce28cc13d88ba91e7169c0a085cb11e5294653581ed14a1121e134848692ff29ac232897e834f069c0f1448782a6121a533c9530e5d29963018b370c01298e3e3862285a333d41684a61829e07aa52fc71d0e550ffe1ff82b08ec71d8c0e8412f825e07aa52ec63d0c4d296e0bc83168ac7158c53b494d94d22fd44a645979b8a1a7a25cc5971b1d08d611a821f09710a3629e81550b6a12ca116c22d05190ae666b82b88e57194c39549c99c160b3a4c6c9c9059d146e28d891b0555219e1f48dae8eb71c743ad473b8b521b461eb84708d93172c433451b94ee1cec28d8a6d131a01242a286d10d91295e2e58a048d930c2c0428a6a88db24cc456846d0d961b240f2473b94da29dc39d898d94d2295c48f890885db29d4517898c85b30b641764a5994e21e343e385f6947f363c51885e11b6e36e451f867094af29dc53688550e760ddc534473b92521cea52ac0610c99294e119856a946f37144c045498a92379a4cac5a9012e091a4c9c19103c5231651885e1118a19c41b489688dcf) (ReplayFast.packedGroup 6 0x67413081b9029e07443e68711015a1c320a7c06308c5021e006811f14d600e42a280430b1e161c2f285eb0662053c0478adb012a0fe401981e300820e5c0ce82610372021c1068a710f9a17d42fb835713f20de41c1408783a2021c26d414f804a160c2f285eb140606742c180251406047c2c7814f008e128c06981330ae506e653780ad0e710676134819c834b29bc0f586d7011207ca0a7c0390a8a0862006ca7114d600e42a280250086160c2c385e50bd62bec0d081990a46146437280a7029e00340328a03034a06f40dc8a34834b08640cec26b07820f0c1e581ea801b029c006414f829e09a412482cb0e19047e3f68a6a820b116c19a85730816025436140399092160c012803910c629a416380970ffe26542c789090ff2204403d811f14d500e6535819d066223342c781a5124a242c234803908761b2201cc5871182163c466819d066206944928a71121611a455c803311b227ec46b8427004a010c2c185e500720b2c1638abb0e4e17dc17a8a6f03261b5c0828a6f0dae064c1608223080a1aa42a5820e820b280c04d808f0c52078c32280590292186201cc19d06620694492890b08d200941488a490b0e163c4668ab90066010c04781e3041a068446c89fb11ae109c4fb85e50bd600ec0278039104e1b2201cc1d703a2056411485370a1e00e40e78a6f02920b84082899085232304466819d0662069446c8a7113f6235c2c3858f124a242c2348ab9004a160c2f285eb146a1ffc3c1840502b207ac4138291032629bc38e8731049a05b452f884e8523109c1c6420f91d607ca0e7ca71113e1d6a0d2c8c1004a163c2c18a69058e025c4ca8aa10ffe2ad408f419d804a160c0ce8a69041e05520ceca6b0b0e163c4668a7107ca11a455c8033126e23644fd88d7084e24944f689f313ee0094021858315f614f40aa820f039e0b2c393844d0bee0bd4537819302c229d40ce89f313ee161c4b0841b02da176a0cec7eb033a268424e828d0c4e0cb432289fe833b24944bc841b033a06941ab8633052218da0e7c1550a7a073a148c1970629058653781930ac21e9c2a58160839f090c04781a103c601040e7420f858e083a0b0ca6f0dae07ac0b081f282df01a42c785830b0e00a407581e3086200cc2348093121605bc22d8406835b0c5c0f283570a19064606181d282971bfc530897a826723041bb407380e62afa012c025065d047e1828043006607ac03f88f0821307ec08441158ad20dac3dd410982be07d2077c7210a55039629e88fc80d3028c05480e4807b04545354025807a009452c8a690b1e160c22c8069012610fc206406980660c2c0148a6a802302a4008403d804a29645348861109201a4535802514b229a42c78583007a038c457884d143e1b22075c029087e0392060c349105e243a01ec04314b229a401481a114e21e342f285eb087e10f4019807f03c600f44c583350bee2b3c16585370c7101a60128a5914d229c43c680430b1e160c2c385e50bd62bec46088d711b2038c38e843f087a29ac019802900fe06840f1820d007a262c19a8069049a16fc30382cb01de200c29b811e80d305b404c84c70265009601288c100d20ddc53488af055501a601288c110aa29ac1bb8a690086163c2c380c1021201fc559816f053e00cc234806901d50426060802511822154535837714d229bc2c7858715560bbc056810900921fdc216816e8213246c4268a1f0521030601288c1125100a60548010804b29bc0c980430b1e160c2c380c110aa145c0848025005229c43c687c70c4a0bd442a829f14de116c4858a6b08d2152c55c8aab03d500a647d80330dae0b1401486e903c500962c385830b1e29bc06085170a1e064c0218a6901c61b7421f8033029627dc01280970805052e5378855053e29ac03f809708061a9c148402594d22a9c5358a6914e201fc0f980b902da078c106802506ae185c0e8410982960014538878d14c61f1c14f843b01c604243d38a6a829729a421d80e2818329bc538878d0b1e160c060800502962bec562414b8296163c2c1843b01c5052e5348a630f8e10ec08440c18b0e052c5348a6b018229c43c68191155629ba0c8ca6f0b1e160c0c985450082064446b88d9084e1bfc2074191855624a4492839482131014205809b08b618a40c18311055605dc4fb89f313da0d5c0cf819d08361e740d6877a81832bec2f585e50b0e163c0218a6f0182052c5348a6b14e21e343e383e705ea298c0c9819102120f942348ab90066078c054842b08620d2421c855110b61cdc0f54109829629a40c888d714e21e3446c84270b06163c53781930a8a14940608a6f029629a40c888d714e21e3446c842714c62bec3728559158a15142f585e50b0e160c2c7804314d61f1c0c9801d03f600cc0f1838507c211440478405017208f439b83490856042440e82c111e9149637f840f866a07ac04a840487c3100c1ca809b14810e1622d86e88323160c2c780430556116c47d80330dd2078a0a5ca6f0086163c2c180e3087e00cc535807f032214940f140c194de29c43c680430b1e160c57d814b15f603020a5ca75099214f4254814b070a24cc46683e5055209c21c2ca6908b2100c535808d132509c647d84e281cb00cc0f140438646010c53a836f07c1030653785610f75010e1b78afb0b0e160c2c787610182))) (q (ReplayFast.packedGroup 6 0x3dc0ee88370e89001e0568925010e025c04d845b001a29b453887cd07ce0bd42fb8a6f0266163c2c185870bca17ac00381b5093e097c2de830d020a0674321839709aa052426983f900b6118411340f794ea2a141dd89cb05d9032653780c919da279c4928d8f0fea0a146618ccf0c761e841ba800b0d1a0b9417a8c8d1bbe335c4a889d31b2e14fc6d889810d2e0fac0758a8d0bae208407e80531036033c25140eb85ea127c66b809717e625042b58cc3124a363c6ef8e171be60fc43a180ad020a37f43518a751cd2097c2de83dd0422383c24882670792108442289e505f615bc3568a310472205c17c8e7306120bdc35b8c0b056d032613780ad0e7102e653887cd0bee29bc05e822f149d00ee26284070806078c06981eb007603ca04fc45b055501be538878d0b7e0bd412f404f8052078c4c5833503d606440714039865e229a00ac7e905961f2a009ca6b002a004c021800d14da163c2c1858714e217942f580390e2201bc01c8a6b002a004c027809704d6046a027c03300fe013a037ca690f9a17d42298a9900d21fa44b587950066020c056870d0b7a08a40ce82670ae610e419a84d300de0274234830e813b023410c885506e624243c584d50692256c198893e811b00d401685fe80df0c2c4b381e2809f161c2c18097011a01bc014858f009e10ec2b9404f860a00cc0f581e3009e0442046c083013e0982037c097001a29b42c785830b0e2abc22c8403080e034c07580c9007e01bc2298101108101be037825f044203da037c11d094901a653885f515321e542e6403994d60054009858714de01a45358015002600e2034c069045202b439c406994de0bbc2c785830b0e17942f58573087208140348059035e0ccc2ac80ad113a1ce2034c58f0b0615cc21f803314de01bc53482ef0086003453685870bca17ac03481e304260234029833502a502365378205087217d40f7814901060cd439c819d113a1564187842308d2148c2ff80350431022e041809d03dd01be2c78583012e1b3c0758572807329bc021858f0b06161c55580ad05de1ce4114806f14de0bbc5028aab003621244318a69011600e2037ca47066a1014061818880730c1401c406d8ae6100c06981eb002e01bc2524015802601b400a407d808a128a036ca710f261e544f7813312da29a4535806d0b1e04cc5348a6b012e13142c3813f029e069411082c304c2052c03e869103c600fc1b88459100901b61c1820d115a05ba00ac0130086163c2c1858715f604cc5348015027e21445358097029e0694161806d11c60aaa036c01102961a44323881511c211641ac8a1f029a14ec55c81b8802b29ac5348013023e0b2c53480130b1e01b403f8015011a02e200aca69002600345368a7103c6005438886cf14dd00560068a6d14e2188c3408014823f0034536858714e2188c2fb8715023e29bc10980330d9e078a0dcc30b1079052e0218a6b0b1e161c2f285eb15f60d240dd883102960de453a80c9088210ec11e88e90aaa1cf426b8083060906960218a6b10a2161c47288e7143e191c05680c0829f29ac534814f002a052a0a7c04314d62144534858f0b06191c1988459002a03ac206414b94d62144417816e80db003453686df05ea160c2c38a71006601f408f86230f8a01b412c411f8e221f54537401594d2116401f80ec8027003453680130646047c36f8015001e0004021800d14da163c2c18a710bca17ac57d878d0f2a0e0c38a87d70bf20dbc16587cd0d0218843ff824714d2067422c87cf0736033402287be823f2bec2c385830b1e00340218013026629a417a8a6d06460054007836f0556188422d891b100a011429d839d0196047c1b786210556116c48d853b073a032c0998a69100a0114523411f94de216424387cf094a01bc18d40fd945e2062009c00d14da163c2c18a710646004c3e6868114d21164201401381fa003419180430b1e160c2c3811f14de29b4191800114d2004c213814b0806116c155414b813617f411480af0e71004e5388a6914da17d453780150002004c3ca83830e2a1be4318860f0616151c15585af08b6014207ec00d14da000453880fd02960c8c2c78583023d052e53485f712b60e0a08fc09708b2100a07ec00d14da0c8c2c7858314e21f34340840308b229a2059c3270951010e4608a71001a29b44fd88d711b21c5454c8a6908b21f9a01cca6b00fe078c02c8116801b2bec006853d065e0b72012c2cb0d02023c0d0879e801b00942c7858314e217942f58545023e003401c885509e6021c501857300862afc21d87cd016624140f54043823e00e442a84f306e60dc428b800d14d6151401280430b1e160c2c385e50bd6280c2b98abf087600cc0f180fd0bee27ec49489070f6a11a4198837b08560d2421d8a710bee27e432383830946256c48140fd94de0694177854a810f023c04a8033061500e608f8133029e160c01280391406021c006811f0b1e17942f58afb0ae6100c55a845101fa116c155854511ae23644fd84270bee10ec537852b029610520a7c583004a00e4043800d14e2047c2a2858f0bca17ac57d87cd0166053c2a288c10a3614aa0a7c573120a0cd201cc087001a047c53580390a8a010c2c785870bca17ac04780950066078c0208219072a116c1fa814f0196074c46682aa829f010404a8a710a8a) (q (ReplayFast.packedGroup 6 0x1c64222862305961ffc07680b9008a255a01cc3170d9629d401c832f0a7600fc1a8836f008a03ca034c4590b1e160c558404f8026024c22c858f0b0610fc558401380860aac534845b065e003c2c1858f001a29b4021800715f604cc009858711f6102c019830b007f14ec41e839d00a2251406b807c8053160c2c7800d14da010c0038afb13f204cc0098a7115321c643808317084e29d40e08561065e14ec484852b08b60c2c47d8032802727e4109842703820cbc484845b0dd1003e021800d14da003c10980130052003a009ca690bea1732007c0430b1e161c00780330bde11a44998ab880230bf41a6400f801e0034536804314e21c440348a690b0e0bbc2ed80ad03ce270423485ee801f010c0438043015e17ac2f285830b1e00340218a7114da013c424800f0ab200440f1807f05de21e402c8407087a26f2007c04314e221242c1858f001a29b4036804f00de003c43c84030e6602fc177803e801f212457d85eb0bca29c42c1858f001a29b4021806d0026003c027806f0106212414f4083810621e442b8407002214cc21c843d03c601fc02c864a810727e4021800d14da163c2c18a710bca17ac43c840708061ccc102832703e601fc01f80b305ea020c41f86068167163c2c18587157200a401981e3131607ac19a8191081502be5348925055501be0d383271252100a027c09b012e0d7a009c00d14da29c404e800d14da013c1778a710b06056437580f70086163c2c3801309ea01a43f4849f0075004e027806f0b0605640068a6d0dd602ec12280430b1e161c57d8007055625144058479016e29bc17780430b1e160c2f285eb00a6004a04ec09b012e0d7a037c5830086163c2f285eb000e078c02c81a705de251453a841d05560814405404f813a05640368043001a29b42c785830b0e2bec037804f14e2026c04b835e809f00440f18059109224cc4318ab914d201fc177804f022e0cb418280af0a1612bc04c81ef01660a62057c2ef007d027602185ee80fb29d40f584950fa101b602184690bdd00464248327144a0042027c0330b1e160c2c38afb095212ac287850b1502013a01fc07f03c60164528400794d6003453680b50b06056438d86eb000e00fc5388007001a29b405a858302b21c6c370879512da27d453586eb01ee010c2c785870bca17ac09986f9120e0a7c1558469015a243c1a4806d0c8e0cc403e879505de03f203eca6f0e22114c38689b5011a067426a406d8e2a07942bb863114de095c4448744807f29a404b83bf01760272003ca6b14e2160c0068a6d016a056438d86eb01ee010c2c785870bca17ac57d8007048a02ec1358269033a00cc01f81330bee2a641f382ab0ae629bc27a82f508b601b402980ae807f09a4135826d14d200ec05c84c508b21034185803f0c422894066807d0fed001e538800d14da02d42c181590e361bac04b8a690266377c67f8c770fea0a146618ccf181608cc13d863b0f42026c1af8d8f06ea002c34682e915321c8c65080f70bee32342b584210f02274c6cb8db10d2e0fac29f89811d1a0f9c27a8a6f00860aac535858f0b0e17942f58afb083e032400380ea81ef0b2c3408242816b003c53540b3816a0c12043c91b055501be28880b3034d004e2f78b2b14de242440586a9040a0cca008c8790805003e0438a690026003453685830b0e025c0078245002229bc056806e802302b439c400f84d6021c53480110b1e17942f58afb00660c2c133826904da067401f800f064618843e780cd0946257429d40b994d20c8c194807f03d60c1442f403f861629a422c807f03c6210401f8121060a134c194839e813b29a404b858f0b0629c42f285eb0f2a1e4c4b684c504d206741358033061600ec236809d07f60cd411e853512b902762c784c508b2010c2c186c9081a287c1918ac103c500ee534845908060c8c01d40878266160c009804314e2003453685f5010e1e542e6871b0f9a163c2c385e50bd604042c18013008629c40068a6d0bea021c3ca85cd0e361e344fa87cd0b1e161c2f285eb05ea1ea43f48033015a1c3412c826704d206740b6809d14e229b42fa87951045027605c82ab061e25b4082846908622644046853509aa086419183f906e20c2c0b78a35013a0b5453782d702d603da080c5f90e221c5453782ef055603f622d849f015a1d0c082873914ea0674187871708d202343fb40f7869e27f205cc80912760d2445a888b061d021e0068a6d0266004c021858f0b06161c2f285eb0556116c05c80f714e2010c0068a6d0f9a0f9c17a85f7055624946c78cff18ee1fd4142800b0b0e160c2c7813300261c6c05c8cc3199e1a341728e8d191a29bc6ef85e50bd6250413d856b0c761e841ba8087001a31dc5368afb0b06163c021801314e21f3409983e70bee2a6427a82ab0e36250413d858701723a3467f85e50bd60322043c41f000e02b40438105042210843c089d31b2e14fc6d889810d2e0fac07540f78ae6100c12280bb01a629c43e685f7153213d453784a300a602be2fb8a6f040a08f42ac880e810f09a41324007811e026c2c18a710086003453687cd07ce0bd42fb82ab0e3629bc57d81330bea163c2c3800700a601643828823064617f437680af0949001e0218a09141629c40068a6d0f9a0f9c2fb8a9909ea0aac493891914de161c5448a75000e) (ReplayFast.packedGroup 6 0x235c108458d8b52155400384890b3d162e51885e10b3219c2212c08f08490e5e1cb86148b0f29a4341835e8b07017c1d0458194f20cec59b887e89a31e64268457f983a306c3b481230449096e53588910142096a1cec0f9073911be0c9846f0a7910ee1ed843b086515de5378c8b0bd214ca2b5c63b0f41155e2ec85870c11155627f8afb06a9045653b84c515f604522a3c9250851150e23489c0837b0cd40de81ea806700cc33541f583ea29ba29fc3c914ed14de41a85dc8a6b20dc4ea88b689d329d419f84e902010f7e1ef86e888ab1a5c34c85991b5d10d64a0856a81cf039c08b403794de05ac01b40d386ea1a6c6d783eb08a9030e06180d3086914ce64a8a328a4f2514468452586e2163218ac1f9062a22ac027448f9432174c53a8945091d146e2ec83db0b16250a12ec73904b914464d98a688a1f1c4439088ef14d9142e46f8de689ef338c67b44e5993e32843bb877d1509138650b898489bb0f6c11544d787b60f5c4a1436f8f0a0dba26ac6850d69134e48e89150721131e3e987ea898b29dc2b4836b039506760ab819c897b25c428144b3834a26fa255c457113912864cf86f30765123e2ec85cb0c1507d60af81fb03e91216428838288f317a453641818302225a239ca75128a20aa236c93307c9118e53c879311a1114e4858b2f12110efe24188d1077d0cde1348336888317642c0442f866a15ca216c5b90b4e052a215ca6b00a625ca211c7c50d02232a210c35710c5095e534863104ae189c030812f0b9d10563b4877913c20822208c0990965103e04d8786848b0b14122405794de07fc02b4309862e0c2213fc04704fd10362938a7687f702b453543f592da24cc44643e183ca1ec40ee43cb8e0229c21e4c54506d625c2057c093015d01f646b88d914e21c5403e402f85ea29bc029802f02ce270c2e743c38b720cbc3da43c191a229d21dfc47714e90eee241822714e90c1651883051b7109f61b5841084f309f413c439f94da15140fd81d0873b39cc35789a2872f2c5c309439591821bba1c6c45b05550e1619284bc835f29b42a285e702aa277a02cca6f035e0164110437b94ea1554272810086f3094c512436994f2251443e427986d2000c13c81ea83eb29bc0fa8aa303ed096e03b825a86df1de44d2820886c723341844361868210ec21743598d9621f21a8c3d70c010d3e2ac856715050d36065857e868b174c23b8362864f16e42c1860a8637069c298413d827a04ec4114309945e06ec58e8608860b28c446288a51b6d0c0e40b83f11c150bf644488830c5d01ae53585cb015a0bbc27e85ff00d607aa062c12901890b862ec85c711690b7649b880085b7034c06f84a685af0b2c327410982120cd216ac349106e10ca162c04d06190b0e1b886d48583172c105835714f10ad615b8958855f16ec2e2429994ea0d1c3604033928200ca05dc5b501750a4e3a987df14d90a462fb86230c4a29bc17a805f052613d40ca8a6c84f72a0455484a6823f04f408f4265856a327c14287f518f231dc5688ca084c312144e24249809a0aba123c8f314f109163d98a6884870b6c331402985b600a2120ca8f14e108c646683db157108be5178aa4844f2b1453b4221951229ba084c10914dd08563e382408423251c10a420f8ac22a2a0f9ca9914e1079e5318a7083bb1c7c39541cb839629da05bc0b714e1073e5038a788237024c08d4115822a29da0a0c481028107064638a66837b02542b941bb910e29e20d3c021003a08220d2c32908761bf20cec357153506462e885c30fc100964be80250f7d062e1b68473063d05be0aa816e831319ec30e416f8a9e15e20a9c6d914d9053e29d80508067123c019414b94ca29e20a4c32f0849051642a88f90ded04fe42a8976824316d419384bc823f29d437a89bb12ca17ea08ece7f1d6e26b2080ca7509c22b1c26e40fd8a8608c207bc08f048503ce0cf8a4481d709a40c540d788ee07ac24a832d051903264148361111e22941ce40bf8f1a2864305405780ae0cca05dc095048902e62a28218816f17e458d82d2816b1f1c31383110c7a1a0c38140b3812a02be21f8406810f23ec31a840a810b29b43e6871109ed020e53687110c2101f6538878d088a1e22037ca17132d01b653b853b08fa1bda034c86d03c5011622c80450811013e29d895e80870254501403b88d2242a01cc72114e100ce6458a6f14da31dc2f48a20802b0d2441b842e801f032c3fe4007800e29aa006c5d51bbd001e538800d14da003c53787110b1e160c42c8015006627e40034033953217dc16586810aae1ffc019803a802b0034536800f14de216402182ab08b629c4388858f0b06161c2f285eb0266246c5348085009e27e44fa87950f26201c543830f069211a40568431002a00cc1858069015a021444d8345060601fc01c406994ea2754315816d04c206740a2404f94e204cc534800d14da003c5378859010a010c155891b08b61c442c185870bca17ac36f84a105ea155c056803304be0c2c0ce8144807f29d44ea88b4807b29c43c685be807313f451c803c8053198c4e9401388d224cc218400f8026025c034804f0066003c00984590d9e001c2c1858715f600a410981e306160c8c01f4029809e00cc007801308b2001c2c1858715f600a401c804f0066004c22c800713f20034536858314e2))))) (q (q (q (ReplayFast.packedGroup 6 0x26c1948629061a1b5c48c817f033604a436386cd03ce197c0bc82b0816f00e42d480b708160cba05bc3f90f8e1d740c9854500c20bd40348333016e145c02885ed066902de1fc80b70e7502ce0c983a080d30bd4030809b06a60364070811680c729dc0f3875d05ea01840318a7501fa02cc034847c816f15143c183df047608dc05b8492816729e41b4894500fa02fc0d28113006101a603082f50eba079c07e8195034a16a405986d703de0cbc0d285a901661b5c2a287c70dfa1e0c1ef833f013608ec11b862904fe076420c810502ba01043ce830b00d2286420b83ec81fb15140ca832f0dfa1b740b781550292109411b85e7016f01040ec4063832a0bd41a54039865e1694201403594ee001c23e8145120d00c62ec849f0a1100b600b876e805729b4023803914ee00d40318a6d016e00b401c8a7914ee29b401a805b0062085c10d8a6b10920f5c015893308a6200422d8a69012e03b205bc0b90a8a04441b8879f0a4614843a3402b94f229ac53686c9015a10f421c85ff05e608f425d85a30bca1e7c1f185950056124a01cca77006a018c536803910aa212405c403994da29dc01c85450f3d01fe466828a807329dc01a8a6d042e086c0168a6b005606dc01c807f053e02b42df82f505e602dc0eb8a7100720b4c3c98795033200ac00b801b0dae29bc10e83070ca607341ab81ad12520cc407e882703621bf20ebca75015a06640d8893d0ca2068411e85b301ed01fe53b85230a32147c0168a6d14e2066401c8035036e005c00d86d714de018c10e8a6b015a16fc17a82d305361e543c9816d00fe086437c88d707c101fe534807f00020e0c32983070eca29d20e6c38314ee00040cc807f09e629a2088ca6d0a8a06643cf403594da075c0e68acb14ed00b6536802d006a075c0e68acb14ed00d6018805b022100b6016803502210c6e2f789691b1e1a4c18d82b6886f1254318440f99ae107c4ce43c181f2385c42243af883e18b21ceccdf06f7107c49643679bfa1a8c707879b108a0e721acc1cf12c621c21a3c48308ee0f021a1c5d51be637e219fc0970e99038e20580e3080a29a404d845b0f8e18a216bc2f504bd0b1e1ac8a788123007c00e801705961f143e6809114d108263b48208858b1f1c26a4299858e055429e81930bc50a5621a89e912d2368c349857f056d0a2e4928294849f36642b7424b800e172c23e83d70ecd0856526864e83630f64490412794ee215c57d84f4824b17bc4f487690b8100e60d8803914dd044e53681930a8a1bfa083ce7b135e39f2080c59700f6183a07fc5650aee31e207dc3470ba6119449740f594a627a2078c57b0d5e19cc11686750aba3a0c7398e69092a07ac19f8366808709ac02140a1946e184c03dc5991b5501e64718dde80ef14ec027821908b6290203ac1e30bce0392033ca69009a0b1420784d080ab29d41a384770202019c24a855f14d6119402a836b076e0eba033c36b14ea157c535806705e6005c274850080cf29d42e9828b14d611940528a6f0abe0d1c23b80f506f60284033807500f2110c03d84470a7214bc07d8125023229c4287807701e2085453840f181e2041c12f40778bfe0bd41254067814229ac23280a514ea174c1458a6f0abe0d1c23b80f505321eb41bd84370a7614bc2958a710a1e0b5c534807700ce00ac1a14077822601c403b8127150603fc10a411394e229ac23280a50226093c5568634842b085438642d78bbe29aa050ca6b14ea174c050424b85ae02dc12546378f2a090231ac2f50bf118c623b84ac8c5f1b5c0f5803503a115962b28a331176225421a462585f6205c30e4621947a107c496461d85f21aca30ac9e90f6e17ba2e4ca6b05de204a2c6c5b5108d040653a855f02010b7e1eb858c83e31f340f8416982d225aa139c5fd0c75028616f82730142097a2c6c5c90b19178621a89e884a7094c1bb45d799ae107c66f82d085170a2c53a4233846628cc45d889514a515ae343856a84af17ec2fe868d0c7617820b8c2f504ad047e0b8811e8347175c0d146139b8e2602308cdc7131d183e6e3869e88ab37144c743e987d21152305c3e91b610dd61ba845484cb0994667460784ca3342005c26500150a161428cce8bfb0a1466845fb850a002a149c2930cd117be149866a8bbb0a4c66645659282199a184c9410ac908ce1198666816b02d453440278a3e144c2f3802706650ae61848a788487090c15c459b8e221f8c3e087bc865b255419645838b0629ba21dc8cd0875163e2c783ac8a4f149c53c406f80de29e2211c2cb084502fe05f8a788943128453a43c3943a0f0a13ec27d14ed155651187c88593166c53c40fd859203f21cac39514f10d8e1b18a78831f17640c743e394f2172c1f1855489a3134453445d18aaa29e2107c20f14ed077642581dc852b21243ec4287991a099414385d119fe0a542ee87a08ad71a342b545e18f420a522b5c56b05291776668863a8baf08cc2b244f799ae107c27b428b82d60a2a2e8c00b19a21a321cbc39714d913a653a847709d117161c78d8e8b7f023449581cc865b1bd442142db865a0b6c20245bd8dea104a10fc21f0af516ae3b483dd0b56150215dc56705750a96535805f054916ee0038a948b5f37cc11c418183022232294ca690c82065a27ac4f50a51167e35e8a308b1f001c25b42119092) (q (ReplayFast.packedGroup 6 0x6d42ac865902620f4c363404794ee01d400385eb0bca01ac2d285930eba29ac17a8061065e14ec023845b08a600ec1eb82f514ae02b41f186c90616081407e815f03ed011e29d832f0bd617942d2847d07ae011c102833303ee145c02883350116104203ac4b714ed01ae0088a6d06ee12c445f8426802301ac4248011123e01d43ae80ab056219843f8803b0f8e018448581e1014902ae0bc81e6814b195408681b5156d01ae0358011014a0f5c42a858107760cea052c06b00220f6c48f890880d701ac008891f00ea1a143ae82f50f8e0184033851102ea0ac432c84fb04921ca40f3406b80d629da03ac17f02fa0b12035c011016601ac42a8a6b0a8a1f1c008868500ea0bd403080ab0a8a1f1c008868500ea01ac42a80d10326247c234890d014a07fc17a8a46815702fc0fd80ab09b502fe0c98011014a0dda059c13314f102ae05189c1016617fa052c8c30a8a1f1c3428075015501ae00880a514ea160448f803b00c2114c05f81ff03f601aa05fc0110326247c48484b10a8a1f1c3428075015502ce0948ab6815722fc21381d0814b00440c9891f007613cc2298a7914d61d7417a8061083a171c54881fb0dae13f41a080c3015213b44e6805d14ed01d6024804d0a2101760b3830a8023004403a805d08b6234a02ec0110eba0bd4030805d14ed01d649288d280bb0f6c1ea83d907ae01741ec847702ce0c2c113405d94ea0da40a585b900630cbc16180748023004442480a514f201740fd81ff0062116c0308453121611a403540a58062116c02e86dd0022112c2a3890b08d2114c05f84330bb2174c1a48a7503ce05e40798317111218aa008ca770062115c56d845100ba1b7422d875d002229e4052817b015617ac2d081e701c61ca40be83ff049102ae018805d08a2115c00881fd040229e415783aa814b07f41008a79055e0bd44858469014a17ac57d85a106a902960fe820114f20abc15d85a109fd0046018845708a2363c02e86dd1592080422d82030eba0bd4030834b14ea39a40c880b3017e00442b385691b463a34155885111b2039408b80f303cd0046018845b00ba114422b80b308b21f1c17a80610eba17cc36e8191017e2154564834b040207ec0ff812b055622043dd88cd08fe00443f08139086610c405280ab0dae078c0658041017102fe229890b08d221a2059c05d0062114422b81910eba0bd456480610696116436e81fd040207ec0ff845b0f8e02cc42a813f017e15a41a7812b0556233400840bf90aa072a059c2f5121611a415d8110802311fc2d6842f013601dc53581d301960f4400882ac80bb017453b406781b6039a02ec05d0062116c3ae82f500c2064c0f78333083a05b42b185670ab2212405f811900ce200444188490eba1f1c2a380b280cf29e42e58066817f0ed403082f50eba0174400888308d200c422d8a6b1092218c29e8193066615642b3856303de10743e385470bda02b409b85b1025a01f430d804d011a0e2c05f4137900211a4535884914ea05b403385c9021a17642e181310c56070c3198626816f05fc52e40b394ea018403385d90c56296c311406785ea17b4088405d94ee02dc030875d05ea019c02e841d14ea07dc0b68e69066604dc101803108ae11446c7845b016615646d18e8d022e29e42c7412b90de21d44854117855632340058309192a28cc303868d1c2e0fc46ef82f500c2001c50c833911b23adc0318df30bb2335c31d85ed04ea1a54088886f12da36e4209869b18f20fac21a8cff0d4228043d08cdf129624b451b8d971bfa36ac7078a31108a16bc312406794ee02dc018875d05ea01840c983330ac607bc0b6845b022e116422b845b00c20bd43ae82ab11b2064c20e8a75066615642b3856303de05b42a285ed091e12dc03181db0222286453a87c710ee05144b683b30936126420989610da618643068335093a019a08bca7907fa11f4170813f1106242a088c90b14d602b42e78013066a04ac11e40b794ee1d7417a8061016e0174199851302dd03f6229890b14d611a42e7839900d50396289816e816f29dc2da8e8d016e29e4018845b00c20bd43ae80b3055623346f988d91b46017419985590ace07dc0b6841d1cd2158c75b854f1cb2323400582030612325451986070d1a385c22b8adb08a2363c1f88ddf0bda09d4072885510de25b40a2846f1b72185c63c843519ae18ec5008cdf0d2a0b4434d894b07d628dc3508dfd0f36383c42280f90ea239ec24b86d30c320cd402680e281cb1d7417a805d00c217b4018845b0556236446b8a750a9e242c5358469110617240f3842702f20c5c31585d9045e08c431740b78062116c05b8a76817f0cd407140b78eba0bd4030819303de11f4199841d02da04fc2b183b51216242444187aa813305f4186406394f2251405f405d832a079a023c32f0b4a102a018c0310dba1bf4197403194ee064c2a28031009a079c39481d080630524018823f00c500c60f38179032a02dc53c875d05ea018420e8a75008e2864070836900fa29dc0d281130061011e030875d05ea079c0ca81f706661f1c0a48069047e29dc197854f05ea01840718099065e153c17a8061008e01441c9851500ba03941858065022d026619a808b0132129a070ca79017e180c46c86ca816f29dc05b85a900c71b7403181b30eba1f1c203840b051e) (ReplayFast.packedGroup 6 0x29e43c6858107e237cc6ef8cff17e60c245348a59191a325406985fd14da080c63c84351402081c3d0828700e20fa41f586a10046045c6fe8e0f1cb20b8c6d180c51b1e365c6d5832f0f8e0f9c17a8a7707963adc014845b015610fc2a88e691c2e211474680110c3a031c2bd402980ba29e43c6858107e237cc6ef8cff061229a452c8c8d192a034c2fe8a6d040631e421a8a01040e1e84143807107d20fac3508023022e37f47078e5905c61f1c0c18311078200a207ec8171d1a19ba078c3db07b20f5446985b708b600c202bca7714da14f41f88a690f8e37cc0c18e1700ae0462063c817003203f2062ca7714da14f402e8a790f1a16041f88df30046377c67f830914d229646468c9501a617f41018c79086a280410387a100e2045c6fe8e0f050e0fa41f586a10f8e0f9c17a83cb124a21241a980c70306234c0268a6b015a00ec21581510862031470b8844818b123c17d8e5901f200a653b8a6d14f21e343e383e705ea3adc056803b0856028c1f78e690d5e39cc7418e8d0d75004674683f11bbe33fc1848c8d192a034c2fe8a6d040631e421a8a01040e1e841ba83eb0d4239646d18011023215fc01440119d1a39641f88ddf129628dc6fe8e0f05c61ab470b8010814714f41a240739cd2046202fce1714d2249446983f11bbe37cc08c80810b6a10fc0518073018900562a28111002a0fcc1fb83cf0669017653b805d000e12da02ec38714ed016e02e8a6880af29b41f7871303fe065c02681d0804729a453b802314b20e1a011ca7714d2015c011805b14ee164c3c6838680b729dc1eb85cb00b5008e53c878d00fa17d41e5802314d20d7c33f85cc804712fc13e84830902155c53b836b054a016c0d880231252201202dc56914d6017c23282ef03da0e842e4805b0a05015e08a8a790f1a29dc53681930ad229a43e383e705ea015c0fa833519fe080c1848c8d192a034c63c843500e2335c5358c0b00be11941488221015a172473480f11cb20da424784dc81e3385c53c878d0b020fc46f98ddf17e60c2464a80d30bfa080c21a8a01040e1e842fd868d05d20fa41f586a1066a3a3475b879b065e03c4056846500be29e43c6858114d229dc492812b0bb208ac48783db067a218c097885d09a103c66c78d97010e37f4707884501f2187407888170ed208e414b856f0b3d04ae0b68a790f1a064c25f84c5065e120c26683270256226442e80e28257242c442888b0c55045608a8a6c80f737cc362807b1bf9049e6f983f10d4101ee22a807b0c21041e2b68107150904661f4811707d60d9a079ca6b181603ca08bcda310ce036200ac015153d044618f889308d2203207eca31047103d61ed835081e715fc33240e99b3236ac2cf40e789721a3a072c84501f21ee411c891681c333b41378cea81b7008400f82768033005c00c827681b328dc25c808681a729fc2b240d19bbe0fc44ac40cb92461552061ca6d18ee1de407a40bf86ae242205cca3d06f502de2c58de6814306a40d5407199ae01c203ac56519ae01d405040b584e6095c3d080d281670d3c19940ab875208fc20540a58f1a1322005c00b14ee1e341c340a199be0dea02ec05d016902665188610811728c44ee405d836a0172043cd97004d01d650084150bb901c6500839c80d7280451e40698ade162a032c1c9017101860bf809880bb26644cd849d0cae155201cc19314ed00be451863e804f182c050401182b61aea005c00b070e29da005c01114da01f4030875d005e29dc2c980270072052c3e3845f001614ec19785b902f621543e3884910f625b423a867f0e9220141e1883b01d218a41228919036a05fc0c682b10cb219741e985f10d8e187c03883bf09c500e65358a770b261d74030822114e900be0058a77000e2154036402794f2286437582f50f8e111403e80e102960b1c0ed845d0cfe1d240c7879c801729dc01c8a79002229b43ae82f500c2079c222807d00160da41638a7504260292005c75d002200e453c8a6d00fa0184222806700ea002c431890908b61f1c22f876b03ce01ac1978a770b260bd401383d9014a29d42db87b5005e147403485e6805f29dc29d832f047612a2013c45b10c6019c53b853b065e0bd401785b7017a019404585130a3a009c0f68087009d00be53b853b14d60bd453a847709161584295829f06b60dc402e8a91005e019420440a58a7611dc2b0805d10ad022e13884a90a2e1614185407585ea1db2005ca770a7600e453c8593002229b42968a7500160da403e400b9cb229dc29d803914f2164c2968e6914ea09f46d1875d191a002c0088c77181608cc303868d14a63a3475b806b07e2377c53682f500c233fc03e85b70296283c50a807511a6249448c8e17053e241c6c78df303c221d4172846b1b72280434d820707d61e84350894b0f3628dc6fe8e0f108a0af407c88170ea216bc73d8e7d1462269c2828dab04f2335c4eb407594f201f453b832f00ea24a418e809b00ca03641af808b0902179c1858068811729dc29d823b095101d6033876c80d3008c402406788d2241a023cd8f181629ac63b8a6d14620c146db8db90afe0b9c1e288a506dd00e653b806b002229b403a85e50bd6079c2228047124a242c3e3864100d224942d28a7714d60f5c3ae82f500c214ec01c857300ce0dfc21e8931016e161c27c81270562))) (q (ReplayFast.packedGroup 6 0x29a453887950f26335c2eb841f19be0ba40a183eb065e25b407c81550de239a453b82bf02c229bc53b81210b6a1e543c98a69065e256c1ab82ab0df2116c018416198f210d467f892d022e385c14f8df307e21a843ac82e3108a25bc35881671b1e365c6d58a3f1bce37e440f8e5d09d603f411680f31d1a157207cc15d14e21e543c9896d14d2377c5f9830919860a1407f863b021e332c2eb82e902860fac66b8cdf083e39646d18c8b14de29b463b85e90f9a1c4453b895b086a27a41ab866d022e03e45348a6d12b60d5c29d832f0b6a11dc3fd814d05561be422d87b5011e02540dc40f994ea39a41258e17053e241c15580e30df237cc49b89271b1e0fc408887591b2e0b8c4228dab003a25bc6f38df9103e39742758e6f01f21c240b0416783ba1082018c7b5011e00c20b0c7e30c9d009629e81550b6a0b2c012415d82ba29dc53685b502de055453781210bee0b2c07b81a1035d00ae01588fe82bb29c45348a6f0f9a17da0adc53b08da031446683730552138a0a7c46d119a0dcc154814e81ff0c2407f411d9cde03e607c811c827f37cc1f8813e826f365c093807b026d04fe350813e82630424098414582b61592049c9e90412185202bc01100ae22e40498a9514ee015c008814514d622e404985bb0d9e11f412341458022015c49988b914ee11f40a28906812729dc53a8477012629e42b0853b0f1a057209fc79b027d024e53a809314d50576008893314ee015c45c85930b21024e0568a7280af0574008805702c2059c466878d0b6e0cbc22c8a77018a14ec1b9883d01261ed20b3ca7502ba1e3453b85610a76004406288cd126616440ae878d0b2629da0b0c15d002224cc4668849120d04e60848138826304c4116415d870e29da0adc7b70a6501c611987b700e104fe3ac813e82931ac407c83891cd1046672e81188287368c34d84b906e904fe3568845021225bc09cc22d1d0604c209bc79b108a1ab44b781091d060b64098c55d01e504be70582ea825b1afc740412b85f21aba08fc2f91ce903e607c86ae823303e473a41159bfe3842088cdfd0d49043e2fd868c82133adc33940fd9d6e19da079ceb70ce903c675c867281cb3ae433a40e3920e071448440d388d20bd408740cf88d205c2065c147023d031e29b81e4818b11f41a340b58cfa29c2055c63714e1028e0f88a6880fb1f7453b407380e60a4a03ac32d14e901ce2b285dc80e3068c519405f87d61a8a004c9d90011015e53b805700be29aa031c143150207aa02fc74314e901764b4850a80b71de418d4057802202941c34051981629ac0708294808f0cbc2924029819e0d32011c88f1656224a00eca3101e6167a00ac9090852235c38e401180221d0c5354011802200543c68a75003a16044a7401d802a29dc00384b6802b0e1c53b4011802229d43a18a6a802329a43e38cff0046017453c8eb70f1a0f9c52c858103ce004403e85f51d1a052c1b485b9142a283c02d809b14d60fc46f98ddf061217ec6468c9501a617f434680571b1e0b9413987a106ea0fac3508e591b46385c3cd804714d229dc3c683cb00ae0aac22d832f0a76363c6ef82f50f8e37cc39480f105860c3407181b50aa239a400a885512da09c410985e6802b29a415589191c2e02b472c8309191a325406983f1120e019c49b842b0e821c2419a80b50162144c13d401180ba29e43c6858107e237cc0118ddf19fe0c245348a59191a325406985fd14da080c63c84351402081c3d08071022e37f4707828707d20fac35087c707ce002c17a8a7707963adc6d1801101361a0c00a805d14f21e3453487c707ce002c0f38023124a2124014817709a206d400e8063091e032c5158a2706da014200eca6b00ba29e43c6858119fe0c245348a59191a325406985fd14da080c63c84351402081c3d0828700e2008c72c87c707ce00a4746892503ce05dc26888d310920044341809b05ea29dc75b80ad007610ac0518e6900bd00566c78d971b5601cc0318369091e0f6c00e82391d1a0b3c17d8e17102e1874734820f0ac215344c3885514d602b42a58015085d01ce536878d14ee37cc72c80f105c6007411c82cf01f2385c07e404797e631dc21a8cd71b1e0fc46ef8da314d237cc6058075022e365c6fe8dab1c1e011c072405b813e0f0a02bca691092218a00eca310032089400e85b5085d01460c589cb105a0442014ca6900ba29e43c6892511a6212453687c707ce0bd40f38a7707962964028806306d2123c515835700b6067c53580ad007608c4218890f02c20d241d9856300510146535805d14f21e342c083f11be6377c67f8bf3061229a452c8c8d192a034c2fe8a6d040631e421a8a01040e1e84143807107d20fac3508023022e37f47078e5905c6004449288d310921a0c66b8eb71b4629dc01d8e17108a302c07c8e8d0f72397440b823901d20a5c3b483dd0102028c03940298a960422008ca6d00ba29e43c68a690f8e0f9c17a858114ee0f2c0088369091e0f6c2da8155022612cc392845b085e08dc1c0401194d629dc02e8a790f1a29b406280f11816396402e8a790f1a1604062832f1b1e29dc536853d19fe2fcc5348a59191a31e421a8309192a034c10180710bfa280410387a1050e377c1e58eb7004637cc0148855041e3a34734805708b602ac0288e17002210fc2bd402980ba) (q (ReplayFast.packedGroup 6 0x363c70b8e6914d23964746813f010e04cc6ef416194d2113c0b3407d97e6330c5388a6f14d229dc00480e90e221f343278cd7083e05bc2fa80ab1c2e0bd42f4836b0a761fec0ac84cf1d1a208c03dc3b919fe02ec4b480ff1996337c4968d991b1e15bc5188309050a18ec3d0856b07d2182c0808c77181629ac7348a751cb2322c09b846507de01ec1ee8a4a80f7182c5358e691cb237cc093807b07e202b46fc879b108a207c4b78e5d09d601f41db808d043103a66058e6917e60c24661828501fe18ec67f87a10ad639646658c8b14de29b463c843500e60fa40b08ddf07d6385c66b8171083e36640138e8d01d229dc5388a7502c6120c06284630f2a208a074c13f1cf639a453a8e59191629bc5f98a691be604fc1f881111cfa1d6407489a9134e14146fc86790a82379c128859e82e706bc2f38a930899058e53b8a6d02aa1fea0b0c13314d100c610f8030827328343024125881e15ba05dcc8b017629ba00ecc8b14de29b463c84350039048e538838303e5047e487833d094904762da86f0820f130c26684ae81d33964734884512de0bec358810905b203cc2ae84eb1cba0fc440f401d93d21ebc00e400980120e1c53b40c194f2172c2d383d70ba101ce6058a6b0c4201cc60e8c1b0ed2048c2e040bb94da31dc2f485e0810303a46f3407d9cb229d473483ef0239014653a849d083500265348009123e230415540319cf6020424b802584d602ea004ca77070e002453b401d97e629a409289e8801329ac534803114e2002401283f11be6377c6618bf301fe332c18482850c76175c20f8cd719be33fc49681170eb2043c174814307d61a8453a84911cd203046c7801d1c2e211417d824b181605dc6f38df9103e290c74680b8803b368c20f8cc317e603fc6658cd719be33fc4968d971b5629a40188a71001200941f88df31bbe0c24142863b0bae045c3ac810f05d2050c1f586a114ea12447348c8b14de29b463b85e900a23a3400e86b7131a379c12582fb1bf204bc03e40c194d200c45388009004a0fc46f98ddf198603fc6658309050a18ec2eb841f19ae337c67f892d022e1d6408782e902860fac3508a75092239a46d18c8b14de077449282110706234c7468c0b02c229b463c843502e203a46f38df913920bec70b881f148602e42da847d000e11c203eca43017100ae4ad83830e69009653a894514de275449988cd00ea0bb41538a6b0a6a20dc517894908ea00940b68755049a06741fa4025804a00ac42881a50706135a015c9d5106e00ac38880ab016a1d541fa402b94da28bc49989490a6a23344a2802510a225b41c181890df61c9c38184b500061efa012c9d5111a244c3a78919042900265358ddf19862fcc07f8ccb06120a1431d85d7083e335c66f8cff125a045c08782e902860fac6458a6f07e21a8c70b817b001237cc08380c118f210d401288491d1a363c0ba8de7181601f408f402594de05cc46b8a7111b21c741ed8c8b17e6030463c8435020e00246f9817b14d2385c6ef830919860a1407f863b021e332c2eb82e902860fac20f8cd719be33fc496811707e21a8c2e98da31d1a00941268c0b02c605c40748de7023e04e46c781dd124a0e0c01d8155089a00aa012ca6f02e6235c53888d90e3a0fec2e9800907b60d84083848b0c9e226c012417394d229bc70b83f1001237cc6ef8c8b17e6030463c843519fe107c66180ff1996335c66f892d055624940ba8de71b1e041c18482850c76175c08b810f05d2050c1f586a302f6302c0b881391d1a047a060c107001229a4537803114e2174c1fd87cd0e22256c22f80ab016a0d5c2a981e512da1b2c12684690182243c32384cb09820cc41464107801237cc0bd8a6914de29c470b8ddf0612330c14280ff0c76043c66585d705d2050c1f5841f19ae337c67f892d022e0fc43518c8b14da31dc3e6871112b6117c05584351d1a0d5c2e681751b1e379c028811e801305ec5348a6f006229c470b8ddf17e60c24661828501fe18ec0878ccb0bae0ba40a183eb083e335c66f8cff125a045c1f886a3191601fc49988cd115a0a7c0048d8f121a214474687e516321f8c49389190706302c08381f314da31e40bb843502e2379c09c83c70d72211440f82fb02e500266ef8cc317e603fc6658309050a18ec2eb841f19ae337c67f892d022e0fc45378a6914e201fc6458031115a0a7c42883830bee1f3463c843502ea379c1e3810f05d2050c1f586a31c2e211417d8a6d0a8a24cc466890d0f8624644938d8f06e6002440f81790d7105ee2d4800709121b420bccc0b00fb05c409c40099d1a1b8c004807d000e05ce0b980b91cd6290a004c56d020e0d94004403f85aa00fa08fc759108a0bec35b82f71bf2207c08f41779b46363c07f8ccb19be24b46cb8dab191629bc5188a3f0afe1672028cc8b17e6335c67f8cc314de17a402841759b46363c6cb8dab083e335c66180e9147e11e4207411f9cbe047c05c838882e725141504171883e335c6618bf314d2103c4b481258ebe17bc09281730a810586388824082bb397c08f4139991604e40d382948273368c6458a6f0d2628ec14a412b830e0c3205cc12b027101ce1bd80b90f5e01ca073cda301ce0ada090c5410bdd03e61c483cc806329dc1c3815d0b6a39646ef8da3198603fc6658309050a18ec0878c8b14de) (ReplayFast.packedGroup 6 0xfac2b28ccb19be24b40438d970056302c2f7896900d2379c018807300da083c05c402f94da02143e687110722166c54289cf136e020c14486e10aa606240fc89ab005d034e05e8a6914f223341bb40d185ae0972031c2ef14ea05ac2b0825b09be018c40c400597e631dc21a8cd71986001202dcda300b5032e5348a7914e21e343e385f714f229c43c680bd14ea29bc53b856108ee14ec53b8a6907960dcc29540c5877e0f2c1b9840c80b7016c07340c392da0a7a038c07101fd02f60618a6b14ea02f43a18008817b02f453c8a6914b1030e53a80fb14d502f65378a750e8629aa05dc13d06b902a65378c8d015102e664582b6802329c452c8010816737cc1f88758816329d44a283190116032c1ab40a98406178204ecdf301a1022e53c808b0c1101ce03980f8811f28444dc84c6804b0554075802501ad022e59a860280e7211417d8a430171003640f800d00d900460088a6e80db1ae4181403187e20f1a015c3f10d45005e00b801f0e162b0c4df400592d2024c00280c28007000c1d68a768007000c039847714ed000e734807300da29c40188d8f14d2385c099809d005629dc72c8ddf0612330c013828518f2159431d86951996175c1ba83eb0006335c2a785b502aa0cbc2538a6908fa044c67f808b010e023c746813e811f16d42bd808f012a10fc3c388d2811f16d473e857b0a0e0254217402b94d229c403680310f9a29dc22f802b041a0b0c1ab8928805729a4538807314d602b43e6800300da04cc22f848103260bbc19785b502aa00c42f381b10426023c21280f70e4a02ec4b68a03085e114422b8929038e02a4058826d00a6235c01580b2813b027453b407382de01b60018a6b0e8629a45388a6d0f9a29ac001813314ee0bbc22f85b5065e01b424080730e4a02a2039cbf30612330c1428c770c7633fc3d08a6914e204cc6ef80311b1e29b40368a7708fa335c04580871b2e027429d8e17181639647468e6907e237cc3ac884512de363c1848cc3004e0a1431d86950f420dd46ef83eb0d421e6c1978a75027e01cc73d8e7d1cba141c4d48505134e2404298886b06de28c416681248163120419785b50a76179c0d8808f085e02f4029839901a6242a04ec8ad018901b65348a7102660cbc2da8a6d14ee14ec3e6845f000615e4058814d01523a345348133065e29b453a8a770a7612b42da80b10062363c5f983091986009c1428c770c761a5467f87a106ea377c1f58e171cd2302c0018e5900da335c0458d97010e03846f9813f024e0fc43ac8e7d0f36211428289a712de21ac1b78073059a103c04e40a994d629a417787cd10aa0c2c04787b501520f6422d842f017e00ec2158872813b027472e40e18b6a233415484e3012a1ed2067c335080a041445040c5853e1214062409d80d2240201cc79511aa1822018c039023a00c201cca6914e204cc19785b51092151c49288d308960f942348a6b000629d453b853b0062055401c816f094e120c04e86d3019e0cbc2da808f084a10141c78150819f179c0b9820d008207941cf819f037a1414117841a806329a453881331092151c492844b05ba29b43e6835f0e2a13e429482b30d12156c327803113a1024e6618cd7083e024a061cc7717e629a406181208127024c4b4409d8b6a29c4534892505de02743e6871505b6048c3278725015a033a060c53b086d02ee1338acc81570bc41f8812e8117330c60582331996337c070892c80db001c036407d867a10ea03ac3cb097d000e53b80c1000629da013c285021d000e0048003004e03ec535405d8f9a1c32013c00906d629bc538853b000611dc2af80ef14d2047453680ab0bea208a001c003026629a2001c07507e237cc5f9830919860a1407f863b021e009c6c7869519fe1e841ba8ddf07d61a841978e69000614ec004836b000e302c1dc8e591996385c3cd8cd7083e337c4968d97010e1d64422896f1d1a04fc0398e7b1cfa39742838505103e21ac6fc803300b901d60138a6914de29c400488cd065e16d429d836b00ea053c41182a90f2a0ec42fb815b09462ab2013ca770182009c03e847714ed01f6013800914de01f453b8a7114d229ac49d83db01161e543c986f8811729ac49d83db00aa157c2e98a7114d210b40188a6d02aa14f4083824d05a603bc42a886280fb11b45344027804e29da03dc2cb0f9a0752039c6b109d604c2013ca690266302c03d8bf30612330c14280ff0c7633fc3d0856b14de332c001803114da322c63c843500e60fa40038e17083e377c1f58cd702e236640138e8d1cd239646f983f10d421e6c3ac884512de1ac453a8cff0012330c6458a6f17e629a409f81091cf639f41168505134e141c4d480f30cf2150411a855d04a2022c275407b94d224941be403194d229c438885f501560582001c009054629dc1648a77000611f439d400394d229c453780e90e2202ac2fa8823001229bc5388a6914ee03a438887cd0c9e02ac2fa81610772363c67f8cc317e603fc6658cd719be107c4968d9702c602ec4b4856f14620c24142863b0f4215ac1f4860b020214ec1b5807d1c2e0bd42f48e6914ea3964746813700f6000c01841638612330c14280ff0c7633fc3d0856b199629c45378a6914ee0024074871119ae337c20f892d07d202ac2fa81611b1e365c305810100fa208c53a83c90062)))) (q (q (ReplayFast.packedGroup 6 0x37e44f1877f1b460a0400e4025815a0076232811e802b042c53c813314d100265388a69001e1f34015810b14f20044001894514ee29bc0048711020e0fec1b58a6b016a235c41882110e2e143423282f501f60d642ec805d005a047c13482ff011a24a41cd400f94d2042c53c8a7114ee29b400e80250f261e5400783d507b60f6446985cd08b60b0c324400f805e29dc00e811314d60bbc3928335002a33fc20f8cd714d2042c53c8011198631e42b2874b125a29dc00e8113005e29ac3a18e6905de1c94536800f015225a470b83f11be60c2414284f70f42377c05e80d90eb2211401382e907d22a5c17d807d14e2064c2a2845708a22b6c0c881d1009a16d40aa807b019d005637e832e801f29c40858a79004a1e543c9896d003a29ac17787250e8602b45348011005e29dc0898a6d0a8a00ac001894501d200541ea83db07b2234c187806701c6249c22d8937001e17640e785b9008607ac19487b5013600a45368a770a8a08a4111815300821922014c26302da0594028841b06162934122400f815a0bbc53b8a05094a243c185800e802b29dc00e8113005e29ac17780250e4a0cd4538810b14f21e543c9896d14da1514014803f14da29dc0c9854514e2042c53c845708b6114400a80bf03221d8a01fc6fd065d0096535801d05de1c9470b801d14d61d0c734830914d2042c53c801119860a1427b802719fe1e84174841f19ae31e42b2874b125a0fa46f9802f1bbe0fc454b8a6d000629dc0128a6b015a00741778a6d14ee064c2a28a69021629e40088003007e146c50282590362077c3ba403f94ee0074089802f066a29ac3a18a6d0a8a00a401589d5066a042c53c8a690022000c4a28a710bb21104058810510a6139c01d8757007d00960548969017a03643ac884505f60094469851b124a116c50281b10585009670b82ef1bbe29b453b819302261514015810b14f229a40088003128a01f422081bd01b6069422b8451032207442c185c51b460204349809d00da009203ec3351c2e0fc46ef810b1be609540408df9103e043a014c0ad05de176c0e984a5136a097c0ef81e9005206942338461095500960ae80cb1cd20092017ca69021604cc53c401d861229a40858a790022330c14284f7004e33fc3d082e9083e335c63c85650e9624b41f4800314e237cc5378c8b001210d470b81331bbe0fc454b8a6b01f639a403e80e91b1e021c3ac884505f600740d3840f011637e440f810e803b29a40858a790022000c0158a71001229bc536894500fa03a429f8a7706d6151405b801d07b6234c0e7845b0b7200ba00ec10b14f229bc5388a69002200240998a6b01f600ac4ea8003016e11cc536807d01d214fc19a8ddf19fe107c66b8cc318f215943a5892d06120a1427b87a11b1e021c7348465004e0ba41f48df307e22a5c70b82d50866128419e85ab0cf2302c00e40b7821629e45388a690266377c67f841f19ae00446618c790aca1d2c4968309050a13dc3d0800314de01f40748d8f010e1e4c3ca896d001229ac07d8e6908ca009c17483e91be60fc454b8e1707f600ac4ea85d91456289c4f8890f0556038c1a489271816139425085ab003901f65378a71021629e45348011001204cc53580fb1cd20c24661828509ee009c67f87a105d2107c66b8c790aca1d2c49683e91be6377c1f88a971c2e322c21a8a6d000617dc03e802b13aa29a442482dd07ca08442a38931110a0f8452686f5076501f66c7807d010e069c3ac840f108a022c17d8df9103e043a03ec10b14f229a42fb82cb08ca0fec01580110006251429f80b70a36110403e820a816f119453b85450056042c53c8a690022000c4a280b7121e0f6c19e86fb0f7d03a63ca8793005629a410883e0803b2fcc07f874b125a322c0858df318f200744b4808b1bf2045442282fb103e290c15a80ca81af20c41ac850c8197032c35880e901ae08b2087ca430d62029c087822c823b034c079411198161672087c0f301f3034c07080f90ee5035e07980d71cfe03e4096410b94ee042c0038386821729dc23e873a821310bc082809b01470aac0518356820f256c1c185f6820725bc069410194ee092a07cc0f91cb101ae035837a80c301844478185025503f6499853481ef12e43bf40839b46260c04140b788ca20241d384bc80fb01f40de408b849e02da042c085119e022a040cda3010103c61c48e690ee500ae53a802b05be29da041c0990972020a034c069097201ca077c2430fe6366412840eb8612051407f40e99d0a03f2070ce8514f5035e742857081a73a0c53d40cb9cbe39ba05ecd990c1502e674680f0814f3a34084408b8c1e0442042c60f0d45020e2c5861080e7162c6f44069946237a2031c2cb0c45017602e8a70807300e453c4059827229e201bc7a10ad6050a017c3b1008607aa015ca6b14e229a453a8a77005629bc02c816b05de158401780bd14e229e43c98795104500be2e9870104b200dc053810b02061234031402b94d229c405e8a79119a032c00182ab053e22b44998927123221441c1808b145a28a401780bd14f2233453888ad14d20a7c428838308da363c15580d31bbe29e405e88cd0196000c0458a2914d224644938a2d09ca2fcc1848cc3050a29c427b80270d2a29dc1b98e8d083e335c70b8e6b14ea33fc2fb87a10f9a1a741ba8c79183a) (q (ReplayFast.packedGroup 6 0x10ba01ac027002a004a013c3131072073c0478057006a021c4b688dd004d00be72c8119029200bc00e404b90ca0092019c0030531005653b809b02ae051c09d83791b1e368c0038cc304a62fd4184828514d629a43d18c0b00e218ec53b8cff0f42252c01288650a76005c01d88c30556236c7038e590dbe01e403a85b9122a247404f82131c2e107c66b80a70efe045c042879b00661b3c0a080a30c92179c18587ef064a0e14025858900fa31dc06e8159129a024c04080150d26016c6dc8c8d1152013418040339c2e001c6618309050a005c6d1877f0c761e844a58117010a1e6c5378033009a1f8c4b487410d26013a058cc770aca33fc0038cc3014d028642284f1014100366fc800c8143396453a8e6b0712028202fcddf07e2017a054cc770869029e66b83ae814b11a408640a18d5a040c00e40238132008c3bf8ddf14fa368a00ec01d0142029a049c0090125015e02b8462807b00f453c40a38a76179c4ba8648809f020400a401d809e08b2003c01d000d013e079804f01c901360268a78801f003c53c4013802629e2050c04f017102760618a788137013c1c340958afa29e2048c5bd14f1023e09e8a78811b04cc53c408b8d5629e2043c1ad14f101fe0e08a7880fb20cc53c407b91ae29e203bc95314f101d65068a7880db236453c406b942629e2033ca2b14f101963ca8a7880c3230453c405d928a29e202bc95514f101463c98a78804b29e43ca88c90295005635c86e7002a272408781191cd205241c48024809f092c53b404d8fca0c82008ccff18160042021c65313621cb4183404194e202443f4403f94f20c5c0dd403b870629e201bc8cd14f100d653c88d90f2a1822011ca370c26166407b40178c7600da004c009000d00461198a6f191617a400b400f88b20ca40d284e101e9002e0348015108a0bec008810e8007001c001400980ae29c2003ca77001215140028933005629a40038a79001e0d8c466813d06e601fc2418953128a11d43c782c3065e16dc47e81b104e1001e0058a77000e0e1a005c02314d22964005402394de00d40118100806b00fc5384023870e29da004c00914d22964005c38714ed00265368a6f14e229a43ed803b000a24cc015883714ee002401a8a77000e0e1a004ca7906c628bc46680a50f1a117c03f83730906004c301838d07960f9c33f81890b72285429d832f00ee002c29584e30952091441d80a30ac615840948159036a2464011800901921b1c18a88a90d9a028432d8261072d00d65378a71007e29bc53b8035059100fe0028a7714d229e43c680c4806b001449988cd006900ee01d8a77007e001c1c3403f80761cec01d8a7708f900ee5388a790f1a00ec537800514ee29a41df8074807724e4534402f81a603c4070402987720262012c0a70049009e49988b9122100360068010804b0474116401d94ee0e1c538805714de24d43e28a6d14e2015c5378a590fda29aa00bca5300d500466f983f113b5003e53c88c1002204f40074015878e0d0c08a4013827a0c5a008ca7911822622007c791057100260028933005620dc534818100c219fc4b640058056042c53c8a690022000c4a28a71001e17d40048a6b0e8600942ec80170f2a25b40028a690f9a00ac4a28028800b363c70b810b14f229a40078011000600940048a6b0e86176400e8c8d002a0fc46f98ddf0612330c14284f7004e33fc3d082e9083e335c0098c770aca1d2c49683e9152e39a40438759108a0bec087881f1bf2022c6058004804b29ac056800905de29c4534800f0f9a0094492884909f200ec469842b1369009670b800914d60bbc056825902be281400a83f11be6377c1848a69021629e40088cc3050a13dc0138cff0f420ba420f8cd7002631dc2b2874b125a0fa454b87431cd229c400785f514ee363c0438759108a0bec087881f1bf2022c2da8025066a04241ec88d30616116c3c3804f012a0bfc13b8da30a91009620f8cff12d2335c5f983dd181617ba009c00914d61d0c0858a7914e229a400785f50f9a00ac0088003128a004c2ec80170f2a25b4014801507e237cc6ef830914d2042c53c801119860a1427b802719fe1e84174841f19ae000c007800914d61d0c00985d9003a3234075874b125a0fa454b8e1705de1c9453b81931cd2363c0438759108a0bec087881f1bf216d4021827713c61dfc6d1836b004a160a014c2dd07ca084404784f90e1e127417e402585fe019200eca7114d21f340158a79128a041c46b80d6802f29c40f987190581004e70b800914d60bbc056825902be05b4101801507e2377c3a18e69021629e45388a69001e17d4008800317e60c24661828509ee009c67f87a105d2107c66b8df314ee005c13b801d0f2a25b40098a7114d217d43e6802b128a2754388810712b602d446b850d037e02fc3f187e50e7d004e64680eb0e9624b41f48a9700260a041ee81170eb2211417d810f103e37e40408111081d004e70b83f1015a37cc19a80251b46045c3ac884505f6043c40f8df913c61dfc6c7892507ca234c009401d801229ac17780ad04b2057c00b82771c2e00541f88ddf0e8639a40858a7914e229a400785f500221f341848cc3050a13dc0138cff0f420ba420f8cd71be629dc0f985f70e3232341ab80eb05561d2c492892d1b1e0fa40438a970eb2211417d810f103e) (ReplayFast.packedGroup 5 0x16403385d90e0e27544b683fb007629ac3298039157a0e8c23d864d0f4a134c3b883bd0891006e70b8844803329d400c8003000a29bc5368a770a76122c023801b0ba61c442118168803700ac53540198012018448d82aa802f29b42f48cc319fe02a4207400f99ae107c077800f0061004e0148082801f335c20f805501ce01a2004c94f0005001653580050e8629d2002c0030012116404b800500a201944b6800f006e023c009808b018e16e419887b4801f016c004c74314ea0014032800900060014030806500a229dc17780ad066e1b3c0408469014a014c0a08021050600aa004c01300be009a002c00f000a05ac00483fb04b1003e1778a6a8013174c002c5b50006002453b8a75000a026c0498459012e003c1ed806d00f602bc02280490e2a018c535842701d9003e0018a75000a024c22c80970f6a0c8c02e8a77041629ac3678a050055002653582ef015a0cda002c00314ea003c00485b500360184042801f090e000c0048cc300c229dc53e8309050a29d453582ef015a385c6f98da319fe39647348021003200cc02980b10a8622cc31d80171b1e1e843bf894b000a008c3cd80b3108a25bc02686b1003a034c73d8e7d135204d440f8df913c601e415540218006128c08d81ea803f000c36d8a77003629f401a401b8006253a007ca77003600f453b856102d6007c00780030ba61164021401b94ea0504001801b00de00f404285b9004229dc5358097066a1b3c0d88ab080df027c01ec00308b200f2007c0030126017400740438006137c06a848300de01c42dc80970802037c06684d8803f007c00d832b018100f61ed80610349000600182ef05ea29bc01e87110bf20b2c000806114ee01dc397853b008e025c465802a80730bd417785f9008629ba015c00303c606c43cb40058132013a001ca710056000c02e8005014e00e402b809c806b017c01a404b80be012a012c05f0049029e02f831280ff017c03f403f80be00fa005c05f0015003e02f800e8027017c009409d80be0272051c05f017629e201cc05f0071016602f8058812b017c04a409180be024204dc05f0a4d01be02f806e80af017c02b409380be0e52047c05f011d023602f808c8117017c0dd408780be022a01ec05f0079021602f814a8103017c1878a7880fb017c277403b80be00ea03dc05f00f501de02f807680eb017c03a403780be00da036c05f00d901ae02f806a80cf017c033406580be0192030c05f00c1017602f805c80e3017c300405180a2017e04d8a76801b1a4c006405b929e0012027c08500bd0036039800c809b290c35880f9003901265368193000a025c024839f0226))) (q (q (ReplayFast.packedGroup 4 0x2a1c005401b800600145378a6d0012018400685d31cd2001c6618c8b04ca31dc2f4863b19fe1e840088017017a15ac1f48da31306020c02787a313aa107c66b8c0b1c2e00541bb80a300172fd4073800a801b00045368009001a015c14e801512d900360018007000a29bc4ea8a6d19861c4463b80090022322c132863b19fe1e840308017017a020c0598df3003a16e4020848704ee01d403580ad157a0e8c006891b010e212422485430ee22952006c00719860014645826518ee29bc536863b19fe1e840088017017a15ac1f48da31306020c02780191cb20b8c6c7801b005e385c0064001800a29bc53687110002214c01c4001800a29bc5368711001222f4000803a803b001c0028a6f14da330c645826518ee18ec0048cff0f4200440308017017a15ac1f48da31306020c02780ad003239640428025003a000c0048061010a0144012896d000e00145378a6d0e22330c645826518ee17a431d8cff0f42004400b80bd0ad60fa46d189830106013c05687a313aa107c66b80191cb215d44ad80fd0ca600e46c78c0b17ea37cc05980d1005a039c171826900e609dc6fc801b015600ba00ec03b007e000403f8df3016600b412c825f1b1e0b8c0448277003600bc70b800c803300145378a6d0e22002403080190126012c03e809100ba) (ReplayFast.packedGroup 2 0x65358003000229dc005836b12fe0e940068849000629dc004800b06d600044bf83a5012a00360018a770a760cbc2c4400b80060014537801b0dea29b40048061001a174c73480071986322c1328c770bd218ec67f87a10022005c05e856b07d2368c4c18083009e1e8c20f8cd7181633fc70b801506ee)) (q (ReplayFast.packedGroup 1 0x1c0028a6f14da385c20f8001003217a463b8cc30012322c53b8cff0022005c0468bf51816099431d87a1017a335c2b583e901de004c027800f0141) (ReplayFast.packedGroup 0 0xa710006001c00081550b19000653580030f46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000800800000400000440000000000002004a0200004a4000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000800800000400000440000000000002004a0200004a4000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000800800000400000440000000000002004a0200004a4000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 55, 58, 77, 85, 87, 90, 101, 154, 158, 182, 207, 219, 234, 250] 0x40004000800800000400000440000000000002004a0200004a4000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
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
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
