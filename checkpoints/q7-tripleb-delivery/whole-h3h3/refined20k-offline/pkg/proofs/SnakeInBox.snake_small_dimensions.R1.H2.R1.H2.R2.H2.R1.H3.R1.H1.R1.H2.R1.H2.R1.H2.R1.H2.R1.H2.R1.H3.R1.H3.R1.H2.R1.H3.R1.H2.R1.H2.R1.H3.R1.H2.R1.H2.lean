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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x71476a43e18f2a1e4c0cb43dd91aa0f721d3c849074d0f76469819683ef07dc53743bf8ebe2c543b043bd907229d21dcca6d0e722c5439b43b7945228b454243b5895a2b7c257427599d609d467643b3911e2c9c44643af94d21f341c343ad94ea0d5414043ab89ba2b9426f43a7919a24cc48843a591ae065a1c8c1c50bc50e3623e8483050229e21c4c59714f10e1e53489250d550e1623b852a870712a4258807709d2068a1c0ca6f02d615840f6433f86e20cfa1bcc1bb0f1e1b7c36c436d943a27fa1b4c15f04c50d9653786f50ebd0d8e21f843b03450d864ea89d703e307c4537435f942a2704522435d801227445158a4c86b729e45078a2706ad0d664488b2311290d5e5028a7886ab254c4aa819686a7227c44c81b086a328bc53c434f8d5e29a21a5c6b314d10cfe1b781948677029c12c43378dea255436c433594de1da458987628667046c08e81a2863302ac12c431795aa1e7218ac3e307c20652189c263158e097a188c3df07ba0652187c3b1076e068a186c1b914d6021404481a3004600b408b430b9dea3c1210dc21b1aa10c1e10d8d4e860b086c6a643038436352a180c21b1a91072e0e58c6685ff072c63242fd8396318a17dc1cb18c10be60e58c5e82df05bc62c42f782de315a17ac16f18a90bce0b78c5285e305bc62841e783ce30ea170c1e718710b760f38c3685af079c61a42d583ce30ca169c00b1855088e1118bdc85a3088c5ed42cd84462f62164c22317ad07ae0f58bbc842f085c5d642c5842e2eaa10cc219173d078e10c8b9c83b72e3c0ed81e317010b0e0ed8b7c8583298c343428d94ce195a145ca65069505c6532817085132424595890c850f24a449c890c850724a4499890c850329d451788371315094e53580ad08ca0432128c8cd1266241a127ca6f0ed22c2c3b3424d83721a0446186788483044453542259aca20e46b3421b9a8a00046a341ed83da29ba00fca6b021a007c0894029872a00a41ce421394da1cfc582873c841b2ed404d8bb683cf30bc0dd8c3082df3134627816d82da1bdc0b78a7482db05b453741e1987a2afc61f41ad98d231ac0cfc19f035a29b438a8a6e8397316c0df8c5c8393307460d8bf315722fd2005c00b18163062005c2250482088c5ef821f17a2086c5e082171766084c0e581e103ce08340e4800b1e063c045a1400b80162d420e4c1c916bd08361068b6883cf079c5bb41e183c22e1a0e5c1cb172d084e1098ba484832f845f842258446087c0f58c05180e2fcc5fa8be117da2f745e78bbd176a2aa45db41db83b62dac0db8b6c83b7076c5b7422397a606f45ea421f83d6086c5df41eb843e088c0f581e303b62e445c98b8b16fe2e045bd8b6f02122db2111c2191741087e10b8bae8437086c10c82131745086e10b8bb084332e640018b9a842f2e9c0dc8ba88427072c0f58b94839707840e58b8483c3079c0f08b7483cf08340f38b66841b08341098f011dfe2d02109c00b169d08360e48b5c83d7072c0f18b82839707840e58b7283c3079c0f08b6483cf079c0f58eff1dfa2cfa0f5c00b1699079e0e48b5a83c7072c0ed8b70839707840e58b6283c307840f18efd1df62cf20f1c00b169507860e48b5883b7072c5b081db03c23be477b8b3883c3002c5a341db83922d520e5c1cb03b63bec77c8b3a83b7002c5a441cb96ae07265328b52801729845a2400980122c0c00541c780122c0400541c580122bfc00541c380122bf400541c180122bcc005400780122b640054005800a2a5400341bf800a2a4c00341bd800a2a440034003800a2a3c003400180022a3400141bb80022a2c00141b980022a2400141b780022a1c00141b194ce298c54041a394ca298453f419794c6299c53e419594c2299453d41919496002a0c5ca470015062649f800a830f20ec0034185900e000a0c1c803000506063fe800a82ff1fec005417d8ff2002a0bdc707000d05e6382800682ef1b5c00141758da6000a0adc699000d055e34a8006828719dc001413f8ce6001a09ec66f000d04ee33380068273199400341378cc6001a09ac627000504b631280028213187c0014107800e18740024105800e186c0024101800e185c00240ff800e185400240fd800e184c00240fb8006184400040f98006183c00040f38006182c00040e78006182400040e58006181c00040df8c02002206dc5ff0011035e2fe800881ab177c00440cf8afa0022061c577001103062398008817f11bc00440bd86ca001205dc363000902e61b08004816f0d7c00240b586ba0012059c35b000902c61ac8004813f0d5c002409986aa0012043c3150001020e183800881030c14004407f8606002203ec189000901ee0c3800480f3061400240778306001203ac181000901ce0bf800480e305f4002406f82f60012036c179000901ae0bb800480d304fc0004067826e0002032c0c30009018e060800480bb02fc0024057817a0012021c0bb000900f605c8004806f02d4002403581620012019c083000100c60408000805f01d4002402d80e60012015c071000900a60378004804f01b4002402580d60012011c069000900860338004803f0194002401d80c6001200dc027000100660028023000d005e0028021000d0056002801f000d004e002801d000d0046002801b000d003e0028019000d003600080170005) (ReplayFast.packedGroup 6 0x45a0e9c435155e10ba0e8ca6d03a22aec0e9411182220452206c955081903160de80c48b37166c53c45938b2629e226bc4d714e919363b28a6e8c971d045364649800220320e1c1c313c5191e4c68a748c8b265453a463d931e29d231ac98b14e918be4c98a748bf7071c2fd40f181e229a2316c6ab14d118a63568a6886bb24dc1ae417182da05c218dc0010635189e0578a670d1918960dd81408c4706fc386462183720212076c0ed14d103be0778a68807306dc01c41f383e629ba1b3c00506cd13862708a7489bf137c53a44dd89ba29d22bfc1c30afd07be0f78a6e83af075c536461f83a229b230ec1d314d907560ea8a6c8a5b14b453b45278a4e29da295c52b14ed14a62948a76861306ec36c4007800e0c22297c52f14ed186e39b8a6c8c331cfc53646178e7229b230ac1c71489184e5008a788c23281453c460f93fa29e2306ca0714f1180e5018a788b2b27fc53c410f821e29aa086c10d14d50b762ca8a78859b06e433c40098012180a10cc2dd059a30940e48c271816303c5fc8be104310b36166860d0c1e0b345f0821917f62f8c1648591041a0b140f185b305862de454d8b7a8c1f0b345fa8bf917c20862306cbf317f22f8410c460b85ca0ab224fce05093e381a0e7c1cf14d90dde48f828886eb0dd41bb81948c1329bc0d3816503d9181e4838b291219175e53b85d70a551816537815f03f607da300ca6b05de016408645ff993e1dcc65045fd890206522fcc0090bda180a089c11314d517de0db884b0ca618a22d9c5b317190fa61f48ec88beb0fa476342cd859a3052106c20d177116462c88bc6805f011c01783968adf09ac13481a3065615bc1ce45f3815a0bbc12c45eb8ec229ba2f3c2471582092a2f2c15300fa09222f1c2e908d2043a059c39501660e5a2f0c0050345177e69582e91a5117766db88a11b7103ae53480ed156603aa2ebc855120d158e4eb856314e9173e1ce8a99073101860308a6a8b831584292445f88be0e9414441f583ea29ba2dfca1f065e12a2292c52d15ce14922dec32f0b6a12a2274c32b09d212b207aca6901ea2a6407842d3815a09062e98258843f067415a82a883d7067415241e7836e18a20f0c8c3117e065a0e5ca6b04822abc08b416f887a10e4541400b83c216f40e5816f042e312c0f3800b17c207ac5f482d303922ff2005c2d30392087c6008c17001630b22dec1ad18e907866448c870b7a31dc0f08c788b7b085c62382f705fe0b860d68c72842f0b842de82cd182e085c10f8c028b7b30a41668c0b18250b3610b8bff17c208660ed8be4842f076c0f58bea83b70b342de85bf042e08642d981da8b7f08345dd45bd8b222f222d9ca6b171201845c545af9a6e001c69c45ab9ae600146ba45a39b0221546c145a194d638d42348e3289eb3a6427a8e9a85a33b940e38ee684473bb40048eee843f07ac5f782230b22087c5e641eb85a2168410681ea8b4316445e542259ace089453a83491ac916761d2819710a2241a2ccc4770705165e53781ff00a607c2147cceb051e33b22c8cbc3015e2f122c7cc1b183a1b0435d81b08b1b023c042438b871e0e2c205458b836216260de81a28b0f0d0c1ba831a89ff18ec3a041799cf613fc73e413f94de1d8c0bc813f036105e653784f102f21d8a13bc3cf078a068a138c26104b202940d1827704e22a0a2bcc5d30af215f6288857b814a068a2bcc1630a31073610e81cc813f10ac04f84308aef29b40ce854503a115d639d8a6c8adf099c134826d03460f042a18a828a830e7401484b1095202ec2a0456d942e2514503454180ee068a29ac5350a822a0a2b5c6b114d1154e55582488aa329b40c98a6d029e07ec0ea454d84d2053c125454982d209622a1c53507860e720a2c269028a092a030c65500c229ba29fc53d08fe12a229bc4e909d6068a291c49509260652290c30f072d146e2d2847d0b3d146613482608a23096412f806f0a1f09ac0d1450b812e03b2284c6bd0d7e2a1227dc99f133626644ce81b10d6e1ae454244f99cf6268473e44f7848a2a9412444f58a7e29da279c151076913c63af8a6e89df13ac0a884ac89b729d41a084e909c22b1426d43f787ae0fda271c5cb0b3d1366241852689ab2364483427f99d609fc67644cb8d861b1454244c18f061e1c54243a591b20e9225ac84d032d128e46b84a2894b3b2c2ec8ecc8947213448444a191b2242224fc8f911ee06c2248c5b508050d8653783610ad6123e56181f288eb329465c447399d609bc6764115822a29aa1d9c83713aa0eca238c561089911be46c890e882f249420b446d94de07dc56281f088d7263c591899288c729ac175811688ab1c5c37086d888a729dc2928af70a5111362928a7688973ab40e18eae888f29ac1728116888b11f42ce44379092243a214ce050882381a212ce7b1cfa269c4d481b08847045c535441d87ae1662088ca6b155a044220dcddb1bdd070671f81c11c8110567678414883311f42ca418394ea20c40c183fe882f212448543e587ca3b6220ac3e51dad103e4cd89991509103638786f506f10ffe4c88a7487fb29b43a4874f0e750fee53a898d166e26421fbc5a50b2d0fd62d4859887e71e2436c43f1880e2b7c20443ef94de15a40f843ed8eda1dc454243eb9cf613b473e43e99d8616dc76243e7912e2c2c44a43e59da6)) (q (ReplayFast.packedGroup 6 0x8323a7c0930d911d366cb8daa8e97327c3c08ca08407327c1018ca0889338142248e068e933974737474794d602b408647358b4e167a16dc2db05da1cd23a2c0a101891d0e64f877519411cd6273873485670afc1598a828db71b6c18447418612065a39fca6b05d6043239ecdfd1c1d1cee6a983311aa91ce67398e82889f113c0d147378cee16841f285f505c2105417f473589ca2a0a2adc55b14e91cce1728a6a8e63332c66f46d58daa29da395ca770ac21caa2adc4e50ab6137a397c67f05991cb62ab85308e5729dc0d5844c8e53033c541470b8f9a1c2a393c5d302d617ca392c7c50e471bfc3de47218ac614a238ec919124e103a38dc8170cc5186e09e861a8e2b0974561825e8e1f065c38081e68e1b1f14385c7110f7916de2d285b68e1329b430f8abd03ad1c1e196843b08151c1631981e68e0709a40af86dc8e031c7c38e8196833306640ca446b88d629d20c3c2e3055904fe4468891030e04fa37fc7190e2e065a37ec63703cd11e623d847903291bee1cb8add07351be640986488daf251c36b420b8b9617643074205840a082c1b146f7933a267c0d846ef94321652376c5850b6d1ba653681ff008e074236ec2611562098a247ca6f091e07c236cc5a90b6f16dc2ca46d7902a198a36ac527159a14ba2fec47f0bf9142e53482c70a151b4e0aa854f065e16f457a84a686470c8c18d415182a20752368c5a9011e100a1fac3f514f1164e53c85cb0b251b1602086c48d9f0c9c18d46cd83f607fc1b146cb82ca1892364c1fb03fe068a362c32f0a9e0e52361ca6d008e07fc30e4687807e06bc01c4675929a253c0cb435f8852383a0e3c923038e1f741af46738a760dac29546719bc637ea337cdbd1ba508961128da68b5f364c6d345a38b5e168a330ccf11a09197e6788d0a85f30be466d45f1998e336a2efccc719c10bc61788cb8835b06b464b45db98fa325a2d5c1ad19210c0663e8c9085e70b142ef8dbe858b08942d58da8844b089416282f30602356a112c2251b290b162d982c50cea34722d9c5910ce6341a2c8c5910ce233ca2c8c2f90cde337217cc2f90b66332217cc2f10b2232ea178c2d505f2329a16ac1ad05e2324a0d6c2d5035a31fa042c1b9019a023404243cf879e229445583c50b150fce38e894903761bd437183f288ab06ec4a7879308a913d649e86608897277432f43d394821b2a0b9c5db02e50c2e2f883d283b7076c343420d83b6303c10684f518450b560ed82d5061630421f4c44b07d119e622586788cef19dc33c46b39cf23a22358ce771d111abe73c8e868d5b39dc74346ab9caa399a354ce551cc91a9671183048d47380470a46a19c06384a34fce011c251a766d98dc88d3736d46e446999b6a372a34bc2fd1b3d086e688821a8d2b344c10d469399d233f2347ccc119a5002e0058cb28d1b002c6584687981e0b520edc68703b62f9a343cbe317f5088e76e822285ff3b6c11142f79dba3b82170cedb1dc1085e10b8c9a8587085c64c400b842e002c64e42198586320210bc68705c20bfc17b8219042e3122343c2c3190919f61618c8284473b7c11143e59da20f921f4cec107d119e675f83e88beb3aec2fa444b9d2e112a33bce9508950c1e74983068b433a4418343059c620c12181ce2f0605070671681c10b4238e20e0c1c11c89177e6d285ab844a364217ecd6105f90bee6af82fa85eb357417a45a39ab20bca112c3010b4616ac6ab82251ad116ae2d58d768b47168c6c2421b9a4a086a16bcd2105ad0b2668f82c88b5f346c16243018cea0c042d78d190bbe34b22d7c5af1a7519d6681867399de19c666c866f998a16ce65b859199460be664782f1835a31ea16acc21041906b627a81ad05f20bc46208c1f05a906b60d68c6c89eb3034185cbe317ed078e5bd81e285a32de40f142238616088c1688eea8447088c779430b861613d41688ee889eb088c778444b88963aac27a8ea08897112c75a4307860e3aa427a8e9e860f112c7594305860a168471e430583823922181c3030b4238ea181c1c11c8d0bf617e8303044a35c2181c5ab1afd0bf62d18d8c85f70bec17e82251add0bf62d58d7c85f7168c6c542f585ea0bec1128d6c85f716ac6bd42f58b463622179c2f305ea08946b542f58b5635e2179c5a31b0d086e10d82f30bbe34d2179c5af1a850b5e18382d70bbe34ca16bc5af1a810b2618282c90bbe34c2164c5af1a7d0b1618182c50bbe34ba162c5af1a790b0e16182fd0432311417a42c3835a31c2106c20d05f60bcc16b8c42841b06b463741e38592164410682c503c60b0c2d946438c86012c534466d9d46158c752466b929e1b8c3c783088cd3389c22d8e2888d311a4535436193aa0d82333c1b9014e02120a0c1bb034e05940a04665856a0554124466380022144418880c8cbb06e404580848b0f00042c345bf94da1dbc27f456d8372031c05380848aa728642df454d84d2053c2a9854c888b29e42d2844487ef0fdc53c41cd94da011c0e644f383720212275c4eb09e514662b68a788a13057c28c44fb9332266c28484fa89a706ec0d2816702810e3623b838c899f133c269825886e70dcc128465b85d21fa232cc2b70555195e53c8a19129a27fa19bc1bb066d14962928a768cab10c457284328b1b03440dc80a907b21632126c78b0499045e535802b0042) (ReplayFast.packedGroup 6 0x18de53b89db13aa1efc29746338c6629a431b86390f1629b23ccc79914ed059e0d381668e37251c38d48bf94f2285c4a289fe8ce719cc53b44f387b202ac04784f28d0f0dc4343448b86de122c191466d914a09dc455866c8bef18dc2fb44ed8a0e13b22c3c47f07aa0c9c2c341ef83de29ba3dbc7b714ed083622b820c8f131e2436f871706111b5e45f86d68583026c16045db8cfa176a45dca6b0142044a45bc16d05ca098a45aca2f0c1922ce50e86029163122c2468194915f1e342ca48ad81a21882454c5570aca226a453ca2f06ad228653b833f113f14ec293489d9c3e0c0a44dc2b9055e2a0a09fc653027d226632086430729225e1728312890b1214243819488c729ac02c8462912b03440698194822b29ac0898a9f022919a633486a8912313e453a488b87920f3454147cf85aa0bc423a82031915091e48f890c806f29ac0898aa1084500d601a8037048d03d6534809101e9070670587cf1c360702260cc9f09823282443c12914d521fe02b8065048d21ee01e805d048d1dbe00b800f05ca14423a8c76f0ea121ce2b08a748803116c48f832f080121c660e8c1b025229aa433c03d10cd21b61f5842514e90f366db83cd1b710f266dc83c91b6d21ae6db8aeb1b7121a640184b5909e12d2433c05d0489166e53c82dd15e2166a413ca6f0356209a0ebca6d03ae2a740ea486582461aec534486394d60b9408948618172068a42ec2430086092213fc1ff03b109d613f827515051d1619987448a1f09a428744df8b52167a26bc4d70162137a2f5ca6f0de627542f58b190c99216e01f83948b3316d419685988eab14e43aa48598946065a28dc3d70b96146a42bca75128a1bdc317434386860f54367484d94d21f6c41f484785ca09b42e180ad04bd211606980388e27194c38988438c62079a420c469003d17de38985f6907f29a449286410c5120f6460891f121120ee22d8925072515262e9854890733404150483599d61e7c67643b38766241a406c39915b60e5a37dc53b0df502a60548620818f031c064819489db13b42828a750346269c406402f816600bc0d1483388b62432417ce0f1d0620b670f8e73060620a63e58e60904f15a40f648258652068a411cadb080d20862b48672903f29d42b084de903b0434559810e9037102c553840490330cb40d1481782ca0962409c45b121118f653a8645162618f2408ca6b015a10c2407c7c70d0a18b237dc6fb008a15ba3fbc7f714dd14861b58520901b000c0d8480b865e1502404c8350c91201e12889330767214c2ce426192660eca12ec261155a09720f9ca6f03e62a7c0fa480582920b1c1214803924a2422400c14d09510cc6198881508051ffe00e81ca8ffb0f2c22c8045072d1fee4ea82808ff3019c0a047f780a61fd617781ec875f29a432083ae8fe725145178a088e5b1cb400f809f03451fbe6d18dc11b8617746c785ae8e5b29ac08d80a3022514ce299872c842b327c6508215043b08740d147ed815a10aa3f5c32f0a760e523f4c1cf00e6187a3f3c849124a242a3eec24300ea091a3ebc32907391f5608f812115050c8e1ea83450645106653c85a508311f462f785948ef314ec2de439b94da05540cdc0410336073a1c9c39315ce0e6a39bc7370801104e04b84130b6a1cde57684028d4b0f5c2d484028cdb06fc0d842198cda32345378a6d18f2080c10c8c9519510b4616887368cd319a435241c18cd2070233ec66d0cf9168e39d85a285eb1cec17a42fb8e760bea34bc73b0d2d0b0e33682c283c719b410c41ad83c619b40d642178cda085a162c66d0e76078c162422583c619b439d822485f319b40f182f885e7078c336873b05e6374a2d5c1e30cda16aa2d9c66d03c616ca2c8c1e30cda164468242f18cda078c17842d58cda078c16a41c98cda078c0e4468f80161a3a33bc2d10ced0fa616883e88cf30b4433c430785a20c1a2d0c2d10b411aae3bc86aa8d531de435443038cd20c0a182c6691c4a0c123e7c7791ca11f2e3bc8e528f9305a4312465985ca1962013c1cf004e07520d4c1a5035206523dfc47714e91eee0d981b503291ede2958acf0a5d1e862398cf68c7729b42df863b0ede1eda3cfc7a10f3e06c21deca7503621bdc41583fe86930d241de41678ac2059c0f647b994da192c3dbcb110ae907be0f78acd03ed1ed66db83cf1b71104e04b85b508011046208841304b11ece37b894508d51ec60d582e305511ea653686310fb6185a3d3c2e501960a9a3d2c1e30cda0b5423a82f10bfe32323d1c91f12111e662a2819d0f2f149c57c85288f170b1c07647879266244a3c1ca770a8a064c295450b94d2012422c850a8f031e343b8c2e305551db61f285f5082a1dc2346c7cd012e29a2005c66d0d1a1e04645877d0eda002a3c0c2c300151df61018c768ef329dc72584831c9919b661e8159187d0b463368a7683c71de40f1864305a11de653682d1009a078a3b8cee304451db610c82168ed327dc4f9863482a307ec0a84767868210ec0e9476580b229aa3b1cb0d0c51014601d805100711d860d582eb05450ee653689bd0dd60ee23afc04100710efe1df8a6e875714dc1d5475b811a15b23aac53315051d463b581b08a973a0c74283eb1cd239ba108cc9f04223282106c54b04190e462d68390841b16c42fd41db9bf2382a0e4c1db0392))) (q (q (ReplayFast.packedGroup 6 0xd2414549e988ea17c21b3c36306cd12162e5848493cf37044e68de693c729b415a818f03ad0e5664f8ca1042a06f41ca439b94da0ad41cd457b800a163a0cdc19b14d910d602081ce86cf10d4218833d0af50b2668482c8861f068c187836693c302b4037473994f2237c1b6413382662a0a300c0ad0c01121624287348b6716cc2d142d18e720b42343c5050a0e068a064c05901921a1a4efc0ad1039277606582b70c15200619980368cdf169c40045af8b5e19ba4edc81d14d52766381857c93af02840d149d382da098a4e8ca270c1926c60a686248887028c09384430189229625d82d2911f20ac452888e934f152444a48158d3e19a23bdc09f0a211dd632981e6860f0c1c3b64649902a20c432445eb94de1dd42f543958eea1dec0d8403b93620e541a74039807600e2112c2250cdd269644a8a6a9347268c4d28a8491a7269c0d84821914a06c23e7cc1b10e2008c0d145f58ca6208220ac5f508291e9665a8be10f9d129665a8be10f490b4625282d08cdf234c337441b91a6106a0d6cbe1035908965f08cb504490be65f08cb505f116ae5f085aa8b672f8465a85b28b232f8465a859085e32f8465a82f085ab2f8416a41c997c2072223accb508e91a3e65a868e801732d40058cc119a90f9625283e4882b129420a49cd91a6375a4e4ccb5197d271e65a8cbc938b234c6ec404f906e191201cc04f007125b653a86f3133e25b21cac45b07290bce0a5862485bf0b7c09288ba82bb057431242c5996a234c5f082c50cde081c179476d894a19e43b649c394da053c0eb8079049126fe2dc80970e6d1d46002875093770f5c46d4285850a2a0a32fc65f059122be53c8a19115d26e6536814b0a9e073a430c14d120910261ed88c1081102f63018b3511b5018e05e807d034500b6031802d10c126d653c88c1116526ce0aa8904840f21ac6d14205840a081c0b745b78b4a29e42dc85b7166e180a4d8c34f160e0d2a4d7c14b0d9526b653b85450da91e8666b8ce30f41266e4728a6a895b12c456084ac933305b436e46c7825e1b1a087c12f021d14860238520932f20a4739499590a2214c0cb43f794f211f453c85cb07ed216e22c885a8fb31f6441f4199834206624c9c0271323153412546438cc2168a026c643009a29b24c7ca770a7611643f5803f130e021605583d901092636038807d0db9262e197839c9313214c38949878bfa1eec293424b8a1e068c04a824a930720ac449443388662ac421a441388b2104a4c0c0d30bf905060a6814092ff143c131497797c225da4becccd19be23ea20ec5cb0839239605688e492f70c0c6d743898b960f5c2d4838915f60fd24bcc47d0ee125de60581c892eb16d429e8155122617f425749738a8a14a24b8c1ab030d25be0208a6d0c861ee24b6c3ff164a18ba0f5c2b503d5008e012802d07310076011801d0731104e197841289d30cac2748ac109610e0e0d1832d07051fb62e987ec88570c941a28395010e10aa13bcdb704ee36e24b2c0ad1291257e1648cf51a1119b66db866d1b71257653680470c3e00ac010810e92af116c144495187aa06524a6c079034525264a4842a929713ac4a0494995da10b24a1c2b5055524fe49f860e92830d8c3b384310146068a39dc14b0951015e201805708150b2639d82c88b471cec2d142d78e760b5a34ac73b0d29086e39d821a858b1cec16242258e760892179c73b05e519560568655003e0d8a49fcb1d0c1924f60d183630652102249dc53b14ed24e61ea831b86720c6a298c5fd0a7614c2036c06d00d6075249ac2e305451d3e205840706521d3a497ca6b015a218a496ca7708ee24ae29e852a8bab171c2ea861092530ad40c34923874a06ec1a1491787b60a221b6ca7911820db2489c155056a023c121491194f2233430749058b6a090a480c5b91432090a241c48314ed23f653b8545033a149a09fca6f10a604fa3c2cc9f0f0a3282455cdb7115636e247dc47319e923e64298653111923de53a86351666191a47ac91b10922442328c6511156223a25ece69097a39aa477c64b16121862476c6f5075923ae07380e5100d01be172825f00de0962474c09b0c59239e03b84b091cb0b9412c444794d60284172844700ba097a3b7c0a10edd10de499843684db09b41338a8284bb09a40b1825c91c302bc44b48df8f1e1e440cb40f594d2046c07a48db87b6183a35ec5b90b4a184235bc6b70d7a109239dcd170596345210bc73b042e235464a4217842e32b246acc9f194232345698c8a91a7373c1ed8dcc89db39ec2768e7c91a319d43a045818b721604308448d891a1f22163c097058e090a465ca6908b2012407548c9840207f4541487f8346143c04a803590f621fc01a80c4918f0e9448348c394da1dac3738618904301340f347e184921f2e555824a8f7f0d8c3d9420f812a068a103c207041e0d8a2a8ca6d056a15423d9c4091556102a152c2a5156e0aa23b8ca790b4e166a349c69319ae338a355c3db0c0d056e314815b0c591aa60d5877089a705342694305860a1aaa17ac3050d510b2616482f485870b0c656473b842e32ba355c7cb0d550bf63e58e6285f70bec39d82fd1b411d1617d8d9c86070bec6cd42cf9c420c0a165c2cb14da0b3c3f08a6886eb005c3a2434386ea06542fe83428f171ecc53a4639904229da0a8c15114d9) (ReplayFast.packedGroup 6 0x2320a0c481028111262248e0494f7025441148b5916a29e2009c013001e0822539c019002a0822216c5d3085929c6194843b0f651cbe46c872e8c0318045354115822a29aa533c04b01d9136e53a85d309b520162dc8a19012e201251dc3a5147529962e885c311910cce1a08163066519ee0aa8a64859b19ec1664a658a9e16f2531c53b0051282629d87b688e329e453b8a090b2a29d42418470946b251445a494d946a29e20fac1f50042253240bc2e3102d26b65048a7892770cbc24847dd88fe228229fc85512761b5218ec855135902d618e831a806b025c20184070fba02d401a44e185961f34153424982b21b8c12443278b6a0c9c29f43079cfe3adc18344dd94ea138456384dc889f023c12144499c0e11242274a6182da215a52fc78d1432184205cc3290fae02e43d9459794de0bac2cb4245812a091252ec2e50545296e2a2880c83db29a432087df0c5100860fa802103d9296653687cd0e2218ea461ca6d0e22230a309c78d1432184a510ca171441069e53b81a7092a149252bca770a7611f436a456d87b623043d9408d811a15b24c5c53b13151b2e15a854c834b06940a686ca94ab11a4485406f80de068a529ca6b0242118408943098e2e0c22077ca7513aa23da022ca69008a0474077434d88d224cc218430b86160d32528c09b012e0eba0b0ca75034614dc0b0407982be07d403c86dc948302b438a407388b60a22035c06b00e607ba1e5c33f10150f0e460832d1481031e53580c7032a01640e5428f84d209ac14783c30796068a290c545001e0044290482588b60d8c411840b012a2092527c4611505198e1aa8197074a198a526c8c106ed292e29e873a8fe7015c2a041d582b21bac0ea437594321fca13dc37504e609ec54147418f1a065c33a86e30e811fce46687f2949315843c1453f82aa14fa411c8230809291e0b68258948b005400780a306c610c23f6ca690d0a247c1a7406580ca010c202411192ee19f464a89f902210d161a287ec8edb16843b64a2194f223042ca459199ae16422d3c5a71cf51be62fe8a208d1729dc23b85610a590b3634582cc842b20c437c4211811e1882104cc9f1942085453685ff14de08441044a4380fa01c412d409f8bb202b404f491194f228bc4884a4187b610ec40d4a3f846a0a923d3c2b70f4d28f63dd89dc947329e450b8a3894770f84105424182d609020fcc15303f2129a51cc6750b29239e47384a8878f22e41e341f980f601c40fc430992aa0c223abc2e90ead25ce0af8972946f251453a4a3587c21652519c41b0d3d18663e286eb0c3115fe177860887770eec2bf436d94f21e341b64a3194f21e34512ca1d141100d628780350345288e12b8248944305040ca481f94ea05ac40f42098412068a19dc2ef067522ce53c878d1165287e17783809257064c4954a1b80e201ec0f9475782da1d5c0f64a138efa27e2508c9b71509282e74685a082c3058440f4973841207ba01ac091006917162e28a829013064c4b946f186aa202236dc6f10db528263018b370b29140e535811b11750b5e67a82d6825f307460d812f0a050a161e482848a0721c42818132930f0c0c4c34a0592ee28122b1c56314ed17762ee8d8e93df29b429e89ee940b176c4fc49ef94da0ad44f74a038bde230453c49f386920ffa4f7c15503a90bde29e81550b6a12ca111c2f70445001e0958006826704cc60e47058ca61c12167ce0b059d277e3a28dae8e831c043a045df8b520f5c27141eb833a07ac55b85de938b172c4f742ff856a2712027ca75145e013a170c2e105fd272611681ce938f1bcc32349c5912a182a4d1c1c90601261e6d7874f9b8a24a22b8c0a70c4105c60b88570878f24cc47a43c19bfe383a08ac0ad02290a3e13683c707810a166758ced051e0a1234ac4590e9d134e23d84d285f71a5417d421b84360bea34bc6950d2d0f9610d869685ef0f9417b42e187ca0b8249cc9c51bd924a64e28dea85870b0c4e44217842e272216bcd0f05ad213e65589c68ff3261c53b47d39092200a324c9470c9102f605e8a7887130e2453c4375802a0dd22ccc01700261662376c4830dd912f625e8e688cc3213c382431f863e24e2034c0690ff1059e0b38a6e80c7019403145a38cc2168a2d3c9a31cf90b762d382dc8ccf023c33347c3831e24a22c8c5910b45140e28185010345031604a80c4881f1f4c3e1840e8d0f1a1c73d49af8292075a4beccf50cbd0b7e16f8a6a8223335c4be401d803a008c08843c18782143a407c80f14d1166e2d2859a8bbf0ad415442d18d5a0b4223ac4750bbd198617c84730cc1267614d825883b7076c16742198432271a435cc1d025e306a0c6c18d135d04ce60d8131826204ca41ac9f314d5207643585a28b1339ec73e84250a0e14142c4417382e629aa2b9c9df14d509f653a899d105619120b9c0ad05de20720b8c57302e605c2080c107020204141de427999d633b441a827d04f217824e6c2fd1ce522ae026862c851b0184146486b93d21982410cdb71b7222ac41047ef939a21ac3f74a0194d627fe172894293fb343416b44bd9cd612f426384ac93f7116c07549f99952271a262c3b10fad12de26284b7095927de052826493eb37044e649f385de094a4f8c91b05110f061e0826c8cb3032c32c49ef82ca17ca343c6871cf927b623a8ccc8517)) (q (ReplayFast.packedGroup 6 0x173a477c21700163344349485b871e363a41ac3690ba628da1c6c8ef14d905ee23b817b0719178657b85e10bf905ee0bd804e8d231bd43fd444b8d22112c146466f8dea1152243c4870cdd1786197885a89ef21c443585e10b1d01f603e84f68013159c004419983322a5202fca6b00be20d2396ca6b015a0b944f0872c816f02dc25449bf85ca02b412f49b98bde28c2378c017001e0adc28780910bcd15d607d83dd0de1151e2ba81590a8e12a20adca690c82056a3f7c7ef13e90316135843f01891ffe2f7851a842b212446b8214804b00943ff459f8b5217bc244859e936b17bc51e4613945e184a248c08f092112ce24485ef096526ce5348683075d18ae3158a908ec729e41b68b37136915ae3b1856a811b0234291466781a2199a336cc1d183621c4432866c89670f5c25948bb94d622ec0508a9a899b133412c49998656068a26cc19309b214f221dc3db087610ca48aca6f191617fc3b849118f4227f247dca0306ed23b653a88ed0cc5231e2aa855d1505231615a860a89df11dc27744a1924a1282413c46913b51fd6007801710fd1f2e1b18a7b034501e603c8a6e8da31764472463194da18c43dc469b906e275447c43df87be1b4234cc6990d36081c6d7430192ee0c023d2ca6f02d61fd2164c8fb05911dc664a89f8877f26641df4713928a2442384c37110b50b9e50c85d314ea25141b442d985b20b9c54144e989d2143a35acce319ed197e50b89be849305643e58248817b0f6c1eb80bc8c8b29b40ff80470aed188666184730b65171e48f859b8d0a1ad22c0c91d122a0fb2123c8c1048d15362e588e4898f120c2b184c70c89148609b86f689bf29c44ec44b38b8e137a21bc99f0de60fea1b4c5d90b961842190c54d0a8a148426281a285f3249421b427d94ea251413e42f39266105a16ec06102da1d64413414f80320054536814f0d92278a14ec90b165e242214cc48312222a8214ac2f908e6197a0fac26906d1075e0aa8026834b17642c0415183ea1b72043ca6d0a9e021a031c06314ee11fc240889514d5021e0a88a6c80db0d8c411406994ea26a437980ef0961018e14e82a114d6018c068829914ea22840b482d280c729ac0658a690542166c526832114d60a842cd806301a20a7414a806d05420c84535859b01a229dc19f829d064229ac53b8ae710aa018c3c681bb065e032c53480690e260e943d285b7115e0534254406d914229b42a7878d065e21540dd89b905e6052c023837d00da154c0eb8363010e26b446c88d7074a069453781dd0a59069638085f4810f16941eb840a80d329bc53b8069029a1892031ca6b019629a4068832110aa0a8414e832f0b6a1dc4462870900c629dc573833f037626c40a6816d0b7a12cc4a289a1010e275438988c708d227cc3104087834a29ba031c709118a0a5414e82a1064229ac42a80cb14d20b743b885b5065e29b44e1854f0cf626cc0aa86650966009c4a28095039e268403181a306fa15b405887b3120e021c2348895136205b4310c25108d617643104709864229ac0688709067e29da462c32114d6034453a8709067e29da384c29d0f910b7648f883d1212231416e415182a21b341b180470e1121862b1852c821f29ac029810e8b37166c53c468d8f8a1a344304803874a200a556c8710e9615ec1044a23936205345114a7d8b72169453e48b581361002314c39d08b60e6201dc7e900750e661cc804d0b9e18a244fc35511690c8614e82a102b90c6e190831a84ff011c13f415d913e29da0a3c14702b91f260a687c8955702b45354aa9932a24cc44642bf85d606ac06582bf05592a9e2dc832f0e6d2a960b68165032a06e437f819706aa0de2551c91114e92a8623b8a74953f129c0af807b03ed0e1629d83848e67230445f461f88b60a22017ca6d00821ccc017861e886b29b42a285fd02aa10d20d7ca6f035e01644a349c785d2094a0f5c5ef03d51d7e0d083710ebd22be53c8945115d0ee6536864107711bf607284b50df926a64d489c6953b038c06e87369537017412d45fb919a22d224fc2bf0bf5112624f8003089110be1a0843b085d15ce1728572813b027453c4a9986aa2442310c0ad129116561eb8594813b19d450c8a7c8113022404e8620952f014c0e54a4588ce17e204fc5590ace2a0a037c5d9013e2914037494b8ba611dc4a54a95832a17f41794a93815a25fa51cca79118228e22c1c5b90b0618421d5ca7508ee0eaa400ca6b05ca2002548c64f03cd201e07380e5100d22d651788b5163a183a547c945143222d237ec7190df91e9e24183550a7e1352062c0a5018919663d38acf0cb12a3619f8a56951729e423e85ef0ee12a2635b85a691ef17642e388f6950f24dc3f3461794da1bfc30b4a81856a0ab2275c53d09d529261a4883708651fa6026834a8d8b0dc436245c58b96082c1d28a788b7716ec2e247a588fa17bc2ef4579802e003c2bc42458b6a0912252c4a50f4a29b216ec2dd14f11cce53680410fd10bc6030873302190b0e1618c9f042e078c63c8c7715a232820b8c56302e100ee01d8a6882230bc408846f181f21bc204fca2f013d287e5248a7686131e4c1844947943e29ba10ac947042924ae4958a768aff15fc537497392e629ba382c71f0e0920264048a7694ff151453b4a7d94f218445988594940f281c53c408d87be) (q (ReplayFast.packedGroup 6 0x27bc19785451132145433d40718f5a24ec038823f07bd01c63e3893b01b20e1c2118a790eba063c174806103e2158c53f81f702da11b453a807114322514457866b02020d5c1d285d90c9e29ac056879f0e2901c6174806103ee08fc031832f14ee0ba403084ab00e20cbc53b82e900c20d8c0238393005a072a038c06b00e2129a1c3ca77070e16a41efc6cd05d21f1c030840708161a5404d832906961b2444381cb00c50e1e20185a9070e102c197438787f21f1c3ae81930a8a018417480d903e20e1c28b80290c0a0d8a1c3c3f907be177a070c19307dd0366174806101360e1c06c80e103950f7e2a286a507be08ec11b852300820762211c18f084629d453b875d05d201841c04423884629dc030832f00c6120423f875f09220652211c42314ed100e19785a50805108e17484230d7e108c0c7853b0d191afe53c867b128a280c2ec86b78596137a346c6e914e2053c2d487ca8847108c53c87c70cf61bac50c879d013624ea211c5ef0bbd028653580a10236108a339ca770bde11f429f89068a131764284857c8cc329b453b86610a8a009a1d8c8cd0761198653b8a6d033918b629b86468b8f335c239881c8247048c2e346298d6e21b435f85a68ba337f4417876c8b37337c2abc47312bd0e7e197839e8a67281c4b1863c896b120c23b8aa28957102c40d840514d2026c22d87c70c5911e643882088813215423489068787215422d890887771f1c2cd41a18a7a06843cb43b1924a1e1a1d4c5ef0b9611f41eb873487430f644a8434788b6243a19ec483128a14944398a76865b1bbc53c42a785562b3c15342ed8ba20bb2187c9d712fd0b2e53681930a8a1ba2129c1a9122a31e2103c3470ba611944b241d7832a11e40a685bc8297268c4f441478e9e24a402fc2071b55015653682b503ad007e53580ad003d00de165829b00c6016c0a58a6b015a0b2c56780630902051c02f836b0a760cb402f832f0a760dac16585ef159e0a5c5358465015a0a6c031825300aa219c4548481028e0d8c01b85e90bda1f1c339855707520e8431488870262068c280830e865b29a41d88800829708441a140d58a76262c406845b1155017e4698867059617bc567829714d61194056829b00c6094c02a88a90ec612040a38363037600dc030805f14de29e40a582cb0bde2b3c14b8a6b08ca02b414d806304a6015443388a90902051c0dd806100be29bc53c88d30e2214cc400833d01aa10ec2db40d585962b3c240814700c629ac05685ef14f20a6c129806103760a5c232805510ce22a402f8a6f0e2214cc400832d006e047c52988d30d1a17a42f683c3115e292c06a815900ce0e3447287730b861f543aa855709fa0eea06ac0d50b860b9c33040d581aa097a0a5ca6d0a7a052c0e784ab14d602b440084b501c6037419684090b6d12d653580ad10020cb454e44ab94d21f1c492804d094618b433f84b50e1d035625484ab01aa1d52330c755095114ce53486610a6522a6240814711a616d40a68a2310fe0cf44a487130ef1219e165829b00c6094c030805f00b6161c56787ab0f5e13cc0ca85fd136205b427885630ce521660ca85fd14951596534804d0fd222d42b5405b94d6016c12942cb86d6018c165856510b212040d989b100ce25e43c6806314d6182c11389bf05ce1de242cc2110685159642c82cb12f21e3403185650e1a271c02d8a6a90b329b429e839a8a6729a41d789250cfe21621d8c3b1138514c60ce82b5055913160ce88c4889b067417f42cb86d6161c03182110f7616d45358465015a0b944ee860b021a007c01b82cb056a0ae402d8a6d068617f40a389b100ce14cc226884710ce068c29d8531098a114445445658b0e018c10887bb14de15a4229421181560f64108444d889a211c41f85650261157e23b855f06d62822469c36b14ea157c23b853b0f6d1bee14786fa89d309ac29b84e8909f29ac08e8a968c8f11dc25645db94ea191c4d488d28353176c4fc884f11aa0c020c3c1a9056e061a4cdc47508e6257a479c9e90efa1292163c5b5058d0816537820503e50ee61eb83b886230c441dc46198c3229b22e4c1691335167e4bb87a0877317242cf43778fb60ee20f0c1e106ed233e49988cf11e5181e2348606895f12bc56e84aa93b7335c2398cdf05ad07260e489f9109e23544d1491194da31dc2ff8a048d1f1a3c488421b8be225dc34987a1043501be517806e835b276c0d649299b8e24a249ccdc712711d166e289388d331d146d8430386061a62161c2c319a1002e161800a842f085c6674977842e33422f8c2170015129625285f08cfb129466645db92ee176a14ac9770cf907260e485da8223044414a417b890605ea44fc89f14f128de54c8a78912f2a3453b47c18e221f8c3e087bc8d23255434846e3815a225a21dc8cd087509263718248946b28d453c47f5802a1fd2389c71314f128865108a788d1b0b2c3464a0394be29e221bc43714e9278e50e8aa685db0bb4522497992f229e24d4c9a914e915ce2b98a6a8ff71fec53a46fd81ce1bf2399c73314f117ee2fd8a78927f1764520457581e615d2425c93f14f100e60698371036a00e22b5c56b14d11c164258704822b1f9c23481148f0f21243c349118d26244210dc9fd04352446488821a93b7072433e46b599ae11cc35a49d98236024c07b49c38656) (ReplayFast.packedGroup 6 0x1ef43a9812d035601843768833004a298c09c872f0dfe29b430280ab027504e609c81570896189a0b7ca7912661e9c2fd406d94ee17bc53b806d14d629344e2847d112e0f8c2c9406d80da29dc2f7406d831601b453b8185071204b40c883d70b960e94171817502de116c35b41918e2e0e941c4418b832229dc0c28061031615140cf83d70512116c346419194ee06140308a6d03170e240cf871705c60a2422d85cb07ae16a427184df092612540c58469134a1d1a0c5c9070766018c42a81b900a2148a036c18514ee067c53a80610ac60d840d385250316064440481fb03fe0cfc1c483d70b0a023c0364191825a29b438b83a50711062e43e8889120d061653b81850f1a0e220c2c1670f8e1ef2046c0c9011905fe3c6837482fb27b44ed4167801229dc3c68388828f337c2ab413b86c6102a080c86f03e101ae04d806a8057365c01540db93da2ab433e40d793da166a041c5b714fa05dc1ee406b80921fa2016c8a3038500ae34c8146801300241c48a76804b29dc42a87c7065e212442886730e7226b42dc88330e6e1fac04d80e90fd1002603580d70ec610a46ef8eb70eba3234005800918ee302c0e482c30d26268c5358a770356009409a81e314da0ba43e380610f5a00b40c288d9119a240c1d2806306aa37cc36f86db06f2072c2cf816d0eae0b7405689470e8e07bc6d18e6908c2020c015884910de363c6dc86970d3a106c34f80db0bd226742e1809e81b7040409d402d80d6035c3b18a77004a04d442a800914da1d7417487c700c226b445785b9065e14ec03181cb005a11a430388330fd6278c44c8a9d013600f41a5854102fe04e4241828d0c1e13d406d413b84f221246c781e30392167c66b8e170852377c7468a7710aa14ec197853f08fe263c5f985890246337c16b81f71bfa383c44e830505a220a472c82e704b1048e0e489ed0cfa29cc2bd87ce820304ec53686ff09fd036e0c5810081af29ac53b81ab0eba01844a38a7480d7009453b85ef10aa295a012ca6b024629e40048a6d0eba0ba43e380610f5a018c01286eb00d629dc29d84770ac21edc2c680d680d729d4457838711b2235c0c58a270da205b43a388d114aa18c43d48927123205f4508402580c6018401283db026e00b2012c0db14ee06ac031853b065e16d403082e90eba0092016c2e90e8d00960e5874714aa00940358a9e804b116c2058363005a009209bc469120d0096012883a825729dc24485c0824729dc2f7851b14ed038605685cb0e29036e53582e900c2018c06d81cb0212038206dc91f1216064452a80db0eba1f1c030828d09ea1fc432d817302fe1fb2004c00914ee064c17488fb00c62a02070c91f0f8e048c40740db827204dc1dd40d782ce0cfa004c00901ae036c22d891681b700243ae82e900c202ac53b40d7924a245a055c3db07aa0f641eb80ab07b211dc0b3833f143d02ae53a88af135a16e4038c32f0d8a2162004c009109201c2052c6ad0e9e1742038c07108b6242c23482e900c21d1c031400994ee002453c85ef00e2035c2288457001207f41008a790b760fd2004c07108ae114406b86cd040207fc22d82e900c22994004812b10aa04d405281dd0ace144c14483a503760a844ce875f015609d413840a580e2116c06b845108ae002422c87c705d201843ae86090d9a2994095885515920e0410081fb03fe0f7c14488810f06233423f80e11192036c2198431014a02ac36481950132063a13ac0b5032907de1ef81f1910236e46d18986831f010452d412b853a242c23488108013035c038845108ae29943ae82e9159201841c084590d9a07f410081fb03fe116c3e3800910aa0c740958569013e0f7c14488cd01c104ae42a880880130ba44858469001204aa070c47f0b5a01b404d80d514d6074c04c83d106160a2a06bc06105d2035c3f3846914d602b4086806281af29dc07080610eba0ba413a818f08da29d40fb816d03e2035c038845708b615641a68a790ffd0f7e437887512150d3614482e900c217bc46c83870bb2181409589950cd61eb213aca7701c201c43ae82e900c2064c0f8856303de05b422d827508b2115c22d806105d21d7414488d9032611b453a81f10ab2159c2b181ef02da151430282e70a360e1c0c5812b143229d43e388770a7e26541fd849b093211544b086c30c3a18541b184fb0ac909d653c844508fa23dc18e8883121505be14483df10ee1da2095c90b14d602b42f1834d06c604ac0b740e194ee1d74174806101c2063c0f885130cf5038653b85b51d1a0fbc53c807108b60184174875d01c20a244668df311b2368c0c781f10ab2159c0fb816d08da39a475b854f1cb232340058203052a32544fc82c30d26385c22b8adb08a2363c2148ddf0c0a09d41fc885510de265429f84d91b721e2463c830119ae1e844f68cdf0d2e0b5c34e897b08361d3c34f8dfd0cd2383c44e882905a239ec24b86c30c3a0d8c02684aa87f30ba4030807108b6242c5358469015a043403143ef80e2116c53b875d05d201840c981ef08fa07c4236816d063a158c20c83df921624244418768870f29e44a28a0282031fc432d40d9869a1f9a038c0710d9a1ecc197407194ee01c402681090eba0ba403081930a8a07bc236816d14ea0ea453c80d9115e25141d2878903a103663ae82e900c2064c0f880710326))))) (q (q (q (ReplayFast.packedGroup 6 0x262a00ec0bf14ee00dc06c82a100860cbc535847f0a3a14343e2801d0c0217f40dc85710112026c01d80bf14d229ac0568a770086144c150829b0bde02343c68a75090606ac431806f10ca1b0442588d700121bfc073840d0db62a940d8800502a103665348a77004a02343c68043090629d42f7835b0542071c42689b3150e03a442481150d82132c38b86db1396066205fca7714d6010c536806300da08442fe40a580da08442fe40a388d223fc420806f0c1d02361c48a7681032124492890b01b221041b1406d80b21d7a021c2e300da29dc3ff8a790f1a010c3b1841280db028c53a404394ee010c0d587ff14f21e3450c883500da042453b806d0a7606ac3458a770a7601b436a806d0086023453b87ff14f222bc46b853f14321e3441a82e314d2020403680630f850206536800902de0dc41b781bb154a0c6419f406d85c6028c53a8a6914ee010c3ff8a79115e0e1c0368a6d001211540b686d114d501b60318a6905c629dc3ff8a7900860e1c45783db00da0cbc05285e9052e28643c68835149a14ec3e381ab14d62784368893f125607740f281e903aa04e406b8177062e02fc04083630136027c2d68822814b0b8c0528a770ffe29e45348043115e0e1c46b837106de07cc0318a77031a084419f41f394da002453580e7154a1b42052ca7501472aac120406d882e11a4535801f00d901fe72c8697060625ec20d88150149010e021807f014505862b382ec822714e42d8845d093d028e53b8a6b0356277203fc113008629dc53582e300c6213c0568a530bda17a403f87ff0f1a1d8c209407f94ea136c2e9816b02c2156c049843f04f5010e53b81ab03e629dc05180430ac201fa0f9ca750a761a2c535816b0ba602b44ce40a3808629ac0b585d3015a2672021ca77022629a453581ab0086028c1ed81f3001206ec0ae8667067d07ce535804314ee29b403184c48163140405884fd149e10ea051ca770ffe044c3c689ad0a7607c411d855280ff29dc0d5853b0a59010e534802514ee044c3c68a6b015a0b8c2f685e90a7607cc03f851700860cbc00486df12aa0c240b686d104c61af411684a8808729dc29d87ff02261e343b18a690f8e29ac05682e300c616dc4d6828908b624943f5880b03f610fc0f88565007a010c0518139083e079413241f38cf629b2004c8d9132a002203fca770a76044c3c68a6914d607f43db832f0226235c46c8a770f1a02b417181ab10aa0dc41b7816f00122a941aa840d0da208140f985f304c61af42b685c300fe12c4228872883fb1ffc4d681f10476154a0fdc32f11ce102c3f983630812007a0fbc5cd0bf100263c688d911ae0e94392800902df1c6442140e990921f143c6892501d205bc0b3417794d614f40d5859700a6145c0118138814b396413b8687014905be00486fc825327d40bb87ee82272a2c53b40a394d6028c0948112811b0094046414780f20f3a043c295192a05bc2d58087028d07c603989e283df19b42d141e38a7a252a02fcdf306be017c6fe41c39be610a434f405f8e8a017c49c41a7983a1b0460d419986a6260c0d8417794d6302c0bb4193991a0c02050cda313be02820c8c07906c506161ed859482ef19b42d941759b3236ac3f741738bba089209acd8f0b5d041e07e85ae81ff33b41378cea8033006400b827681fb03f407f8820820b041408388208023003c0088276811b023453b81aa821329d43458477093a207a050c74f0bba00aa046c19114da023453c8a6902ea025c53b878d0f8a0b8c37582e700c229ac0b98185015a11a453a88af07b6235c46c86ff02ee064c09a810912161ee4031845b12e60284427893c83271bfc468816d04b106465358a690576025c465418594ee29e450c878d00c229ac0b989470eb21d4c329866b074a102423841778eb2194c3a0417594f21e3419e8a2082df284c0d4408d94d229dc535808d0bbd020e04186d4829729b463b874b0295059e1d28908827329ac1758063039504b60b28198820329e44a283dd0c2500960128061082e11a403180d681d3249425084a30e45035e53582ef0e8d02ae66b80d6810f19f43be89ec8107131c294406d815a01ba012ca7502ce01b453c806114ee1e340d587c70f7a04b43a9816f05360a841ae8297191a1d8c6ef8eb71c2e0cbc0128a790f1a0cbc29d87c7146e1c4c14c88cd06e60a0c041867f1016072c0508887007500966f98429006e368c0c5802507b60e9438b817702ea3a345368c79043219140438203030a116c22c890b10fa21dc055863507f639644f289610c2a13ec1a7856b0d061482055c00b03c625dc3498d8f0f421a5c734806110fa21bc43b8db90c6a1a742ec8301083627b44ed869f020219a46fe8e0f113a20a473986b30eda3a0c2238686804b29e43c68763115e1e342db832f0512116c39b809b0a761f1c0b387bd0ea604b4030890710aa21443f580e90fd204e439783550dfe009453680ab0fe5062e234874682df0184171816f08d21d1c031416f94ea01b43e3816714f21e343de812d14ee06ac03087530ec60cbc0c58a7700da29e43c681670f8e018c53a87bd025a1e9c0b7876310a214fc01283a50e2e1f0c536418b92161354483845b0b3a0f6c38b8087030b0fc411f840a810f29b421c843d010e1b3415e82b1013e123a012c855065e1e343e382e302ce) (ReplayFast.packedGroup 6 0x986227843484a729b429d85b50736244c2fe417989fa129a003ca6b02f21a1c00f811708c22a0c136800681bb14ec17980dd119a0dcc141854084230bcc46683730506298a0fec0df042207f463b42119bbe0a54661821703e6340434787a113fa061c20d8a6f14d2037c70b8acf0bfe17bc72c8da31996322c180899b014207fc6f9842902721cf4334889d04223a3411f8e69132e1ac408a8223021216842a58e5d038237e46f385c702e908fe746853b065e396423b83eb011a079419f84bd0a5508961e48011113621fa101c58d067d07fe6ef80a11c2e2b3c2f685e90bde14ec19785b51cb2368c49988cd04a23a3442a88491b1e365c6d581a114ea39a44ea8a2f106e183c241828311ce01a41ce8a630f6a19444fa858903fd06866d18d971b563a346ef80a10b6a396423b83eb0c8e139427388e70a5612f425b84bb03aa379c4fa83c905b206820bbc9f50fde0a1432140df94ee037c33d8481064e067417f8a6a81bf377c5348a6d18ee037c53581770a760cbc2da82f301ba233414183731316298c47384b102ba02ec149887e82ef37cc21487ff040605da06fc21901be0dbc5358a5d04221eea06fc0df14d505de70b8c8b17e60c0466181f3199629bc2ff8475052a085c3d0847305ae335c4f4897d01421cf444e8e5902460bec0c3841b027219a46058a6b1cd2265c35881710c4221c443586871d1a05da0b8ce171cb2368c0ba8de71bf2070472e854b02260b840848e8d0b41037e29d82e5015a0a8c15381b50366037c10885fc81bf0cbc2da85bd11ce12c43db82210186097c13180df02e108661088200840b3a341f584771cb21edc05f84bd036a0c440df42038b1a080629d84770916075c3dd83710a4d07fe6f381d483fb2b3c50041fb94ea27545348a6d0c8220dc53582e509c221244928989126609841f3846f11da0eb442f83fc83ef249448b8080837f10a40df41f3852a094a0afc89d060a05444e681151d06057c11141e59bbe061c0f241f194f2235c32b41e985861e820f2c0a10836064a09dc13b060d064e6f984290325077626484cc812720b404941ad8d42379c0d6416f8212088a049c6b102de045473d8e7d05c2141c049810880eb01d41da41938d3e064a0e3c115038d0686445827704e627da0ccc199035106264f4847911e504ae0d5812a8087002402188b9031228c453b80430012068445c8189137106860048043126622e453b847d0a7e241a0c4ca7714ea11dc2b0853b0311064e3348192831300244998a77008622e40d585d6812711240c440438342002402181dd03ca23343c685b7065e116453b80dd0a760dcc40580930e6d079653a81a10f1a29dc2b0853b0012037446689330bae06ac53b41dd8342002449988cd1092241a0eac42902fb1a841e082f502f9071e0af8222837f1a840d6c3c102ed06861c48a7683331df43b8407983921df403c416f8d6205ba0c9c73d02f906461f4818d8d6204ec1f58e68831307042d08e5d0a95061e6d1869d0bba0c0a0bec6ad113a04544cb82231d06057a0bbc669113a1ab44cb816f822a3a0c170815f8b4204220a8c2fd0d5d051e17e8e74827720a435741399bfa1a8a091c5f10d25002e0058692822b3adc33b41139d6e19e2084ceb7082903a648381891211039e2ae81f681b7072406d40e3834229da06ec47d096903662f482be818f17a408940bf8f2e29da052c55f14ed028e3488a74811b11ec3e4407f835219f203cc1ad13f101962a7839e80a329b431f861a808729dc021805114d5015e3fb8a1b034501463938a74808700240bf8388807b2a2435c8628801300243938a6a803b0cbc3844009808629dc0048063003a11fc0428186801329d4046878d008629dc23e87631bbe29a4241835b006e368c14a85f1004a3adc2408af700c6007405f87c5085239a40d58df314d6302c05680651b1e0cbc00483db07b2061457689bb122e0e8437688af1c2e0cfc50a81f11456116c48c80a500a21804231872111321fac4c584c1007a31dc2348565111e072443286c1099625dc2cf8e8d03621dfc34981bf0dca01fc325817d0e22064a004c0bf011a29a400e80570086120c53b80090f1205b4171806303560ab411386dc80af29dc02180bf011a0194535832f015a29d43c6847d0ec60b8c57b806309061bb4457820b051201e442a80571486057c253807504b501e653580ad05c6028c483406594d629a403183af1092249404d8a55122e15c430085fc803b29dc05f801d0086147453a808d010a17840d582a10bfa01440db848108fe1e342f787630a260a6c53580c70c020164234884501c6037442484d50d5616741f8840d0321015e197845b1206298c376813a803b010c046878d090629ac00e83db030a26ec0f8822f127d007605f8a7714d200dc06c808d0f1a010c2418a750bde0cbc6058a6b1b4600943b1851d0a260a6c0d5801d14ee0a840218a6b00da08442fe401d98ee007423480e710a2015c5f982950be206a44bb8693017e29a42cf8d8f015a29d4046878d14ee17bc3b18ddf00863a3470b8eb70a3a1434289829b085239a424181ab1be6236400486ff081a1e2436d8c8d00f205b4180899d0fee1b7409182e7034a01944ed807e80af1bb4105883300ae1c1c4f08a630345039e3c6816f12160d6426a859d08b6103438b86db028e)) (q (ReplayFast.packedGroup 6 0x365c6c787d3181602c4287820910d616ac2e340dd856a23341728a7703d60a9c0678a7513aa251451a804f12cd033e05682e50916269a049c069056a29dc0ce82a480d329ac70b8a6f000e29b47468a771bbe0a54661821703e61e8468089fd1996322c63b83010bfe266c050868f030e106c6d184290b1a1a840348df30e7a171c17280ad02ea379c6fc81c1012617bc00d853b02be39a4735854903ba133c19f87b681273a3453b80cf14ea39a427c815f0ffd01a66ef82951986085c0f98d010d1e1e844fe81870836332c6458c77060229bc53685ff1336028421486a10b1a385c53b8da30b8e0b9405681751bce0f0403484b30dc615e42a4826904ee0cfc04982510ce2212409a40699bbe0a54661821703e61e8468089fd1996322c63b830114de29b42ff899b014210a46d185c702ea379c1e0847319ae1a3c0c3841b0d42385c0038e8d14d229d473489d5128a13e4517896d050209f40b6858f0a9a057c0e080690ce1033e05682e50b1a122c2a487bb112a0a8a05ac2a505462254246816904420992049c2e51d1a29dc0498e6b015a077426787b70a7501a65f98c0b00d1024e0e0815f07d501a66d181730589017e2c784a480370fac448400794ee0e24003801b00d219ec53b825314de29dc19385b50f2a1e4c534832f13120e94144886908b6017a034c00700361e543c9899514d20cbc6ef8bf3052a330c10b81f30f42048c66589db05f6061c20d8cd719be11cc2da8e591b46322c5378a6d18ee17fc53b8989060227a41d2897d014201a45348a6d13120e9429d832f0b6a11dc3bc814d051221a422d8737011e02541e540699cd20ea45358e1704a2241c14488691be611a422d8d8f08521cdc09c873d1b2e025417a889d1b5604a417289971bce37e40e08e5d0a9639bc09d868700c6007a032c7051005017e39b808f00e1006e53b832f0b6a14ec00d85e90bda2b3c02f8155056a244c332867b094e14742fe804103b2033c136828f08a2019202fc01b1c2e377c14a8cc3042e07cc680868f0f4227f40c3841b000e39646658c8b14de29a45368c770bfe0c044cd80a100be37cc21481390e7a19a444e85ff1c2e17bc6ef8da31986171c0ba8de71bf2070474680dc80bf377c0508e17159e17b42f485ef0a760cbc2da8e591b46330c49988cd04a23a3442a88491b1e06842e38a751cd2028c0ba8837145e26546f3814303aa233c48682831cf639f422084010052141c282820e8037006c15a819d054a29aa00dc7ff1bbe0a54661821703e61e8468089fd1996322c63b830114de29b42ff899b0142368c4ef868f030e106c72c8a690126385c2e38d9902ea379c02f8e170a760cbc2da8e591bbe368c49988cd05f23a346c7801b0a760cbc23b8779029a081442a80b5067d006e734801b00d1017e6f9805f085204e46fc82f5113a070474680dc816b0d1c01984908127377c14a8cc3042e07cc3d08d0113fa332c6458c77060229bc53685ff133602846d189df0d1e061c20d8e59043239a42e38d9902ea379c0498ddf1b46330c0f98ccb191631dc1808d0114de29b42ff899b0432171c0ba8de71cd20a5410b87a113fa02843478187083639640fd8df3085204e439e82f51bf20b3c4cb86b102e1024e0498d8f1cd214ec19785b51cb2377c6d18a6f1d1a006c70b8068812737cc02f81c3085237e417a82cf132e1ac40b84069837e39ec73e85070f6a11242d786a1078219c43348092803729d4517883713aa05ec034400794ee0e2453b80070b6a006c63b89130cf617f40698a6a803729bc5348007016a006c2ff85ef1c2e377c14a8cc3042e07cc41c868f0f4227f40c3841b1cb2368c6658c8b0602266c05081ff1be610a409c873d1d1a19a444e80dd038237e46f385c702e9030e53681550b6a147c13040b5800e018c00380c314ee1ffc05a40c3803629da05ac0071a02030c6f980df1cd239645378e171bbe2fcc14a8cc3042e07cc34787a113fa061c20d84290d3e19a429d85ff065e16d46658c8b14d6302c06880d30bfa19ec3bc88e718ee05341808895067e0e844cd80b50f960284435873d0b2222744cb86b102e1037e100858d14d5030e534800714de233417c8d8f1d1a385c29d89890bfe0cbc6ef8bf3052a330c10b81f31a021a3c3d089fd030e106c2da8e591b46332c6458a6b01a2034c2fe867b0ef212c44738c77029a0c0419f81951142266c31b87b700020a440508d97097a36ac0a380c30a760cbc25e8e8d1c2e377c14a8cc3042e340434787a113fa061c20d85b51cb20fac2cc84e70aba037c0df414794ea028c5178837032e335c03482cd08e61fd4094844909da06b206fc22513cd006e2da8a6d0a7a05540ce82b5122601540e7801b0bfa25d425485e510ba206206ece591cba051c2a585a1021206441114007800e29dc545400794ee098c29d80df065e16d46618bf303e6332c14a82170f42048c6458a6f14d217fc0fe8a6b1816335c4ed847319be0bec00382951986085c0f987a10246332c5348a6f01be07f44ed82fb19ae337c2398a6b0bfe17bc29d832f0b6a322c23b86d30b32239c63b830113d225f414f829710fe385c108858d047d001e73482e5052e17a42f687f501ba2aac423800704e225f44f483010b5631dc435813302aa05e44c842719c2e17bc72c8e8d03c9098e536867b04a5) (q (ReplayFast.packedGroup 6 0x368c6cb802b000617f424b803901a6180473d83630d52064c11984210809037e53b853b0916075c2b0847706e21eda001ce59052a330c08283e5042e1e844fe830308361a843348dab1cd23a3453b8c0b14d614ac2568559025e0b5425281770c86379c0ea80df0006041a034ca6b0b1a17b419785b5035614ec17585bd094e17f4289803900b2034c0fc860108c21aa44238069113602f627e81a280cb29dc3b080d100c9024e23b8778807b29ac06e8a7700a214ec534803d149a0cbc2da88490942249448b84a3082e24c453580dd14da19043e68a51075e1bfc41f815b12761014160837f071e1a241e9809314d6239c05e8363030204f436340938b1a06ac04985fc826b330c66b84730269024e02c8844807b00f406e8a6b09a629dc23b853b0ac206ac101852a807b03745358093007a230453488490f45024e53b80518b6a19ec4898327090217f444a806c807b03745358a6914ee04dc2c680651a020a54661821718ee1e844fe868f007a335c07f403d865e29dc2c68139035614ec53489251c2e16d417587e7122e24c449b803d0a3a144c2fe80390eca21140fc8092807b3a34534892514da39a453a8e590c721de40f28159007a07b44e087df00a2056c212406583561d8406985fd00c904e629d85ef090e225a09bc925074d017e63b8bf314d2052c02f41358312190a094c2b90419024e1b1838a8007000c049403d94d200f43ec85a681ff330c60581c91996337c07f895e820f396435086691cd229d40be80df020e162202dc0d300b5041610b812281df1de40a680ce8127004404940df9cb20f04338889d0382265c72e86b10a96071a06eca77000e0374240801681bb001c00b814d0ef1005e53582e50b0e005c067c58d0685030e05d84ac817b151c1c6409985ca14ec00a80990c5a029c19287ba816b28344e84017912a016a00ac2e5002a005c3b78ac7061d024e2d78cc30b12004c049402f8f7602b401740b1803204141ca4007800e0e2453b40a382ea379a04cc53b08ee13a4189408d83660232003ca69000e247c460828880df14ec438886b133218b2035c247165620f2034c26b048901963bc814d114100be17280b4800f29dc1c48a7714d629bc0348a69000e00bc0518aab1be629d427c89451cd2377c14a8cc3042e07cc3d08ccb13b611cc66b82e50b1a01946c780cf0a8a0ad40ce86cb00d60f6c46b88d90e0201bc3d5809908d22cac05881b7131217d44ae81cf06c61dec0a48433034a065419c87ca81630e940dd866f02aa25740cd83631322065419c8432813329bc46b88d90e02067415a854514ea018c298809910aa26540dd866f066e0554124819b004e0654287831f0185026653788d711b21c041ed86cb033a0ad42a28aab1216116c538809900c629bc4ea8653131217d431588f90aee20ac2f581170b1502661d2866f02aa264a037ca6f11ae236438083db0d96067415a854500ca0b945558a75128a0d7404c8469165624c4037819d056a15142c682e514de2aac4ea8653131217d405e84f112ba073c56d88b706c608a4115840480df0e941f0866f0dea1ef44ae840f00de11aa04cca6f11ae23643808a7513aa0264429899507c20cdc37a836510ee0fec4b5409994de235c46c870107b61b2c15a85451216116c538809914de275432989890bea04fc19a8577037a087204cc3a50cde1bd40aa824f039a2642035c2e514de2aac53a894513aa0a2422d80b108d201ac49b87ab0fc6082c38e8a4713e62522035ca75128a29bc55582e50512116c0588b2b08d22464493819d056a16344ea835d017a01ac3ca87930f5e0f843318001075220c429985d9144e291c278824f03060bc41f6871d112a1ddc4d7406b8a8a29d436c820b0e16291c12f894912ba0d2428783ff0652026420784fb0e6e01ac1c940cf9c2e10a45f98295042e07cc3d0812305f6061c20d869f1996337c6d18c8b14de29b463b85ff060227a4746897d0142365c39e8dab0252379c6fc81c10ffe057a05ec19d056a15141728a6f13aa1c7c32989890bea13c44ae81cf116e143c0a4833f016502c62a28063120e14c442a885310a217a42f683e10416097c14787d7072e011c2884065955629d4492884900ca19bc53686cb0161028e53a894514de275449988cd01460a0453580ad02da2514172825904161e541d9402f94d629a417280cf10aa212406e80cf10a601a442883e11656018c424885505ca29a400388cd0ba620cc3b7825d0916163455582d30f7624342a4816d124e24640ca80390afa29c421080bd05e200bc5168a2914de1c443e083ed076e273c326402f94da151415a802e81bb122c2c68aab0ba61b8c42387bb0a9209741338195007215f41b1832906821d9c21683db08ce118414385350a8602fc2f48a82819f0b94128848b0b1a2aac2e9854904ba065401c857d06c60d04217842d07b604da058ca7514da0ad448b870514aa059c37a81550cc201bc1b18a4901dd020644a8080812727a4239864280d329dc1c48a6b085201a415a8ddf17e60a54661821703e6340434787a113fa061c20d80071b46332c6458a6f14d2163404980dd1be629dc34f81eb0bd217b470b8e8d19ae11cc36582e519be0a9c4af80d3019e028453a8e690e7a13e40af81c10b6a0cbc33285fd1bf21fd417b82671bce09dc0ba89f51b56) (ReplayFast.packedGroup 6 0x97a071c7d30746255c4c5401381fe003c0098a730e961e143da85890e9e1ab409a8089113a038c111409d82a2024c04e816e814f0f541ec812d0741006e4e686b10112006c111407194ee003c14485b708b601c2006ca77001a1f7200dc1090126029c00d874881c7038c08440ff94ee17bc53b847d0bbd03f653682e5033a0ad44e4825e81c7265c049401b80363962005c00b01bf02d41614019839e009c1bd837d0f7d00461778019002203f413b8509061e06f453040b199ae279c05880da817b24cc34d405b85ca016a03fc87110d602f40994005991a2fcc63b8301000a29ba016cc8b060207cc53780ab0e86322c5f9830103e6335c53482c9015600b403f408799ae2fcc05a8a69015604e404340db97e6028c0f789e68147368c051400f94ea003c1dc8a76808f0b5466b8047015604446808009191502d614a819903e5029e7428a0a813b3a0c08940939d06282a044ce8d022901e6241852680df299c534405f816a29e202bc7910e5d010617d8186805b29cc27b400f94d629d453b800f14de06bc0b582ef0ac2174c0d582590f4a029c08581031162015a007ca6900de010453c88cd00be000c144825111d624cc493891910a20f8406f8a2d145200b453a804114f2233402f8a690ba60bcc1418a7706e6003c15a8321000e05ac50f833b00da22c2016ca6d14b21f3438883ed0f822a144e789b71186084c370859d059a06c44d5802c80af0bbc53a816b0ac222ec26b8057103d01365f98c770602335c661804c80bf29a453a8a7900de1e343e3805f008223344758a6b00f229dc14c83730a761edc197829b114a12b203cca7914320cb433a895b00f1017e53c806f008229dc53483730f1a0a645358a750e5623f45378a6d0e1a0ba402f853b065e14bc45284ac80bf29e43c68a6d0e1a0ba40f8898900bd020614c81ab06e60572017c2e5005d01e633f872f062e2382017c0ad0916152444a4015891600ba007c00f002901be0208a7514f229dc052853b08ee094442a87b70ac2001c535809314d229e40208a75014a29dc23b853b04a221543db856110a6214400388df119a037c04e88f10e5d017e53c8a190fb61bac46f809d01fe1cba02ec5ad118d011e03c81f2808329e40208a4d14d100be2e9858d005d010609f8a6b14ea01043938006808329dc09f8a6b027a39ac53a8bf3052a29a470b81430012322c0f989770246335c0f485d3015a0b94605805f091602b41728549112a174c53487c70a8a011c0ce8545091602b41728549112a174c53c8a690f1a28640f8804114f21e340f880ad05ca15242e98a69091626242c6844d04be04bc040833f0bd217b4147818e8083049c0a3846908ce105c02e837100821e6452d85e9051e097a02ec195074204bc3b380890e3e214c2fa81a3022e0742023c32f09de01742348417008e067405685d300720dc436280e306c624b422d899d09a2245c0e94047832a0e8445680890ece026c0d1830d008e20ec06a885514a9017e5368c770bfe262418080db13b6017c17280ad0ba629a43e38a790f1a28640f886eb04b2097c0b683170cfe1d0202fce5907d614ec23b80751d1a017c037811080eb058c521807504b5051e05685d31292007c32a8341028e068c1ec848311760cfc268852a824f174c4f0405d88ee13ac245889505ca02b42e98949003e01741d081e280bb0d040ce85d300720dc406980e306c6068c496892f0bd20b7c25c805d024e0e44463406d81a601b2049c4770a760cbc245858d012616d432381d70f76054c11d8235045a28fc01c80d30706110c15585e905b5051e2ea81851281050e5358a750916174c05682e50a92225412f8227054d04fe53a820714d504f65378a750e4e29aa02fc2fb03c9001602f8005031104ee49283a6827329cc3a584f680b7016c535413794f2251445341359be610a439e40df94f2037c307413192ce020a097c5d3015a0b94472854902da06540dc874082030fcc080410794f228bc4a28a17117a281a07fc67f015f02bc18b831281bf2cd4301407f80fe337a06ec7db0dd60c5a040c849124a295448b80ad05ca174c2a4834513c2020206bc46513c20d9a05dcdf30852076a034c37714d9019615a80630c1501461e68019044901363218135000a017a001c00307ee29da01ec2e30e05008e44a87608007000c53580dd14ee0142001ca69149a03745368a77035614ec5348003065e16d453582eb00c61f3401e858d004612042fe833f0072016442281cb009a019414b85ed0bd2144c43d81f903460d8c029891708b610044238543013604c401d406594da29dc01180dd035629ac2c68481067e114c09485fd00b20bac0018063055a0abc06b8461108e027a029c363080a2094474402394d6163429d8a6901ba000c19785b505d6018c3e6803d11ce1de4256814d067e008c01580590396014c14b85ed0bd221ec0d185410a0202ec27e845b02620e62029ca6b0b1a1de40a681ab114100ae2da819507420c6c3e5402394d6014c01181ca800729ac00180dd00a229da00bc14d0c49000e53480031182247c144400394d603742c680df14ea39a42148a6b0b1a29dc06e80650bde17a42f68bf3052a330c082803d1b1e34041f2821718ee1e844fe83031bbe106c19785b51c2e06ac29d8e8d1cb201a40a68153067e335c239801701fe)))) (q (q (ReplayFast.packedGroup 6 0x2b4529403d810a122c3dd403b85ca02140568549067d00be1d289ac805b11a40a3402b94ee29e42f785a90839008e53a853708ee0eac19984dc802329e44608017100e004200cc01914d5006e1c28a768027004c53c401994ee010c32c401794f223045124013943204da008c791113d002653b819d00ca0022006c005001e29e44038a1912d204dc3c7866280170b94056825880130ad40ce82a4800b29ac2c68009000a29dc2c3805b0df1002607f8a7914ee00141b5853b14d61634537800914d2262402d85fd1246038c3db4009800a29dc2c38a6b0b1a1eec0078a6f13aa0cbc29d80ff14f229b41cd8055019e17f400b867b05ee05b44a289a109860fec3178879110a176448383db01ad00165f98011191a002c06f8a7714de06ac6d180ff1be6335c35a803d05c629ac3938161108e39a40028e59000614ec0048d0113fa385c0208429065e006406885e9001a31dc03d8ddf146619a4605802d13be028409a889d132e0634009801b011207041118df90212028c04985a300fe39ea006ca77028203fc53c810b005500160088a6f14d61c9c734884714ee0584239803d191a037c35a8cd7001602d46d180ff14f237cc0078a6900460024661873105ae01040178ddf085228cc70b85b50282018c028802b14da1f340068297181600144be80a1026a2274182801b038237e44f3874d1b1e29444248641137a0854250803b1209003653b858d02820cfc29d85b5065e02b417181ab14d204a44b88453001a1fe4157809f00b21184228818b02321cdc3f380c10136035201dc1590c2d00be07f8a79149a29a2011c01114de29ac3938e69108e29dc0b080ad05c611cc01e8c8d01be1ad40058da301fe37cc68089fd1c2e01040a08019181610a419785b50b1a008c07f8a7914d2247c46082888047377c0158a33005a028409a889d060a008c2f4802f003607046fc89e701461d340268d8f14d2190442489250fb6245c4268a55021e014a011ca770356008a015ca770b1a0cfc29d81ab056a01b40aa85fd04fe00aa011ca77001a008a017c27711160494062402d9816323463b830114da021c53740198b6a29dc0a0853b007a06ac07f8a7914d229b4165839b056a05541b180a700d60064411808f00590046535858d14ee29a401789890022001c00180ff14f2003c01e80ad0a760cbc2da8141067e011c3e680630e2219bc0f083a50512249422d88990fd6298c39b8053013602541d0803b034625bc23186bb0ea1011e07f8a79001e27540088003000e00bc535803d0e4e015c734847317e60a5466182170d6a335c70b84f9020a10a46f98d01008e03fc53c806b14d1011e02389fd1bbe31dc488804114661cc44af80a1026a227418286ad0112088c0848093139a07046fc80a30c86302c2524057801e29a460e8c1b034e13dc35d86f30ed61b9c4cf885701a6188a023ca770b1a050419f853b05d606ac15a894300da055444a80a70bfa09fc4c883390d9d00be0088007029e29dc1658a6d01fe29ac2c6806d022205042fe8112805b17f40154011801e03fc53c8a7714d214ec19785b50022067c0da819d03660e8453687db081a2624535858d0f7617f419f800106461b3c46f81970692015c33f80ad0076055c06e40118852003c4ea8da301fe29e46f98bf3052a29a401685ff081a26241d28a6b1c2e00bc05682e5001200f41208d010162004473484f90dd603f46058ddf020631dc488806912ee1e8410d8d8f13fa1a744bd8a330e9e04d444e83050d5a02241118109012627340e08df913ce1d340238c1d1836069c27b86bb0dee1bcc3b5862301a61e2a017ca77005a29ac00780ff14f210345348989074a1f6c2da832f0a7601c40168a6b05ca02b40f98c8b01be1e8466b8c0b001629dc70b858d001e03fc53c840d14d226241d285ff0a7610a46d18df309f222bc07e8d011bbe040c4fe8c7700d201041808d8f146602ac3a680a101b604d46fc80bb03820c1404e89cd1cd2023423b84cf005d01c608a82e5015a163453b85b5065e14ec07f8a7914d2055433d8327094e120c2408895131a250c425878d0bb207dc038411581621e34031870b0e2229344d682890fca2854507879b1232116c1f687370c9608dc11d88990c1614743bc40dd94d229b43ed800f13aa0b9408a8a6914da1f6c00789d5128a286431d80dd086e22dc1de41158b7a12c40ac822d0b7e22dc12f85d90bb5034e137893e81630b942c685b5065e03fc03d80b10e6e116c14440b194ee08dc11d82ab13021de203dca7900d629a2017c33f0a5500b653b853b01fe0e6c4f78055005a15440ef8a6b0b1a17f400b8111022500b614a8c79035223bc4bb8a770a7629b415a8155039e01544f7839b065e10a46d180ff14f237cc5348c8b14d6163470b85fd0cf60bdc069807b0f4234044ff810b06c627f40178ddf008239a45198c0b005a028409a889d060a006c0e08df901621d346c7885b0ada1f4a089c33f0055040e00780ff05ca02b453c8a19128a29dc10f87d10c1a255c46f85d90e36097c118822f0e6d03f60078a791432251453486850dae040a069c00f01fe02b453b8a6d0a8a29e450c89450f1a0fcc45781f106d20e9446c870101fa214c2fa40d1854628fc15480d101a608e42fe84a88223042c53c410391be03740818356821701ac53441038bb2) (ReplayFast.packedGroup 6 0x6601383508013009c0044015804e0052008c0270021005e013801e801b009c006400b804e002a003ca77000e06ac2b0801a8003005c0004009801229e2008c13b14f100364608a788017251453c400994ee2304004891b051100265268009118229ac056800d0046275429d800b0e220b94031802700520adc00887950f261eac1448019132a0ecc0228469006e0bc419a84f1077e1604287805f004226144494011804e23044d688e30511002e53582e5004e00a400b86f10012230403182b712e2036452685ed015a07d4005400d804e00a400b8a6b14de293400486f105ca230405681f5056e018c4b885ed01b2002e064853b004e0a2400c891b008a1bec0d1893f0bce0cac28c808b073a17f40614009804e00a45358a4d1182018c15b80110f5e10241e1857300160114030800d0b6a0dc41b7806309e60022008c027118226b400880fb01f203cc33188dd0511004642a80270b6a1ccc52688c114d6018c01482b706de0dc407a8011002e0adc01381bb12aa0cfc307808b0da2090c0b681590611004620483c3008a002401281b9011602a4018804b0dfe065c0f3877500c21cfc537400d90aa009c01482b7128a285c0068649067e25340458010801314ec00b81950bfa05342578009016e068a014c005020e000a013c3a914ed009615b808b019a03b2011c7e506b9008619583c50b9d005600a8a78803f233453c4015919a28d2009c00510aa24cc48340078002001a004c00902a612ba008c06f03cd003653582e5004a29e44a28a6b0cb2004c008800d012e00540148011002629ac32c801514f2251400681bb0f2a265436888e50046007c0dd8795015a265417280cb13d6241c40988410cbe0ca4549401f8c1a0f6c22c85ed002e29ac17286dd0bd2032c020826d056e025c0a281b3003e08ac312851d0a1a144c01580270ffa17dc010402b849602e4319877503ce01842bf40298da2236c2c18459003d009653a816905a5007e53582e50196005c15b8035080e104400f402394f225141d2845f1476183438d865e802b29e44a28a6b05ca005c04b81bb056e05b40b2806702d229bc3f0890113aa1fec12b8255002a1e543d584f100c2194c413859c802b29ac065809714f206ec15b89ad030a23641d2872d132a1dd452a804b0d4e27ea009c09714f206ec15b8a6b0cb20b943d78015002605940338a6f12021c7c017401594ea05a416940138f5e29e44a281bb0da2239430885c5100a1c64536401183662774535400d94f229ac32c82e5149a00340658a791182285c04b82b7128a1b5c28c88bf015a25342ec87af102e214c4098a6f00de1dd2006ca7502d20b4a005c091023603c2004c07700f9000e001800194ee00042a280051266003c534800914f200442fd88cd100e0dcc1d8848312a6251441988df0d8a0cbc2db873b07421fca004c00914ee17ba004c001001229aa000c02b004a00b4006832f14ee14ec00780010c8e12fc261800b14d500060008a6d14d200ac012802d001a16d41978a770a76001453c88cd001e008c05e8933106e1c441d8878d0bf6227c419837314d60a6416680790cfe00a4056809901b900065368a6900560094016800d0b6a0cbc53b853b001e29e42068005119a008c41b8a6b05ca02b4068819f036a06cc00081b90cfe1e442fe82cd01b900065358005001e275405e8837032e2aa41d6800100c2291c44a8427021900360028a79001e008c4ea80bd14ee004c08089450f220034027801514d500b653b87fe805700144998a77001e17bc00885fb14f2120c4a288cd0ef220cc11e823b065e1cda012c5b5065e29dc29d802b004a29bc0d587b105c6050449a8237005a29dc29d800f000a29e440388cd145e24cc41b801311be1e444288575001a0d1c198808300660cfa016c0d114d500ae53b802514de1ec411380e114d5009653b8a6f035600140078a6900c600942f7829711f629e42fd8781119a05fc24189ad0c3e1de42dc832f04761cda012ca6f005629dc53781ab00460014499800f106e29a423e853b0a7e2184446812b004900ae0028a7714f21e340404023804629dc2f780230bbe008c53b847c804729ac02d8a6b0b1a29e40028a77119a003c2fe8a8f01dd00664908288802f104c015804300321e3400b80631556008c1f1865c80470064021802b0f1a005c4608a7708fa26e40118019008600ac3c6801714d60dbc4da402382ba06d40d9831509090066015801914d6032c0118a4d0a15008e53b832f018e29ac065801900920aec22c89d914ea025c07b811d023e048439b805d0045006653a8019096629da00cca75003200fc021802b0826230445985d914ee1e3423b8a1d155629ac172854914ee14ec0658039007a01d401688f4803300fc00c8a6f00862aac0158a6d14d60b942098a4d118222cc2ec836d14ee032c3888a750f1a253c01d89f10a9203940db88530e1a11643ba80e905120ecc3f2804b123a11a4420801914de010c5368a6b05ca29d407380cb0a0624bc02087110a762564011842b0c3215540ca83ed0116071415980ea807f29dc015804314ea104c535853b078e230445985d90073021401c403b943a1f143c686eb1472093434080ae80730b9453b8aab007a29dc2458459019600ec2a480bf032a0a5c01f803913c2276405981a2808729dc32c8a6a8083)) (q (ReplayFast.packedGroup 2 0x1e2098002800b000c0ca83a10eb5000e0088003000a003c00a8a6f000e002c00c88370c7a259a008c00f000a005c53580ad14d2004441b8003002600541758a770356001c005801900e614ec197801b14c6259c2f685e90ade274c2354007814a001400b8013000d006e00780050032000c53b853b0261) (q (ReplayFast.packedGroup 1 0x453b865914d500060018001000a0554163400594da001c0048a750016000c53b853b0916007400285d30b9100160028a6a8017001c006891b0511) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000800800000400000440000000000002004a0200008a4000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000800800000400000440000000000002004a0200008a4000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000800800000400000440000000000002004a0200008a4000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 55, 59, 77, 85, 87, 90, 101, 154, 158, 182, 207, 219, 234, 250] 0x40004000800800000400000440000000000002004a0200008a4000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
