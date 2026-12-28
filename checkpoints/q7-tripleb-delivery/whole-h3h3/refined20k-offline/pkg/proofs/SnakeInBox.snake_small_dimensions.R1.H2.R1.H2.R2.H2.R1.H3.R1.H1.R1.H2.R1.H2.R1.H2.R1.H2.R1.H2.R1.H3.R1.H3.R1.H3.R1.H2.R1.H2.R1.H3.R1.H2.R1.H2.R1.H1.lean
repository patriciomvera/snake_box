import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15787e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe619431843) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a2644a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61dc39853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1d21e434865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12222408809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd219c23827) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233448851)) (.fork (leaf 0xf21dc39867) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023fc78881)) (.fork (leaf 0x1622bc4782f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3582f) (leaf 0x123896))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b634c6589b)) (.fork (leaf 0x10f18d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xda19426845)) (.fork (leaf 0x17e2dc53837) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 62 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d436865) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e639c718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439865) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2b45588d) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x121812))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c48821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x11e23445883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x5d03a)) (.fork (leaf 0x1622bc56891) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021c436851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x11718f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x2023e440879)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b9)) (leaf 0x1822f45d89d)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc29833) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf61bc35863) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee35c69857)) (.fork (leaf 0x18624c41803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc59893) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635469853)) (.fork (leaf 0x1ee1dc39857) (leaf 0x12b826))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x20238460881)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xde1ac2782f) (leaf 0x124898))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1e634c59873)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb215c2a853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13225c4a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e234467891)) (.fork (leaf 0x1ea1d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x10ea1b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21b43584d) (leaf 0x122894))) (.fork (.fork (leaf 0xd216424809) (leaf 0x114a27)) (.fork (leaf 0x10e1a1) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44688b) (leaf 0x131832))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2e45b897) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21a433829) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba3646a895)) (.fork (leaf 0x104a07) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x2402803004003004)) (.fork (leaf 0x1822c456891) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3446788f)) (.fork (leaf 0xf61d439833) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a228448889) (leaf 0x110619430))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d454839) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18ff1862e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619c31823) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023846f8dd)) (.fork (leaf 0x1aa2744a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61cc29833) (leaf 0x12781e))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb6565234))) (.fork (.fork (leaf 0x10413f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39857) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x2023e470881)) (.fork (leaf 0x15e29c4782f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1a23344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2dc53837) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 63 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca19422825) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ea394718c5)) (.fork (leaf 0x16e27c4b817) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1da2f4588ad) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xce595242))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1b235c64859)) (.fork (leaf 0x19623c45883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21a433849) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1422744d895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba35469855)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x7506a)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1111a7) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a224447889) (leaf 0x134838))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722dc54839) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x63e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b434865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61bc3582b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be35c4b857)) (.fork (leaf 0x19224444809) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc59893) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xba56d236))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x87)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11018f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(finish h)⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde1a433847) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ea394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b633c6584b)) (.fork (leaf 0xfa1b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c62ac51883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be3746d89b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2dc59897) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432849) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021f43a83d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c456831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c6384f)) (.fork (leaf 0x1e61d439833) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13625c49883) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17e2ec598ab) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18bf102ae)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe61ac33863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2644a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be33c6384f)) (.fork (leaf 0xf61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1131c5)) (.fork (leaf 0x1d21a432829) (leaf 0x11f88e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23a472869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c69897)) (.fork (leaf 0x2022043c841) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x15222414809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x118a2f)) (.fork (leaf 0x1ce1a433827) (leaf 0xb5563234))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f478881)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc35867) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2dc4b837) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 62 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1b432845) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a233c66891)) (.fork (leaf 0xf21d439835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe214427811) (leaf 0x112a23)) (.fork (leaf 0x1622b45288d) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1c23646b899)) (.fork (leaf 0x13623c45883) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2e45a895) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c32829) (leaf 0x11d80a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e636c69893)) (.fork (leaf 0x1021e434839) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x72064)) (.fork (leaf 0x1622bc56831) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1de344678c7)) (.fork (leaf 0x1021c434851) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x14224447889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45b839) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2bd)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xda1a432845) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce394718c3)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b4558a5) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e31c61847)) (.fork (leaf 0xde1ac3182b) (leaf 0x120890))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4e899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1be35c63897)) (.fork (leaf 0x13224444809) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc59833) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62744d81b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x85)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23746d89d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x133836))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x104139) (leaf 0x1d239462865)) (.fork (leaf 0x1722644b889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d432835) (leaf 0x129822))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1181ef)) (.fork (leaf 0x1c629451883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2744888d) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x720dc1a833)) (.fork (leaf 0x1722dc53897) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0x11e88c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba35462855)) (.fork (leaf 0x1021f43d86d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1e22c456891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1a233c4784f)) (.fork (leaf 0xea1cc31833) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622a452889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625449883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2f45d89b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2b5)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31843) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762b45582b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce33c648c7)) (.fork (leaf 0xf61b43584b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ae34c63897)) (.fork (leaf 0x18622c41803) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11b806))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023c470881)) (.fork (leaf 0x1de2bc4782f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xde1ac2784b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(start h 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ca38c62865)) (.fork (leaf 0x10d197) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc32835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23646b859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xde19c17827)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21c434867) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xee1d439863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15229c52889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a224446889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc4c839) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ca1a432845) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61ac3182b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x109147) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19226444809) (leaf 0x130830))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c634c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43b839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x4f01e)) (.fork (leaf 0x1622bc568a9) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11318f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xee1a433847) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ca31452865)) (.fork (leaf 0x1722844c889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c234466891)) (.fork (leaf 0x1ea1d432855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a23346288d)) (.fork (leaf 0xe21bc35867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19a2b44680d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20230440841)) (.fork (leaf 0x17e2dc53897) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca35462845)) (.fork (leaf 0xf21a432849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea35462855)) (.fork (leaf 0x1021fc3d877) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x14620c11803)) (.fork (leaf 0x10e1b1) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61ec3b873) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1d22c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1be36c4f89b)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1578fe)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe619431823) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1fe37c6789f)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e61dc39833) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x10e1c5)) (.fork (leaf 0x1d21a432849) (leaf 0x11f80e))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e2844f81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459893) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1ce1a433847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x12a824))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023fc60881)) (.fork (leaf 0x1de2c45782f) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x19e2444788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1942a845)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 62 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17a2d45689d)) (.fork (leaf 0xda19422825) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x121892))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623445883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722d452835) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e434859) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x6604c)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be344678c7)) (.fork (leaf 0x1021c436831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba36c6685d)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45b899) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2bb)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x120810))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ae34c4b857)) (.fork (leaf 0x18628c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a631461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1d239c53867)) (.fork (leaf 0x1762744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1bc3384f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e234467851)) (.fork (leaf 0xf21d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x110a1f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b435865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1161ef)) (.fork (leaf 0x14e29451883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x15a2744888d) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0x11e80c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1021f43d875) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x640a813024043084)) (.fork (leaf 0x1822c456831) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12681c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1d22a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x12e25449883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1722d44c839) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2b3)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c61ac33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023846f8d1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1de37c6784f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b45588b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xde1b43582b) (leaf 0xc758723e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d239464869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x14622c41803) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62744d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023e460881)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1bc35867) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(start h 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ca38c628a5)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344678c9)) (.fork (leaf 0xea1cc32855) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e334658c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xced96242))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646b899)) (.fork (leaf 0x19626c45883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xea1941a825)) (.fork (leaf 0x17a2d452835) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19a31461845)) (.fork (leaf 0xe21a433829) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1ec3986b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x79072)) (.fork (leaf 0x1822c4568a9) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de37c688cf)) (.fork (leaf 0xf61dc3a873) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1171a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16224446889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3345688d)) (.fork (leaf 0x1f22e45b899) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd219422825) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e2644b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x104147) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4c821) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15226444809) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ce38c53867)) (.fork (leaf 0x17627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1b635c69893)) (.fork (leaf 0x1021e43b859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021c437851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x11218f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xda1ac32863)) (.fork (leaf 0x1722dc5a899) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xde1a433827) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22644a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233464851)) (.fork (leaf 0xea1942a835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba344668c5)) (.fork (leaf 0x1da1b43584d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c62cc51883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x15a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2cc53897) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca33462845)) (.fork (leaf 0x1d21c434865) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3544a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12620c09803)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c6588f)) (.fork (leaf 0xf61dc39833) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c6789f)) (.fork (leaf 0x16625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x18c7112ae)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xd619c31843) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x116a2b)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2b45588b) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19e324638c3)) (.fork (leaf 0xde1b435863) (leaf 0xc658523e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3646b857)) (.fork (leaf 0x20220438841) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x19222424809)) (.fork (leaf 0x1762d4598a3) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc39867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e478881)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 62 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1b432825) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da39471865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d439855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17a2c45688d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d234464889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de39c678af)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1c23646b859)) (.fork (leaf 0x15623c45883) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1422741081d)) (.fork (leaf 0x1722d44a835) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69853)) (.fork (leaf 0x1021e42c839) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x73066)) (.fork (leaf 0x1822c4578a9) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1021c434831) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16224447889) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bf)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xda1a432825) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce394718a3)) (.fork (leaf 0x10e195) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622b45588d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e891) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1be35c63857)) (.fork (leaf 0x15224444809) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea1541a815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a631c61883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635c698c3)) (.fork (leaf 0xee19c2b837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xde19c2782f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x10d18f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b8b5) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da39452865)) (.fork (leaf 0x1422644a889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d42a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1da1b435865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c629c51883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ee2e45b897) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021f43d83d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b448831) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1a625449883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2ec5989b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [94, 89, 77] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b7)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61b43582b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ae34c63857)) (.fork (leaf 0x14624c41803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b635469893)) (.fork (leaf 0xee1cc2b837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023c460881)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124818))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x114197) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234467851)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2f45688d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19e3346588b)) (.fork (leaf 0xe21b435865) (leaf 0x122814))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10d1ef)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744688b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca31461845)) (.fork (leaf 0xf21a433849) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b454831) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1622a453889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16228448889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de33c5788f)) (.fork (leaf 0x1f22e45b839) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ca1a432825) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x128820))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d232463889)) (.fork (leaf 0xf61ac2582b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1922a444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee15c1b817)) (.fork (leaf 0x1ea2d459835) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e43a859) (leaf 0x12c828))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5702e)) (.fork (leaf 0x1822c4578ad) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1a233c658c7)) (.fork (leaf 0x1021c436869) (leaf 0x12589a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x11518f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc5a839) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11a804))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22844c889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d432835) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe615429813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1de2c45788f) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x123816))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1be36c6589b)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xba15426845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xf21a432829) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3d85f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1de33c6584f)) (.fork (leaf 0xee1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1141f5)) (.fork (leaf 0x1d22e454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147a169cb6311a6307c46842d193562dda09fcfe703323fa209cc139027e1cc2167c79d0f3605da166c27315a50b2e5b1892315222352162c8ad054d06c60d88b5e857f24844918b7685731ccc60387308567224448842b19226307c48842af952e2d92156c87715d62902155c86911a50aa622b8bc908b10a9e4ac89f313990a963c9880685471e4c58a87ca8543258c0bb429f8f262daa14ec6cf16c90a6e28b8b6a85332d6c328428985720ad40ba428382f609bc445891884ff2d7c0b784c903b1098e15e826284fb05bc228427b87520e940bc427783562d7a13ac00915462c3459f42739442288c0bb426f924a247c0bd426d96c616dc49288d684c70aec0ba4261824604940bc425f8a2609761a1834102e9096e19f833d02e90966189831902f1095e804901883c30784726425583c2392a129c1e11c9109460f08e46849f0784722419f833e35aa126c19f1ad1092e0cf8d668493067c6b24247833e358a0d0c1a11ab909060d08d5a846306846ac42278342355a112c1a11aa9068e0d18d408447068c69f4221834634f210fc1a31a75086e0d18d388433002c698421783ce336210ac1e719ad084e0f38cd48423079c669420f81ce32da0edc1db194d08360ed8ca483bf077c64c41eb83be325a0d2cc8903d6069463d420b83d631da104cb590dcd081e5aa8614840b2d642ea420396a609fa0accb5302b108065ae80a307ba04520fac2b7095507ce5af875917de1d5a0f4c75d0d8e1ce208cc11916b9078672080011c8507660d38b5e80572d7408a802b02350746043807e836732bc0498cb0834734d40c08d36834335446a981718dc62d7c0b8419f9abe06146b0419d8ca62d82080cd211a3e33cc5d38cf481d334240808d0a8017002c68d8d091a16043400581c503ce346c0748cc919b233ac00581e701ce346c0748d1d1a02340c6798cf519ce335c0f98cc6821b33745d240e99a16342465f8b9d1981002e0fa80e903ce336c0e28ccd03c232f40ed8cad021a067c0d081a3036606740059017202a30f2005c00b189506760ce8c588367074463141a3836631c20d0c1a31901067e0cf8c90821b076464f40e983ce071407381db03be33bc6788cdd19b233246658cbf198232e46538c99021a06940d08c7918f631d463480e918cd04366448c83190a04340f441f583ce07140738d051a0e33cc67a81ed19d6336466581f3996e32bc5ca8cb083db33d46798cdd174507ae0f58c6502fa319a0f5c1a118d107a63428b5c83cf333c0c18cd0838b039c0f08cba81cf079c0f481c5034a06846458c8d190a31e463d8c7518d2039c63341e983be326a0f3c1db195107860f081df03b232720f0c1db1955077e64980031929076e650817f194507660cf81c5191d067e0d1819f18fd068e0d981a318dd06ce0e881b318c107460e881d9202a404c61d41d9801631220e8c19d18ad07160cf81a518f9067e0d1819f18d9068e0d981a318bd06ce0d981c52026404461c41c58016311a0d9c19d18a906960cf81a118d5067e0d1819f18b9068e0d181a52022403c61b41a5801631120d1c19d18a506860cf8c5b0342068c806900b1865068e0058c4083430674627419f833e0684807900d186906860058c42833f31440cecb571899002e5a98c3e801300245f2800a833700245f1800a833300245f0800a832700245ef800a830f00245eb800a800f00245de800a800b00145c38006830b00145c28006830700145c18006800700145c08006800300045bf8002830300045be800282ff00045bd800282fb00045bc800282f72d645aa8b7282f32d5c5a98b7082ef2d545ac8b6e82eb2d4c5ab8b6c82e7002c5a7800882db002c5a3800882cf002c5a2800882c7002c5a1800882bb002c5a0800882af2adc0054155914e001a0a9c8a5000d0546428800282971bfc00341498dfa001a0a3c6fb000d051637b800682871bcc003413f8dde001a09cc6ed000d04de35d8002826b1adc00141318d66000a097c639000d04b631a8006824318c400341118bda001a087c5eb000d03f62f3800681d7178c00340e98b46000a073c5a100050396003859d0009038e00385990009038600385950009037e00185930001036e001859100010366001858f0001035e001858d00010356001858b0001034e00185890001034600485870015033e2b38008819b139400440c989be0022063c3e700110316158800481730abc00240b78556001205ac2a9000902ce153800481630a9400240af85460012056c29f000902ae12f80008153096400040a784a20022050c24f0011026e1268008812f092c0044089830a0012041c183000902060c0800480fb05fc002407b82fa001203cc17b000901de0bc800480eb05dc002407382ea0012037c173000901b60a5800080d70514000406982860002033c0b90009019605b800480c702cc00240618162001202fc0ad000901760558004807b02a4002403b80da001201ac06b000900ce03480048063019c002402f80ca0012016c061000900ae02f800480530174002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3a12118c23104920ee4733424987aa39d2118c3cb1d05089e113823107723992118c3d51ce5089e1e58e8083c3078411383eb1c61089e1ed8e3e843f095410f83eb1c5d087e1ed8e3c8423094c10883eb1c5908461ed8e3a841b094410683eb1c5508361ed8e388417082c125810d1a9608c2105c3bb1ae907ae0f58249044e087c6a441eb877635ca0d9c211054606cc10681eb04160f92229c5bb00862d6a227cfb709963ee2226ca1d0d8a1e3421443e1940a0f845ae43458c4e2d74052861f0689097e5b5854b04bd112e00088b51126217a03fc17f010a01fa1c0c54b07010e460008390813b05fc05e809d00fd112632f8b6086130604184400980122cfa1cecb6b15da286c56a420f841e2da208fc39b17920e72032cb5d006a00b408f403d807a01941cc4447873e2e6c1cc40bb830602ea222c51b16d5110e28e8b6a800f001c42744418eae2d7a21fc00110bd10f65218b648333066459740f381e62d6a13ac9f904e908260b8820884cb0004132443b91b62d8a1f7c8d916c505360c0814c830f061c1f74437830a1c0221ac17f00fd03b60768b5a81ef03dc5ad40ef81de2d6a078c0f116b503d607a8b5a886705f401b41ad835a2d7a0d4c1a916bd01c60018070886312a45b4442f89462da2216c4a716d110ae2528b688853060435e430186022d8a17fc2ff16c5109e2558b68884b29145b24423948e2d92210ca4916c9107e4698b628337066c59c441d91ae2d8a20dcad916d510660048b3e882f2b4c5b54415900e2d82201ca3f16c9100656d8b6a87ff2b5c5b543f795aa2daa08bc11716b9045608a8b5c844314545b542138012160a0efc46908de2dd2021c0430b7a2d8a086c221021a34a46958d211a3e0404109810d1a52040468f8d211a561a646858d0f19f2077c66e819c84272d6c0958b5d1a12343c67c81df19ba1982086c3f70426342c684810d0426342420083f707fe077c67d8ce104220a8c0d9820d03d60f941058c73171631d2200c2131a120fdc5ad8cf519f20ffc0ef410d99e633e408681de87ff3374060432d9e020cb478143fd85820b0c0ba416996be06240b481d887f736743b28d9e855b0ab45b2411b82362d721f2c3e5190d084e1098d1287830f047ee43f987823f6a1fbc2131a2906ce0d98cb285470a8c66143f591aa2d8a18dceb306363ad21f9cde90fbe37aa1f8cf0113463c0a1f6ca9711b50fae71381c51c490fa66fb8de9177637aa1f3ceb3124e3ad21c7cb5b01de2e840764381852a116a16fc16f08b1016e02d85d116b909165b4840904331324107421584de0e3c0bd41af835e2d7a107c4a9179612820f6cb5b01ee2e2407941e78b62234a0e2cb61038a091441c8b5e838b20f45ae41a385be2daa0d0cb5f0dc20d420cfc29d03fd03ee26b838081d3253c4a5817681cf2d7408c8b9b023d030e1d383a316e9002e1f383e9033e06840ed8d4f03460854107800b01ce07140f38d311a3e34cc66e81ed01d233746908d1f195e32c4061866916b503a665b8ccb01d233746908d1f197e330407d867f16b903a666c8cc719ae33b468080e91a2d083e1078ce70432040467e42158432040410a8d011a32002c69943e9877635e21f3cd7b1b11088e1dd8d7683b7088c1f382131a32076c10a8d0287cf34bc1098d131a12342c6968d211752347a109c1db19fe33f40f681df834a338a0edc1a5041e33a20d2c21307ce0fa40ed81df07ca06921f4c1b319690f9e1518cc487cb0f945ae8c830ba232121f2cc8300b632121edce33000e38d21eace6d000a39ba1e5ce7b117239f21e2c3c516ba3cf41f08f3a878b3cec5028f3c87872d947d68a9b1f5d0f065b28fd906fa3f5a1dfcff903363fea10bd0010012400a10ac20f19da085c15181c51991083e10a83bf0366083a1dfc2a3198d0eee6b68b610e1a35ba1dcce61052e397a151ccbf014a33020d5cead1d823b0c7598eb51d4e2f3c74f41a78dc220b4151407396be069c03981aa876f2d8c2dc89e105a50e4e0c1817887230a3c1608264871f21c446d438b8fb61f6413743339f2211b47c9432986660ca40bc438980ce018c0fd41f596d2131c0fa438786fa2d921c2c51916d50e0e1ca80af07350e0614a845086ff1c345b0437d95de14c45b541c7838e07240ba437b896212e45ba40f984c205e402080f886df19c411d80f280b7174c02d8b5e86d3104c208817486cf29045b24365903220745ad83cd012203ba1a9cf9114e63e4a0ffc1fb172207fa1a8c74f16bd0d3e22d8bad08a90d2e4f789f916ed0b562a782d4868b047c0bd800504c10d063b9877916ed0a864b282a0807300e45ad833196c21942197c8b102ed0c7e263831e865b26bc4d4817a865721a45b243238fd62dda190cda31b6d08766f4821d1bd50c7e14a8310823b04745ae42b191362a9c158431d96d210142648306861f1b6c3e5430d96be06c45d68276828b04e40a287d286171c24184c6c30d790c1e2508b6883273f040c98fc2860b3c041d58f0285fb047c5ae42fb907e210c08c42f9866e145a17bcb0516220afa052c0a50c522d72179ced71dd10bb67a481871e950b967f182e485d7101428942e9911a05ea09fc13f1fd90b9609f8fea85c729b45358b7685bf14745db851285b721ec5b24145828e051439842d98a5e072c28c42d78ebe1d8c5bb42d58396)) (q (ReplayFast.packedGroup 6 0x113c6bd859d001515965b48f5708163d62227cd43053a351212bc44f16d106ce0d9845304ad15562aa856716c50f3e7968f2b0aca0f3c5ad459f9fee085a2cec1db0219166e14a8599898e1142024c049007210ca186ca8d151605ea028c741038201441864597878e0f445ba459589922da22c9c28d074a111a2c8cd210256347a0aacb6516c621cc21d81550805163e4348366808f00e402384328b1b2a645b242b9952e1b3415c458b852209921e7c9eb079e2d8a2a8cb6304de15440bd41bb96c609bc0dd458996c609bc0bd8873087505060a0843a83d31d7436381e917d61cea2c3c75d02f516166ce81c11b3d160e6f487e91bd516061fd8d8d07d507ae77081a59dea3c2a080c1a5020207aa2bfc0430b7203ba2bece931d4d00f66ce876f1b3d00be07980ef007a00bc0bc457b81e600bc07743b39e020ecc781457988aa2f1c22c45639ee23e120d0cb5f03421b842b144419b8237220a3cb5f0daa1f4c0a384408aef04945ae45759bd21fb46f54573852611422b8c867087d15be48a8c1b122d15a602581a88acf393c16d8e508acb3cac1e98f2c8ac703f4220455d8fae15720ddc17b037621c40a0cbeb07dd04ee6908d1f027605040bc4561885205da2afc293069d135626a82128abb1f745bb455b9df23c3a2aace4f04f239422a8c8730839043e399810f0e7115161de81788a7f1384242813f0916082c17282408a7b1f6c0bd453b8e061c1c0bb45399b923772217c42f16d1052e3ed861f0fa1050e0a581430fa5044643b841f022210ea29bc52f044114d65b185b9152e107a299c933125e2dda298c86f0895142613787e70a1114b6388870f02ed14ae18e8b5e8a531c2c38481768a4f05ac0a642078e120c220a9c42302a60d9a049c093040d148650a8a1702ed0856434843e837708545b14035942a1482018c031006a03d20dac1b5037609ea292ca6f14e205ea291c86908950df6297837d07ed1486436844a885f10bc5d884268a3b09ac132451b8526099228ccb6b0a5e073c1c242d985b22daa207c40f081a05d21bec37d16c9145e01f818b086514565f48b5b008613fc04880ee8a27286c50e81768a130afc3f0826e8a0b286c448843e89ff0f3c4f18b6289f70c1478744f796c21c14409841489eb2d8433244ed96b603dc5c980f089d3023407944e79eda3e02128cf5d1e620942272cf071e35120e76e8ef689033b74778447f9d723b3a23ec20d1d4511ee7478ea287b73a3c75443cb87b60f2a23ccdef1c0911be6f78e0a88d30a246ec44679b8a3762232cdc51bbd091e1238db688c735fc6cb405580aa36421f5cd7f1b210f161e283eb09063d7a1e2c3c51edd0fae1f5825109023cca1f5c3d508fe3c721eac3d508fa3c221eac3b908f63bca1dcc3b908f23b7a1dcc24f08de3b42127c22707d63aea113c20d07aa3a92106c3b9041a089c1278e5687730ee4748420d88c208342348e1c88c3117c2338e0688bf0eec2328df087770a242318dda85130a242308dc68513091c22f8db8848f086c1dd8da4843701541238d9283a305fc009825b03a10156112821b1b0100de007800d02fa015414480368617060450e879b0615138e42285e08787281c2ef43c1964a1ba21dfcb310ef90a065988616846b15c411a424d8ade0a020d2c1a5049907ae0d28d0f03d60f0c6934225834a08941df8d108327064c1e04487890e0f02246c19309191386243848c89bf3e3c7cf44dd9f1a3e7a26dcf8f1f3913667c68f9c899f3d947bd44cd9eca3de2261cf2704a912fe77f8f14896f3bf478a44b59dfe3c4a259cefd1e2512be76b8eea89573abc76244a99d623b12253ceaf1d8d12967588ec68947092c74d41e19c220782250ce1303c112766f38dfa893737946fd44959bce37f2249cdbf1ba1002e0058dae849b343c11241a5849a0694672424d99c233ea10bcff1042d09067f7821684473fc47fa420b9fde3fd2086c10d1b31002e086800b1b35076e1058d82821b124c111824d048204340ed8d4c8927082c6c344918416361210bcff3042d04fe7f2813e87833f541e0448d9fa60f021fccfd107f1122e7e783f883273eac0c944879f52064a1f2cfa707c912167d283e485473e8c15143c589063d6a12acf3904a9094e79b825285db3cd417683c51e850bb61768f50890712042418f2f078a3cfa241c2ed1e99120678c847f9e0a11f6777847b9db611e6766846f9d6e0fae75083d587723a32125ce5d0495092672d82488463396411843cb9caa089a1dcc24f07960f5472983b91cc50f561ea8e7087970f2c73f41e19c46078210fce21043d084670f821087b7386c106424f88d2093c1ed8e1907d638a21edc3db1c6d11a670184679bda11966eb84639b8611866da845f9b420eee6c78247843635f2112cd2503d5086e1e183bb048e08946a38d2304350eee1dd8d70878734341dfcce119ed06ce63a81b284af31cc0d9421784ae085c1df8ffe842f085c803425784ae0f0c1df8ffc8787085c802419383263efc1e18fb48327064c7e443e587ca3ef41e18fb287cb064c7e342a385463eec1e18fb08547064c7e2425584aa0f147a3425585da3d52129c253078a3d12129c2ed1ea5094612883c51e8109461768f4e8497092c12883b91cd509461ea8e7884970f2c74342498492092c1dc8e6884970f5473b42498796) (ReplayFast.packedGroup 6 0x2f2416d45c596b633d42e2431593ae2d8a0c3c315030d17f6297851e88b311440588458867b255c4ad8176856b0cf413582b50b1517ee5b081770cc517e6093812903be09821f4cdf907d237546ee45f38b0615d40bd45ef88e62dd201dc033007603b22f1c5d309d910d604f84348ba702f405f81748acb3c3c7cc8f231f12094c258c5bb1ee90f6614a84468793205c549819a830f12c41bd85cf07920f640c34527977e0d72283c4c908a10b6e2648458805b00b416d44998cca198c0bb4117822a2e8408b448f8312149a244c4ff13ae0d7222acb610cc90b6e5b086650cc6144c5b2402d805a06045b084f309fa142c2f0865f0cca198c5ae817705b60e621dacb1715b90e6645a843f1122225422342db8cca060433181770ca22d6c13c82c710da2d92164c39b178a0e6213cc27905b62d8a163c36117260d6a101c20316c90aae3c58af115b90a962f78b5e840710f45ff842082c31e4c58a8adc827b098407340d182d61142016c18116c213cc28384fd0a1a142c2f1802d0932178432886650cc62d6c0bb80d104062d840b08b610cca060433181771162197c33386510bc215dc2f282a516c21c1409e42a58be215ec014859d0e0a0aac08c81c50549058613d84890f16123a068cb630bca0f340b080d116c505865b28513116a2d8421f827b052e12243c581610ba6053456e829d00fa10f45288454849b225c21f420396be132209ecb61103a13da04dcaed15b901ae5ad813d046e03b2016c02d0bc62d8427985070a1a01ac24f83b504f617e41da827b16c2080c328809a840701ac1da827b074a06045b085e10ca2199c33286630aee06040bb8b5b1172005c0078b65152e21a42b285f301ea010c20e841f13ae0d5c101824d059223a416345f996c617922f9c4ff139a238c21d42ab8cca060433181770ca22d6c333881d0be215ec5b2804309fe2a5c15545e58ca2026e33385770135148e50d80a089ef2d8441687930829123e5b0882d09ed06be5af81ad171a06ba1dac3b50913053c0a6807503f50ed65b0878b0be6053403c83b509ee197c5af81ad035e2e345ae40d196ca032613c886d06b10286458821481372d6c02083cd01e9025e1bf842c80d72d84216818900d62d7c389882d0f2613dc20a881d03f101a611d81f8805b178c0c08b610ad615b4279850709fa1434247848900d205341d380c901a21e4c29186510cce197c5ad8b5d0b9e025c03c80a104f600b407340978bca025c04d823d0bf207f22f2cb61035e039c3828415103a053c2f284ec81930e8c1d38b6106f62d8c5b285e10cca198c06481768bf3179c5af45e5805209ea291c3b5036a20b45af43b5838a20b40d7406983022d8403483b516c21e2c2f9827b0a462d840c0858d16ca2bb436685f88a472d8c25885e50bf50ed60fd81f9019e01d405385e10ca2199c32f86650cc62d740bb83b516c62d94064c8b10a26159406180c9052e148c22d43b596b612c41bd83cd0b9e0ed407a804102f117ee3288b5a8bf31994331858f96ca05dc289858e8bef13fc4eb83588beb22c421f40318ca2199c01845e78bce2d822f9cb6102be179c5af416184f605822f8c6510cce15dc07b45ef809617b611f81d88bd71c1439c45e5818604f45b086670cbe2d7406185e516c2012c5af882d09ed179607381c5047a17922f4ca1316262b722bbc6510cbe15dc5ad45e7905a13da2f2c4f716bd178e2f1809116b5178e5b086508bc3199415043838bba00ac1c18178818303043308b5c8bbf3a7c75e8ebf07ce3a2c23d45dd96ba048c04c811a8bb3163421545d587ba028c1ca45d395da2d922e8c1f900f607f2180cb6304e20c022e7c12702522dd22e5c3350526147228cc0c502f10b365b58b15059911165b58445082614641b4444596d614bc2228443039a096a28cc25b0a3117261e683d3139a22b45b145c5820208942c88d0886af0d5c5e883588b870cdc2e0c52f06b1167627f83e11399159628982148a7f0b6c2ce843e84af2d9412b8f8b09be169c29f44c384ae14fa243c257090d0f3e1e784c284a315941e782508547095c15143c5889e15941e781b30aaa0f147c342ed879e0bb2248c44f09210f2e2aa83ca841b113c2aa81b3041a3aa2118c5550461117e22781b308be382a124c5550491128e2aa84a283b7113c0ed410d889e04321dcc1b30aaa113c1dc8ef0844f113c2aa81b3044d11f60d9844f0aaa11f2234c44f036611a21ddc44f03660eea127c1b3089e15541278ece80ab06cc227805488c3113c0d984608b7f06cc227845f1c09091e22781b3048d086e22781b30435089622781b30449040622781b302010a2622781b30512377a249c00b0925138612b84e08327095c0c9448d84ae12321f2c25707c9121612b8484899f159426744cd8aca1332129c3cf04a509561e78f2904a916f62b28f608b7715947b14571912615c22d9c4c902d607620d8c1a9176206c22d7cb6909a2062c18343b19bd208bc6f543ad875a0ec45ba45ad96d61e4c58b84168b572c5437087d28b53348434c8d1e83d73b6418281ea8b4f3e647cd83531efe3e122d2cf91061a3e4a18bc1b3089e086c190824707f6363218ac315062e2dd2078cb5b01e22e4407a45a382de06ba18dc31b1d4e3a2474945a1827e122c172859e8b3b22ac45781768acf20640488b5a8017))) (q (q (ReplayFast.packedGroup 6 0x4fc1fc822305ca085a1cac3dd072908061008b5c8c130bb47c4420580b608122efc6990c12177a35dcea70d611ae6346821d1be51ade706821e8d6b3e443338f928d67369c34a430186260c021cac34307290be629782f88d633af434c4201847e0802357c1cd039e05d2164c05d00ce0b22356c3e113990e5604f8394886f1f6421b46ab8642372a354c32108cd1a9e1fc82e48d4b3a5475346a39dea1a8675e86991dc11a7e22780050be51a366e58dd50c023774346469d9dea184a34dcaeb15b91a1670482108a330c846e58ddc873f0e7c02f851888c311841e545b58b6a0fd231dcf91061a3e4a311c09902390af602980bf0579095e12b8174806f00fc01b447f88f611fa08bc11716b917d65b58af10c4516ee5b087930c0916363cb85558db610a2245c3b302f20ebe78083af1e05113e6f4822f1bd50f560c1817a86bf0d7c23f4391860a139212bc25d0721094624582e4837f06fc17682570b1906ce31d85f50d0a16ec12885550366113c1ea8f1a8b3f06fc2cf43178d0a17d418b44c3837e130a1e2c63b0d0a17d42dd83c488ff18ec23f420d8d0a17d42dd820c88bf17d4342845e895f18ec25742f38c760bca1dcc63b0bea1a142dd83b886bf17d4342835e88d317d43428468877717d434283ba80ab17d402a44618bea1a1423045bf8bea1a142df42478bea1a14123421b8bea086a080c5f502010c86342832085131a142fa828889271a14249400b8d0a002c6df8dd2827f06fc09f42e5837e0b9234cc63b1da51a5e3428dbc8d2b1a146dd453d8c763b52127c7d90a79089e342863b0bea089c23f8689049d16860df848d0b411a4e10e8dd4861b199c0c1830c8d230e1c04883568d1f2dac0d181cd04b91a366fa8dc108cd00a6014831088df11bc108435182e20d42076c04301d91a2e5b58aed0c4518fe1ff8c2f0c7d0316062808902f11a263048e9e837f3f7c2ac8fe0836b06d40df80c2845f08bc343c22b02f11a166d88db30d071e545b0468189623e2233fc8b5116e05da292c0e501c614945b2447988f20f2a33ec48109c919ee13d833706c517162fa8b5d1a16164410d42258bea08942e245f599ba03022d4c5b31d55153e4ab85f485b3153c19b852f05362f7416c4225844a04042d48d0a81a3103c14a80d08bab0a542ab85d4823f0ea404c811e86533acc1948eb48147028c1cb4679842237cc7044677866a05d21cbc39517a20e5a250c27b0b260e6c04c8178842316ec10843cb8b760f2a10fc5bb043d11f62dd84a083c316ec0f042278b76089a1afc5bb08f9093e2dd824e850b05e413d827106bd099614282648ceb0a541c0807708a119ce36d844c8cdf2da4202842c876b25641da466d8dbe05c436d850716bd017e1cf805f072919ae2a58559083501fe0e78343013e01fa1f8c3f11dd911066fb83e907e61102334cb5d00b2039a333c47508ee05e2205c40b16d119866ce87771b3d197675989351d6916367b38f708293043c0a48738897712ec2c68b628cb7275c45689cc8cb31dfc2f346578e762fac39c4655901e206c5bb4653800a05ea327c599098e193603b845a81ab035406c87030d861b6c2b0464b943a0c2230acb5b02461852324c6df0851190e0b886db0dbe2d7c26b84508c83135c13e463f8676105a2ddce1704763852086c5bb021a18f46ca410d821a36aa31ecd9d1b3e36345d98d8a8c773b2c19d8ec88ac3144c2b0463996ca1b3443b8403185a0d9a31bc38715d60d7231ac1f9014e07ea319cbb503ed14565b1841d0a2a10ea057c0ad015e0d7a318c0c5016e0d7a317c9d709fe122405a8358850f0a1c132427d8a9a09f229bcb6b04b614da006c5d3001910f65b2843d182e108a316c86701d210fa2f7cf0b1e1a0fc4776848085a326941684401929a10020dfc1b7037e09ea267cde9045637aa24ec35f172e0d82200caeb0801066657a8198892b127424a8de91bd637845dd8dd4899b2d94576836688032dac1fb8c1308010f3e1e784ce84ab0954267423184aa1332108c211046116ee0868dac899f16ec26742ed8b763dda125c2ed1e0e3c82124c2490aaa092c74e45bd84923a622d9c2491d2d0bb617685bc84a73c94129423b8476209c5ad457196b604942e980f485572534155419d89fe0672298c8ab0ae114ae0c485b28a2f285429845058e0a0dfc29543ed92be141215ec2bd0a2d0b7e2a682de83a30fb45b1400d801a07422c5c2c10b150ad620682b48a470aec20385ca891f258c29143339f223e4c19985ee8813102424741b183622d7a315c7870d821c242144035929600d2231c49108c513a62748b5a8c532c5c1ff4627880e10240ba46238f160fda310c36904c906764eb89db033a2d8a30ec87716c5162e203858a8c373c8c129405780ae10ca0cecb5b007e03d2060c0c1033a2d6a30cc8770a6904765ae811b171a047230bc3cf09990bf65ae811b171e0bf230acb5b011607b2271c4e31569184e785860f8b7a3c7c17643419b3a0d046cf460d9b3a070c6cf406380c6019c0fe45878ec2161a2d3c7910f1e05da0a4c14902f5167e5b28f671ee23e2c26f84e1027e167c172848b0b4e1212305c3e716c518267598bcf1d69139627282508c0f2d741ee8059023918165b08705105a1052197c8b3065d180e5b08bf7082918066ea83f31bba37ca2ffc4c908ae) (ReplayFast.packedGroup 6 0x8a40bc4063868e2d9432f8b5d04f2018c45c82b716c62a5c4eb843b064e2d6c03f83fd0302079c47789cc80c7194414a806308a6197c5ae8b5b00fe0af41ee8bdd00b2134418882dd085a09ac229442d82ea062421644ad9af6067a229cb6509a209e432f8b5d00b20f745b18a9713ae0a541c6c53116c50dc62a0816508e21172110c8290829061e7d08484815305940dc81b080c72d9432f8b5d04f2018c20980a9056e0ff45b189d7064e01fc5ad40a981521942055c6c502ed02a6054865f16ba018c5ad82bd00fe0da2054c0a904f2018c5b28b63152e104c055865f16ba01642e989d700fe05d40c5843308a60b4a054cb5b0ca1018e5b28279030e018c15b8315064d018e0c3806316ca197c5ae83710b7e02a438381cf04410dc626880a504f22d8c4f485b905a5061e0318187055608820c3cb5b0cbe2d7403181a316ca016426885430a920f7403f8581057a16fc054838d06e205d408b8189047a061c25645d98f9a30443e745bf87ba0164268831105ba109a2c0c4d1014a09e45b189d70e0e02a4298c311115a249c21d437b8a8e15041bd4431811603da1aac6650cc61bba193c8b9056e14d2183c54916e90b262a5859a83cf2d8c612894f01d20cbc0f342ab839a073c1fe427584762064077422186aa0d1c110419f88c61acc2c084b880c7101413a894d0cbe018c384837f04f213440608499055622e415b8b6313ae273416482c30002067a164c431097623bc21d42ab8cbe2d74031870909320004060837f09a20c1c155865f16ba134402c806306fe1c240608663060e025c25d8499000209e44eb832f05de107c2298433033d0aae5b182bd033d09d63288b5a845f2d7403985be82c3275c07dc32f0d59018e32886650cc6018c5b1879316b6197c5ae8059056e253413c84d107ba09d40e28b65082a2bac376851304760e041018615052a199c18c831080c7018c32f865116b62d744a684d100fe0ff40c084990a6203462a580d080c70aac4eb80630cbe2d7402c894d04f213441ee80fb0ca22d6c32f8b5d00fe0f743c982ab038a1054407881b0cc619940318059129a1344139816115c208bc054870681f7152c14a80fb0cb622b4188819511de0b842ec843a855719445ad80630cbe09d44eb894d04f2134432d88ad084e23bc37540b3815a02cc188427596ba01644a684d116ca1bb42a5870e814b2a6c21340638cbe2d7427e865101822d6c13a8793129a02940e284150476204c40d880f0d9e018a13acb63057a067c3c98001015212645b2866d0c95067e5ae807f02ea00b409180990c0d018e3288b5b0a1a13cc27e850b0cbe2d7403f8063005a0ff40cf40638592022c091809900c602ea0cfc65116b6197c5ae807f07ba029411f81c513ae143427984fd00b209e4268802d033e0e0433a8295016e05e44568311064e0abc170843a833f1e4c3318665129a13441398b1502c22b8411780ad0ca22d6c33280c1052e02a423e81750932062c36f864900921f4c343819e845f275c4a682790622196c4568275057e0b841a58a91087502963288b5b0cc61994060865f129a1b3c05242018f26144c37240a58a1a13cc27e850b0ad615b45ae805909a208041ee8669022e049405287110f2625341398b15055614c424c86df0c921f3c0cf83d9016a08ba388c3810cea17e2387cb5d0cea0f7414a81170622026412c470d857a05d2383c4d10b5e0c1c381c18902e914c651085308cbb2fec20a44a79d3e12ac2538eb31d6a1974755892d0b6617cc380cdf3043d02f608082251a1602f467a42418b660902265c4cb16d11bfe5ad8cf50b891bf676084ae8df711e41f983ca87230ee41c846f7879611a437b46f987ce3a2a37bc3f308f1187630e841e8deb21dc46e462596c622b4474843a88ff3a7c1f3847e8acb18944ce42178be6000c227413f827e085a261c4d91dc2130c77d85648de70fcc23741d38b7a3aaa04ec1d3013910d612e84348de32fd43ea46ef8a4202840bb46ed95d61b4a375c4bb08750b56297833705a91856060865f0c2a2d72374c77f049e1eba373c07f057a0da2372caeb07691a3e2a5868f04bd1b8e30086848daf04041f542419d56082e760869483273dcc7c28f9b090a064c10586d704811b76297809103f91b667b98f851f3612140c9813f042e1b5e35382a31f2e3d9c27346d59d1218b2339c07f04ad14b633184990a5a19ca369ca1302c11b3e4f9865a8d7337046e484650d711b2e77d8f0e8c5b0f6c1f386b085cb3e5417243cb9b820eec23c8693079514f6176859e81a3004c00780d0801b004c00a800c88fb22c406f862c81ab037c3cb80d4849311f412441e183c20922251c47d0945088e0f084a2827f04fc111420b827e082a257c53d095d1a5e29e8ee68d2b14f4772410d821a1a5a10fce0f043d12e66d48694830f12e40c346c98cbe2d8217cc2f916d518fe31f8b6a85b30b645b5440188022daa29fc0db01be14fa05ec64516c100de05f803680ff02f403f46598cb22d82295c52b16bd1b163c78a170dbe081a0acc29d02b1031603380c48d83021404e45bf84c204621e5c5bf07951afe6ff868488bf37cc237421188be08421c1c32108c901165ae85dd0706039c0bc809f008a05d20d2c1a504a51a6675f86988d7b071420a43f987e637ca099cd210266347a172c1930546)) (q (ReplayFast.packedGroup 6 0x49c0ce84970982100406180dd06b9067605f8b5f00a61a1c117827b06b602b42234117822e014c0ba802d018217720a9cb610cbd05465b08b5d0cbd050e5b0879300c2000c0a98b5b028622d41038091046608d411b815115d62d920a8c151087e21b45b2415196c2000c32f8b5d0a1613f42b5856d17ba0a5c0a8889302b60e6405f83ab074a030c4c184bd033a11440378260846b2d84001865f16ba22d406f897b12fe18cc21f88e30e56050415e85bb16bd08ce5b080030cbe2d7445a8b5b0a1613f4119815102b60e6405f80cb069a2d8c2bf89d70cb6238c1f7423396c2000c32f8b5d116a035c5ad850b09e611f421f8b6304f20f34065871906c5081e5b080030cbe2d7445a8b5b09e6143411d88130ace17441038b610ace08ec001865f16ba22d406b80df16b6275c32d886708fa238c39580cb0281081e5b183cd01960e3c020815b087e09e433d415b96c2000c32f8b5d01be054439541598af609ea0a9c65116c1050e5b086510cbe198c24c8529085206045ae8b5b00c22d8403f8175028608ec20a882d16be0d1c02984c9064d050e5ad809116ba032c5b182ac81972d6c1e6803f071d02c621481710aaa19243368b5f01620b6a030c00109fa2d845ee86650cc6126400082cf0a5210a40b8855516be1b7c14985068057155427a85fa800713cc2868b61159a258c4b28ad10a5219445ad80030056204c2b38069053a15542f0402b95a2258c4b2800316c214a4416841480072d84568896312ca14a43288b5b129a142c2798b5f0122000c5b183cd0a4e0d5c135802b047619745ae82bd0e3100ae4a6800316c62d84568896312ca14a43288b5b012213cc1e6835704d6142c293850d00560e941d48b5b16c602445b088130ba205e42f2402b818219740778b5d007e1c62001cb6106d61cec5af8b65152e22b45b08ad112c62594294865116b625340488ac115922b3428584f30a1a15ac2b6800316ca2a5c5b08ad112c62594294865116b62b04566894d0a1613cc27e8bdd08aa204c36682a10ac2105406084cd087a054c0b881c50055000e103823b00d2174436e829d087a0d9c13c83590ce60b1c03084ff079a09841d381b504f600b400180cb02b2071411f823d02b6050c11a85890fda08ca103cb65152e2d84568896312ca14a43288b5b15822b344a6850b09e613f45ee8415018207142f086c3040e10f41b3815302e200aa1b5cb5d0cbd00ae13c8149058e060c324866d06e60dac16d802b0ccd1cee5b0865e8e6b2d742e9873481972d7c5ae804b152e06c407381710196158403885b1124e0fd239ac17500a6039a397c075035d0b8e5bb82e315120e02395c50b09fa2d8438c839909311ca633286630e411c9636684cc8e4309cc0bb82a108951c7e576851315b91c3e04c809f0e1d080633282008e3b027c006471b96c2199433185130cbe2d744a6850b09fa0604016849900ce21b41cc47198a1a1c441d4870e8e2b0a5c44883968e23027c006470f805a05d22f4caed12b217a2223c44709120b12386c07f0e191c0e5af84d100b205a2293c52706b51bce033852700c11bbe6e48de308810e6e00f8019013209ec1cd406180ce01841ad46ed915a2da42918b62866b0cd4149844687f30ea404c812301750a2611284911b2a1acc6e5828907f208422d0cf99090a1682375cb6b129a0fda0f4c70503d11b9e1dd86f28c472d74091862280ab2d74685859100a91b963f185088d9f3a2423f46b9866e25342a58442842b224c10a4693880a141a239cd9d1b3e0fec5af858508e51a1e0378079035d19d63c984168ce70cec1d282c68c7309ec1634633939a18a645a849888df33d45ad8b5d1a1616441e543158d061812108c2250922365435983eb06421ae46e083bb04221a4c23742dd85ba2d9212bc54b052a0e541fe40e996c62a5c30e40638cc61994031840516d62d944a6879305f9018e12b8063129a0c5415b88b916c6275c5b2887711de0502031cb6b04ae018c16186650cbe2d743288b5b01d20c5415b8b6313ae22e45b2887711de0502074c0e9030219ca30cc28b08b50bf65b58aeb0a260fda04acb5d04c205e404a82fc8867250c3674327838a0c9a200c0bf0865095e5b2825716d6100450d8a1d0931095e12b8b5b0ca116fe4a686ec871b0bcc25942578cbe2d942688063071a2d74373807f057a095c0688181006a1262009c013002e16fa303c6af0a6d16fe2098706871b2d945b18a9713ae21dc268865f16ba0a5402c83dd0719066e40d819a82d308fc0b445878b0e1d6a18ac8b9056e0c544e644538476114a2c0c7610e6d04460888b628a632d8c4f4861916c50b7657d82dc81071b7c315406384f2018c5b5808311720adc5b1894d13ae273447781408107018c041840b08022d9216ecb65152e18e2041c4d10a62025c13c82950cbe2d7402c83dd06220b74041454993d216e4169453180c62d9414a8b6b0f262bac298840114361262298c64b143a19ac33642ad96ca2a5c3618a1d055912ee5b587930c5111ce0dc81788337279c0cd446d88e611b45ba44538c6601a20cdcae7033510b603e81f6822b1af408a408396c6275c041427f847e09fa213c4bb084d0d1e0c5870281072d8c18888ad124e050203bc077010606ba0a0c14116c50c9e0b8874703b108b640980688453204c20a41e7845a) (q (ReplayFast.packedGroup 6 0x2b4034403196c2000424c8b6500620c2a064cb610ca22d6c060802516be048c274823b0b75011e5b280c916c62d8433186650a26011a064c02516be2d84001850b09e613f428689d7115a10cc3568659019a16ec064823b0ace1742066cb610cca198c5b2851300062d8432d88ad13ae199443b814111c611f424c8031061503263288b5b094202442f240c585121a12058c3b108e50096012850d16c219443888b5a806304d4098802c804b2d8401886650cc60094286840880632d8401880910531009614e80250a262d92053c08d053100c601880a716c213d4331851316c9029e06e8b5b09e61434016829d00d1026e2dd806900f6045a022c091053100c60188045006228745b24045805a1b0c5b2403196c212640188a1b16c900c65b0849900020d1c279802d053a031c2868b650d9a18d40fd86c3008e2d8c001850b09fa2d842b5856d17ba22b43288b5b01360f842ce865b0cc60d741ac8665018212641c482790e420004247804502ea0a5c018834f02120324062409b805a2d943618b610136014c0ba80010931026e5b2800316c2011c5b1865116b6029c063802d0d861b3414e850d09e602c427e856b0ada2f7404d40c9807203c2053c4f3005a0a74063850d0d9a18d40fd86c3008e2d8c5b0849910d2029c247409b83f6026c24c40c796c2024414c406793e60aca02ecf0d0c1d011e033805d16ba2d8428684f3005a0a745b286cd008e1b0c001850b0b762d7c328849916b600041e682bd01921caa033cb6101220a6202ecb610cbd011e11d856703f100b65b0802d16ba197a016c0f716b6024407b8b5b004a13cc2868b61045a00b45b240458006011c29f402d82662d8c0a18b5f01ee2d6c001850b09e62d840228709005a048c1fc806700ba122405880c10cc603ec08e402d96c20114384870b02662d8c54b802509e614340668b61008a1c24385813316c62a5c0168aed0cc6163a016cb610cc613cc012850d0c6a00b45b080450e120dfc0998b63152e050c5af80f716b6000c28584fd0ad615b45ee8529065e0004434848f0ba6011c0638b610cbd031e08180a7022604242ce86ad02c200341ae80f50c5e05d406780c7008600e45ba873102f213040e1872e820700c404d40cd83f62bb4331858e81632d8432f40a7808e0a5c00080030a1613f45b0856b0ada2f7439487150732056c283834f0206064406280c300720334038403196be167435684890c5e033c0638b75098209dc039803102f1026e24782970002174c5af81190136008c0a985f9069d026e08c812516be08bc0f384c10b9d011e000805302b501165b0879301ee2d6c0998b63152e1ccc021800316c2197420a80c1038a011409180f507f20174023811a808b10545b08663018219740998b63152e1ccc2d8814301ee0094001850b09e613f4286856b0ada2f74016809b038a2a5c39985b116b6010c39c80a716be22c42478297008a022410a834e814f07143318b5f093215840b886c5016219b416d8439011205e40258150813707ec576809b0f7e18ac2c74045891e0a5c458800116b6054c1a785f909da03d405384ff078e16740ef89cd13e601120a9c8b1042905460e081a8828703dc5ad802509e61434034c65900d216ea099c0f716b6143438e809102860fe401681328287143407b8b5b0e3a13cc5b2850b02861bcc099871a8287143407b8b5b0e3a00b4099cb610a46174c0ba82bd007e2d7c1b285ba81371e2c04d40f796c21942030c9e116c5011e1f085c8805700e42f8402596c203dc5b080470e0a054c0a8814300c2142c27984fd004a04cc0488b61075202641cd852706b60e845b18279052e1e4c2a7802a826700b42e980ac81ef2d6c32840ad8a1a13f4279809100f61c44285833101ee0e94293835b16c602b422340f784c200b40bc8175007203dc11d85ba80f72d84382807b09ee08ec40981fc804b0244001850b09e62d841f085c906b20d7405a8719017e067405f800307c22d842e480910e0a143406e88ad0d5a0094084836f09ed009605f80910266039c01280f4833b2d8c01f82750b7504ce130807b0cb216ec11d86dc822f09841b740dd96c21942023c151028601845b08b5f008e03745ad865081bb142c2798091057a1c64293404796be054c685815102863b64030850d16c22d8c74480dd003200b408b8dff1af6076c0868101033e373c6c683eb16be16141908dcb1bc60fa435b85b3003200b4099800b092a088c182850d16c23c5c2b5856d047e08f46ea868d0ca203042bb868516b633d474980910e221bdc0d58ead068e05d43168695094a00e40238ee105e615c427688b905863bec25a84ff078e07940f78fa11d3e11fc78782a71bd237041f384830c363bb40d98f0b04aa183c1768f731f160f1426f8f9b090a0ccc17241178ca22d6c38881250e690376030814302a2054c5af80030a1613cc27e850d16c215ac2b68bdd01ba08f43288b5b01221c441a3811716be09ec06184c10d0d045e1ad835d04f219445ad866301821e4c45684470b3a02b41cc8623093214a40bc864900de01f416d40dd96c22d7c001850b09e615ac2b688ad0ca22d6c04880dd0d5a12240da827b0e3201bc02981b081bb14345b0865116b61c445af811716be14345b0865116b61c441a3850b09e613f42b5856d01321c3c01680530e6a) (ReplayFast.packedGroup 6 0x125425481e087d30fa435b448382021242225c3cd04e20d5a220cdd507e610da1f4cdcf1bc211021ddc1f91b82002c6e6849486573754005849b092a0fcc6e08dcc85cb0eec37d42d58d9e2d8a139ce9f1d4e069a115cb5b07a603ca0d0c26101cd04b6096865f16b904b65b4812d0ca22d6a0afc22b0fa504b6331866504e604b45b1815f12c6112c195415f89321b145b2414796c610741fa82790bed04b60af812d057a0f3419b807f01220e84357834702ea17941f4814d04f504b62028b5f0dc220b4331866504e61e4c58a870505aa0b945af8aa7105a1e4c0968147034214940bd42d580060b52209c4830bdd057e2df8b64829f2d7c0e08b5f047e15a20a6c14f02be104c0a6447b96b6008400f82610bc5108619b863881c73bb40f540e181c6038441686e1084111d6021873284673b64241823288572d8432243e386fe10aa174cf911f262a2c23a82ac834f177c358412d954e069c2d58b150dc20684096814705d229a21b1c52f0536000c202851e84271ac434c868908f5077e1f184d3042504165b0862916c204145b4806316be03545b2410596c20d8c5ad8091020a2d7c0ef86af0cbe2d742dd823b019622b45b141df80022d840828b5f093203545b2410589f214441b18b5b012222e4286850f039e077c08288ad16c513f623c84f782a2198434f44f389761aba082c3cd0209135e5af805909ae1212274c2910c8113365b18a970aa10c7618e873689972d94361820310d205da262cb610ca113060b886e10593101416444bd96c218ac2f0422f8c4e166a069c0d701a62a5c2d8822e878f0cdc1e3432789620c9a25dc3cd07410b3615082cc89531bbc35b44a5813607d2223c95d0a5e0a6a1c2c23f088d0a6e1c28bdd0535103625e84c516e90d861b0839684bf005c0088b6b081a097a08cc39f08b5042608c8108808f011c780449792b20cec2ea43eb894a12a43448eaa84d309a41a84323844a0faa0d9c923124206cc191850884df2d8c4f088ad16c6160c2ba826e869f09841b5828d069d09be13785b50b1112165af816f0bd90d46011801d0c7107461a881d088fb37040e58dc91bfe37546ee86850d3e37ca22bcd950d6511466ff86b687370e6c5b244478c021afa1b0c5590676140431f40b782f209ec1468361016e0d3a21fcb5d06d6047221ccd0b0c8e33d21fcc3cd07f1034626b80d0886f37846fb44259d3e0f9c35d44218e0a161a1fccaeb0d210fbe19d83370c7d0ab633082ac87d30cdc297852687c327845b182630a390f563c9841a84b3096418843c78a9617f2175c2eb16d50f165af805916be05ac26b81d8850f05dc197828686430c4c19043a1812214bc082439b884230042124047808e3c0a1c4c8c1117e1cca1c0c5b90e650dbe30d860f04aa14f21b5c5f908d611c42e7436796ba197a1b1c65116c103e604680f886a3305c1fa43318a761552193cf8909b61682190c27105fd0c76604873080a72d7c0c5805303550c1e5b0865e85fb131c202838085d7152c17542e58fa604b43e542cf8a922d8a162c6c7086d08a63bf822885672d7432f42ad807a0f5423942998db620b412781608337066c5b542898a261a2a143c33d006109fe33286630a2614b44b1868a84ef152c19b859284d72dac4a982fc8337144c576819a84cf012c073423d952e08f20acc15906b909965b5894d05f909363b281f2848f2d8c4eb861c847b1c945b242358c3e0b444ce4233860a3c2a117c5290e6508b65b482c30b5d08560318b6884232d7c26485a2840f0a845b541fd8a860c1a0fdc4c716d107e60868d7b03b503fe373821080cb03fc03241e5848e0a220efc70716d107263478b6a8367058c37241ab84fe2d7a018ca150061004e0098b6882d305a45af419f8ca218520cec4cb1559066e5b5841b18560fda04ec33f0139064604683f882c31bc43e9415b953a066a0a9c1c90d8104260848f0082a3007400c84728287008c00f8472826b09c41d2849c82671b545b14131868e0c7208dc67516d504660c2832c822f099c132410b84f20d62084cf0307661512083c78b15da106a082c26b06b101960918107021604240828064822709e40a040af8c6202bc22b410384d20a1a07dc08f01f30ea41ae40f796d6256425d8c2f0b5903762898b6a819f2bac37540cd96d20624209820e819318840ba409d810e0272063cefb097e185c26c84e1027e09442428f991f1212c430d80c5860a3c3a056c3870a5e106a04dca9b16c901ee3898b6080d31934228406580e609dc0328178808f269c4d68b76806321a4126402d84c217e430c400396c2000c5ae865e804b09e41ad400396c21994331800304e619445ad802516be13cc286802d018e0a740344003804a000c6bd84fd1e2e2f740238031008e000c5b0865116b627cc2e480c9018200945af850b09e61434048835906ba02d42dd809b00d208ec162807b01f22d8a018c031060a3bb476c8f7f1bfe076c0868b5f07f6362c6ca86b31b9e2d843288b5b0b2233d432f8d0b062e372c6f183e90d6e03142de800b092a092438283cd0b922d8c74483e71d26196425481ab08de3e8417986950c5a12cc77c81eb09f6183c30d82ed04aa3e2426f86d909ca120423f890b121a166c4168350806303245b0865116b603040128b5f09e614340188b610ca202445ad40318062))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6c3284193807a19840c940339dda13ec77c84ad0066132a100c55f0d5d038e74f81d301c5069e74a8ea7034d078e37c835e83b3203411041ab9bd61fa46f4407b804600841944065802601940d58b6900f6204c5b586cd15da1e2c0b9896312ca11542b087bf020d06ae009811596d62bb43c583f7073a287424c40e384161be425c40658cbe004c0328b6916d61e2c02d8b5d03561d243a285cd089a0a841ce849880cb197c071801304fe1b344098b6b01ee2bb43c58b5b00b6241c5b4866300ca2d8c069848f020e05dc294830b0f7e1052071c01316d603dc10083051db23bb478b8e9f19ea0f845ad81e3088e11045ae85911a16002c6ea83f309362bb43c58fcb00b635ec40986cd16d20fa47d084c91bba1c04124827f1b1a01945b18e8907ce22b413580d3094e16a4105810705e63be425a8b0516223c3c1b780e30d623a9c749845f070a11a40ec834102e2274c4f7830b05422732032c4c916d62d7410782bd048a148c1fb866b067205d42e9896312ca164c04f8529022a019435e80e684032dac3c5894d019e0e7450e849883c735ec11241c98a1a2d8a0c9c65308e5004e009865e805f1aac6ff86e280270d8c0e58363005e064c5b188130d9a2a5c2c1881316c61b340698d7b03c6004c1da8a1d14361262009cb69080a08b41558013080a07220f1cb5b16d2018c78b8e891a1633d41f0853f088e11042288ed916ba36342d184b91d26002c24a824908ce0bcc1f98dd50b223e8477682770a5a0c142598ef901323c3c239861b0b5a095409985af0122045c5b48337052a152c1ee8395080a08b4268845b00d203441cf83fd03ba00a42f8419396d200bc5ad836316ba0af410a81d6805f064c5b1802f07da2da4202854b066e068a0c9c19316b60d8c5ae8b69057a2d6c19b84f283af073412d84f2832700bc0c98b5b16ba2da420280cd057a00bc331854b04ba08040d1419388662d8a017c6cd10260d8c6bd802f032600bc19b8b5b16ba0d8c5b482bd09e5064e5b18a9701a6160c77683051d3e342c67a8b5b07c214fc223844108a23a242d4800b092a09242338b6307ce1bf42598ed904163be47878b6916ba36342d18e931d4e1ac40f5825304aa0cdc1f98dd50b223e84202854b04ee075c0d1819108e616b416a848104960bb478b84e51ee63e2c26f81931efe045e3628586805f2da41b185b116d22d745ad82bd10260d8c02d86590d062da410c8173038a033412e854b099210140f181cf03ba1abc0e48569022e146c14985bf085e0b9c03480c1005d16c65b188ad13ae21dc0a088ed176e2d8c20286b90cb50cb676c83050cf9011e196876b008d09ae4ef826a8b5f3f34071860f05da167a2d6c4691bfe11e2261c2f3097212d430b84c28b57148c0ba436396d20cdc2a5836287db22b41f685ab0769028604180a08b57287424c43b58efe2bb41da45a399ea08945ad859107d237fc37145a19d4e0e1a2cdc2131dc116666bd83e88b0f0a8457686d28b0b1e2c2f445838e8217aa0c2c18503721dea2bfc61f0bb10e1e35884ca82170e6c1c3810a81fb03f4196457783322dda18dc1d3063512e674984b887071aac1c140fd8eda011a075c0fd01d61cc225cc491097108665b4840504310e0636683808ae3132433745698a56098a221cb6b0a96101422142a38d4e3e84151410796d6041c1ff89650a250b660e582d888b7152c207845a8acf13fc4e6441993fe10622abc94d15b9134e37786591b810c6e105831b09a5087610e867887c70f8c307432784620c9a218cb5b024610c2232c0910b810a261448b6a882711046e086ee88173a4c23240a182ee0cf444b80a087b73a541ed43e3882608ca19cc3390ced025e5b4809717ba0f8a190c32116c5083e205820f09922da2216c08908590fb643483ec80f7063403d8b5e8aa337fc35b43298652182a051c2950aae0f7405144b98416134c019c6891d4d00a6019802887032a5c1c044858e0a0dfc242426796ba0494133412f91fe23cc21d4121824204bc2ec4225844a1acc25c863d0645153e3bf85e68a9311e423986a88a8b0e0c33c84630a870874285453f9af60402203cd7b08790a4620382910b3103365b484c9019914f65af81b5035d0e562a58295072914ee19b83428a5b152c1ee8295072d149619b854b0d5e0d8a28fcb6b0a960be2288c25b068715340e5836285d714445b0425f96d22dac12f82eb041e0d0c1a34511942a285c24c450d90ee275c21d450b9baa1aa2284cb630b7227841fa450796c2197a280cb61025913e66ee87008203040435984b90c7a1b5a254c4930951134e761869489973b0c34b44af9d8612ba256cec10d2d0fae2de83ea892316f475644678b660faa232c5b31d59087e6fa821e88c737d434241f983f23732086c10d1b99111e0868dce801704340054317862e119221ec31708cd0fa618b8dca844b089423143e1844a1242080c10108c5005600a83e084ff09fc5b54173831a10520b3c16702ba05cc5b182bf115a05021e4c44716d50a66265843c845308a45b041e58f0e0a6207fc1e501fd05360c4814c83a307445b1432b8ca22d82067c0cf16d5041e0838b6a86030c045b1426b95ee0f2211ec23d16c9036e06d826a85370a6c5b541e1919e233439940319162255c01840bd9bfe07e46ea832b017a078425683e88953) (ReplayFast.packedGroup 6 0x36346ea83ed1f9a3b6474f83e71af6076c11284470882002c24a85911a160fa405e824909560bcc4098a970d9a043c2d180e300ca08a4418865704d61dfc0ec80fd018e0af412d81c501821ccc4f980d3093e00f402d820501520f0c0538ab3022d029e0218b69080a22b44648107123604641a3403d805e10cc5b4818b04b63b6474f83e71af6076c3288cf5044a111c220800b092a164468583e9017a092425582f31b1a168c07184b50182375420284c9115a27cc7d08f17015e3a2474984251dc23bec062836f046611fc0738d9d007a152c0c7845880a30214083826302ea02bc081805104c205e405380f4818f12d47bf8ed91af63a2474984251dc23bec062836f046611fc07382e91ece031a08cc2970a39045e0ab819c820f0f3404385e501ea048c14240af8086204c32b877f16d213240178433115a27cc1e681e11192273448c856f131a262c14b888b02ae067428e824f155e05d43e783bf010e05c40c280f5015e0982032c02f00e610cc3288813152e1b3439983ed115a27cc78b8065020e3a240f088c9139a263c48c409d80a60272066cb6b16d210141168b6b16d2149204ec703013a0332085c8ad16d610143ed810b1246248415f82d116160b8c0cc410b96d6096c202843b04f2162c303410981220e3c0ee8536820f3b641f38e9f1af6076c0058d0b0202111c24a8441094612ac1798dd51efe2d747e68fa1152e1b341c0810f19ea168c2a880e31d2610947708efb018a12fc30d83cf037e183c119847f01ce054417481091ece130a073cb5d0b22342c6ff86f6807b00f415680e5050501ce0398b68819b103c2748174814b08cc77d80c5097e0dba042c165037206ba039c02f01ee01cc5b1852280e702145b18073010619442b5856d080a0af406086af014a05ac20481ef03e207b41b585fe814b01fc0ba4085810a08645b14085810a2d8c291408596c6021404182bd0d5d02165b18523068e062404185d316c60af4042843481370a9403b817881070c1c5ae4073814a0bac0838083005e16145b58b6300c60ad41e682bd056e01cc382870b0a0a0cf424c8517001901ce0178b63079a1b344098059056e13442c28b6b00e60bac085802f0efe16145b58b6300c60ad41e6881300b20af420282b709a2062432f834702e6196412d85d3010e0714066809b094a0c042b6856b0bca02540738165035206dc2e7829506e1033658f86cd1026043c0668a6f14a60524127857e80e715c418382290182026c2a781c508ea01cc19081a0821700bc2c28b6b16c60ad404e83470cb2135a083c30716b903360858422814b1dfc052400d8ad615b419b80cd013e0032066c17502aa14bc163400d810e003419f84f106b102960668b63005e1614052865f0239033622a86630a421b3401a81770a521b7c21440a5805e16145b58b6309921014052868304bd0296017858516d62d8c10c837f0316101426480cd05d6204c44d89f302e6041c1e68117123224445518a4f1052029415d8606814b1b34052847508460e6c57a8af704f214cc17f41178ca2004a083c02f0b0a2dac20288b90d8a19fc0bf85cb026102f66ea83f309f1023637f8650805f141c409802f0f16083c5b48b5d08aa2d94576808d057a148c05e852516d102f60838132811b2d94366802f15da1e2c22a881316c6023408386630512144c10a811909790236017878b1026083c0468b6515da1b3405e8a9708aa045c5b484c9080a030433182670a26163c14c823d061609e40b882a90a5e11dc21041338cc60a242898963097a14a408cc7bf082904567448b631d3e0f9c12040bd838a10543318214811b141c5ae802f017a25345b28115005e2da4107808d129a1b343c58455102608640c681730cc61c7c3df856100fe00041a340bd805e1e2c5b1815b08aa2534456865b0cc62d9454b871f03920bdc47181d9091e14a2046cb69005e000c3c5894d0bea2d941ce8a1d093100ce0bc828d023100be5b48b6b066e0d0c5b58337005e2da45b584050a96068a017cb6b066e2da45b5820f060e2d7401782bd0a461492017cdff16d22dac1838d0b0906153c29f844708821adc1078b5d017a3c5c2b5856d1f9a3bb45b18e8908ce3d9c0198ed9060a09dc17984b30c2e00bc5b58b691e2e3d9c2a780bd1bfe0c1c68584831b1a14fc22384410d6e3a2423380331db20bcc77683050966185c5ae827716c62d9454b820f0b2215ac2b68dd50a963f341ec805907ba0ea423988ad02aa095c18f89270a1233d42cc86e31d2612e477c8f0f0c3612c46bd86f7026607ac3078fa10b3d00be74f83e70b52082c77c8f0f0c3612c4297808d005e3a4c21281eb0c1e3e842cf402f9b1a00bc6bd86d682ab13240c4816b0a7900ce5b18b65152e1b347b380bd1bfe2da41838d0b090614fc22384410d6e3a24233820f16ba164478b88131f9a018c16e89d715f621dc74f8f7f059e0b4c45685a919ea16dc0aa85990dd21b8c3088e930b4a3e8401942458a521052110ccf500a904761e68b6b066e2d7415e8bdd0a5e075c09a807f0742024417c81750a4e05341b6837704c2047406041b596ba164468584068227278413c8534811b2d8c45683371b3a05440a182ad08e606d4210891f011a1224089403387ce109477686fd095a00cc77c861b096e0c9a10acb65152e1c24385858e841f)) (q (ReplayFast.packedGroup 6 0x2be77c84b68017002c24d40a980161252053c493092902967e584e081433f2c246409d9f96094204dcfcd09c1025e7e6848c812b3f34128409382622da2043c3fd16d1005600b8014810b19445b0408382da059a039c9590791019e06c80df0661019616c8b6a80b7153c5b04051839a0532018c031062d011e06b80da807b0c6c0714031844a0fa2017c2f3096900b641482448027151c12181de801b196401780f700e600bc00680310d8a1262006cb69007a003404e8082801b2da401e80730d9a004c38480830932000454b805b00e6204c36680d3005e004c3848b69008e1dfc028849910d20004331832f01820cac0c6803d010601642688a970e2e021400684d1031a02142b5856d0e120164202877704da06b415e82b702d6029417a8096801b00b42688063005e27cc384833d0b920af415b809705de0032016c41d005a0e2c145816102e204e40d684cd03820e4a02dc31d0086026c292405180261ff2023c07310261b34069802f00261c2419e8b69007a1414160877f007a01cc40986cd01a600bc0668663162e1c7a016ca9704da10741c5816102e204e434984cd0ab2052a009cb69007a020c40980730d9a0e0432f80c10cae0164202802d002615b42b58229038a02a4053402d805e01cc456866316d200f40418813152e1b34399804301361dfc060865f021e195c1c08059080a018c26880d304d6011c2b6856b045207640e28831015214ac04a805111162244127817700b6274c27f80650ab200b407840658d9a043c12780650d9a043c127861f068a26240a4876d0aed01963e781710591016e14b852b04b615b44f98405139a18944c6898b04f21f3c2c581710c8605d40d884eb0a82021c0e181bd0141014641888ad0cc627cc409877f0182197c3668657070209ac028805b137a019a02dc3ed115a27cc4098a970d9a1ccc021810f0cae0e045b489cd00b620c454b826b123e0e2c15f806502e20b22032c6cd0efe204c57a87af16161f3c09089850292066202dc1c516d2025419d8831115a27cc5b48a97123a045c5578281087609e4439858b049e024c0b882c880a322b433189f310261b3432b83810efe034c135833d00ce18ca023c81300ca20c4028807310261b340178a9716d200f40318405045a020c02c8065038a14ac12d83ed07021ccc0218047015e13fc02d40af805e020c02c81c50a56096c03983ed080a2a5c31282790b16181a028c03d16d210141168073005e0fb445689f310262a5c366873300860e0404180d3015e2da401e8063080a08b40c0825b005e01cc45683ed13e6204c54b86cd0e66010c3bf810f0702020c268826b03b2011c028891d123e23041c582bf139a042c58581490b12066436889850f9d02be19e856700b5029e2a5834f0cd1029612d88ad0cc627cc19e81770ace18cc0008175010e03d4130802d09d618ba050c59706b1026e02c818b05861002049c77f0d9a204c3158a290f5e1abc04983c90ab2048204ac405079a0adc15a8175010e179407a80950252049c016831304e20dec181406793a60e2448e8157022e15745bb8aaf15ea2c2c14087af046a024a032c77f0829016e3bf8813082a04240e28189078901465b4840500a2096c2028a97025e09e42c5860680a313fc084404796d210140fa83cd05de119201ecb6900e6204c36680d3152e00bc4f988ad0cc6011c01e82b903d21c142c182b10b6e195c141874301ca1324202891100ce0a5c0bb827d03c900f601780730cc6204c36680d3007a1484050404796d61e2c0cd403d8cbe01cc40986cd152e00bc4f988ad16d21014264803d04fa0a5c028816f0a9a116416f80d316ba08fc023818d0e121214108809b054a0cf402d8183061a18cc48c828311821dbc09c82c4808f00f45b48b5d005e01cc40986cd152e27cc4568405099209f414b805102de0b7c32b814f061a204c54b86cd0e66195c4f988ad00a2034c135877f03b210544188065057e22f457a8402807b197c041859100e600bc1f68fcd1af6076c3288cf5044a111c2208dd51b1a002c24a84331db227cc1f38e9f1f42204c36680d3152e3c5c68583e9017a092425582f3007a1c2419e86331bfe1b8c07180a500e6204c3668a97005e27cc4568663007a14a4448805116d210cc76c8d7b03b6194467a8225088e110404185911a160fa405e80d30e120cf46ff86e301c61ff4319818d1d3e0f9c0058495049212ac17983ed1f9a1dfc6ea84c904d63c5c38b8085008e058c0ae8b1d02960514141817b040a00142eb85db077e0f043bd8209038205840bc87df0321011e6c688ad13e63e8403289231186011c06340a59b3e0c7407388cf1d2a0b541398ee30149019648c891b040a138c08b4051924a03ac48c403d805e01cc2198ed91d3e0f9c6bd81db0ca233d411284470882002c24a80830b22342c1f480bd049212ac17983ed1f9a1dfc6ea8d8d115a27cc7d088130d9a034c54b826b1e2e195c08785a301c608a40ec883101fa031c0f089cd067a06045b480831e2e01cc7d0802f0866194467a8d8d1baa0fb47e68ed91d3e0f9c6bd81db044a111c220800b092a164468583e9017a092425582f310262a5c366810f0b46038c11488310cae09ac3bf81d901fa031c15e83cd038a1ccc02180c1080a132412d8051005e01cc2198b6901063c5c7d0865119ea) (ReplayFast.packedGroup 6 0xfac6bd85c5082a203c40d83fb0476198c06084f5000e3bb47bf8b0516ca3d9c06a851304ca1ad4150862902ee0fdc1be8ed9000217441c6808304f201540658365038e0bc46ea8e8b0d5212e423c808681070d5c1fc84ff0b922d8c1a588690105021e0b0806d830a08c40a481e280ab2d8c17b8a970a2900ce5b0882d18261124685860319ea2c540848b5d0b2203646ff8483088e016c6e084a909a61adc01883eb0cc613d40038b171dda3dfc2ac801d075e164c19d8f1716ca3d9c28982650d6a0fdc76c838d0c2e1364052813f013a066c340861b02c212e4744827107f100b6071855b0c360784340861309ba3bd40528117027e0b9404e82e90335001e0038ac7182600b45af8b610e0a20b431484150db6155439181f2805b04240038b69000622e43648b5d00fe1bb40494007800e197c5b0400796d2000c084800716ba01fc5b1802d16c22da4084800716ba2d8c5638c1309ea194430287050476198c5b2814f000202440658524805b2d7c10c8523068d001e0608b6116ca2da42028003152e04246098091078e05cc5ae80070c0a194406a823b101e206c24c82f7000221a435780cb0a29001e6098b61158e2d945b48109080a000c1e3817316ba0cdc54b8ac916222c142ac8b5f00be001c27f856713de198c019887702b607241a6808305ee0e6432a802c80672c5c776803307ce2c5408480e71b82304c5b08ac716ca2da42028003078e05cc6858483021a363429f86ef1bfe05b41828e9f0d6e2d745af805f1d1216a40c6853b1baa14e456480070ca233d402a81c30afa0e1c0b08f170c3609540da83d10b3a13fc06f827706fa0cdc7bf85591db21a840f4860909ba01b448f821708f2055c0c3406d828209e443482c709320c2c0b8866d0bfe0dcc21f4007962a042458b8ac716ca2da42028003078e304c0b98b5d00be037c2ca827715920df419b8abd0ab2001c232811316ba04240488337080a119407c835d04f20e8c10180eb04c2056405b80f1047208dc01c846d0401001e29889d716c2056c43b8a9702122c445828c1301d20724041804312420bdc0d9865501e220a420a812b000d017e15e85230d5d00ce5b48b61162a0424609817316ba01fc01980d1010e0f740fd829500b20c4402f855900060bf4202864f0a0a02e40bc8091005201340e28267018101365b08415047617c2019cb69000610140198105078d00ce58a855902e62d745b48003021201fc019806d058606e2019c559162a2c5c5828b1100be2d84609817316ba07ec5af860510361c1441680c116d200cc5b184c1080a000c21381f30e4e0b5c4e9892107e900ce5af84c1052a1014327870507ba0cdc0848033009a0d9a073c0e700b62d7a02fc337162e0a542ac805f07ba05cc5ae41878332061c0ec818e801b00345b041f596b619445b041a984161a840d441f19ece2d9474f80e30ab6186c2be86a11dea184c05e810b013607c409f41ad8326082c1ed8185035306b40a281f4807b00f4344820a80e306740d48070840b2d84006865916bd07d630b861b09b21a0404d81f483c713640f1418f831e0a8c09f41e3814a1a040f1813e83eb066c038c095027d01365af804106320134092807105f609320f8c0950336061c1a98f7f0ac507be2db86f483db27cc45689d71286273208fc09906c2047a0f5c5b70b0107a677683050d39001e38b800680bb2d8c1f38ed90d4601720f2c3051dda0e1c0b0861b04aa1a840f241899d3e074c0c441e59dea184c0f041dd8332137405081dd027d078630484dd014a078409f41e3833602720f0c09d03bf061c7b3856283bb02740d281d99ece034a0e1c67909ee06da0e0c61b0d02066a0dfc591021106e620783c6836f0e0c10e850b08c5062674f8189031a1be42be41839d3e1a940c1418587b6166a057c18507e202ba08bce9f022d060e1c386f9030505ee0bd86f902fd06b6182818483533e540d2414f8b4e053a0d3c337088503fe07f82e51d2a083206fc2430aa6037a050cf9b0141025e7cd8096830f3e6c0c341a59f360f920d0cf99014106767cc809683373e640c341999ee63e120c9ce950921026e7d0809a814b3e84052418f9f42121a057c4af015d063637e84b2831312bc2594185895e12d20c1c213099505fe1098ee282f71ac477141738cbe2d820b7c64516b905b635b84a901ad053e0a7817682d70f7402c82b704b1059e5af816500ee0aa20b1ce930b4101b6161806d07f9058677683050ab501b6036822e82bb10ac685415785aa0556776832c829f1b6c184414d96d6105c61783fe82970b345b541499dda0c140d24145860a1b2a097c3b1025d04e610b8226826737046bd8dd5087a13f41e5413182ee169c36d8160806337046bd82251b9200c410d8679076237042a28679025f15d40c9408f866e023c1d4835a824313145ad411d8e02150c10f41198a46149208bc1a71dc1031e7b980c6821f3a7c0f182268217031426e83531efd04265ad84c4820f040421c822482070c8c21c86d681fb2d746858591006103ae0b284770551039e0068b6081cb35ec11240df87be135202eced90c2601747808f03076612041de854905a9036e0e28414801b00345b240d99af6040205ecf710179035e74f84ab0df2119a069c4e71f2d033617684da818f0bb47c540c58962136a05ec4b11f15))) (q (q (ReplayFast.packedGroup 6 0x136405040b38a72070a050c1c10135025e066819b013500e65ad80bf0071024e00880170125000e00180970141029600180b30341026e001809b0149036611d867101e50356382814e81a3171c0704003800604fa04ecb5f001a0eea04acb5f001a37040fc4003813a000c04a4027804e2daa037c06f16d5001e0038b6a80e3000c03840cf800607c205dc003035102e600181ac812f000c04b409b8006026a059c003033902c600181a680cb000c03240ad8006147a046c0030535022e24b8b6a810f03545b540838bc22daa034c0030889017600181a28093258c5b5401392ca2daa005c94d16d5000e5b4800316ba05ca004c08b06b9000e004800300b213441ee800b02422d8403f806302e60d1c29780130092000c0048b6101a204b2024c5d302ea0ff4311804902f202cc210400b80062d84000800b16c204b2005cb65059205c4185849880070304004810900fe000c1a38293015a062c1b4854b066e14bc13486c917622d84005812c804b10b422e400b8ae601a40ca81970279000e202854b00060a4c0008b610f26198c24c85290cda192c5b240039bfe02e46ea808319ea0f840058109001200340568003080a0f1c02f8e8904463a7c5b183e7095622b40e68dc1021a3c5c2c883051db22d842e980bb07a60f44153865f1dda09dc685838d010e036420986b7022a058430d8255004a023402e4025815a3b646ff80b91baa020c67a83e100160424004800d000610141e3805f1d12088c74f8b6307ce12ac18288ad01760f4c1538eed071a3704086859116c2197c68580d908261adc08a81611e2e186c12a81cd0ba60f4413b80870a4a024419b852f04c201742768043004902360048165080a042400680910a5e10b406d85fe80bb342c5b183e71d12002405c8f170f263a7c0068dc11baa07540368d7b1bd23634096808d01fe0e447bf805d016102ee00480ad001a14940018405078e073408485d30992020c04883370a5e2d843c980f901120e94096803902ce0594036842d0bfd00e61308179007203d2056c94d16c21e4c0038b65015a2bac2ab8a1d093101565b18a97017500265b280cf16be03540038b610f2620b4382809100aa19440b9841500da2d7440780c1093217840008a1b0a4a2b740658adf0c522d8c54b848f10d2145447288e300120afa06dcb610259033e5ad865116c102ee2db82d28173000c20281cb078d02de10281f4816b197c5b040b18c1213740c340ad94361a6a051cd0b01b1027e13c835081332d8c1f38e9f1d123bb42d483050319024e12d84ba811702d4232408796ba367c6ce81bd0c1a050c0a8847304c2188c1ef808680ef2dac3c9807707de18da044c52f066e0d72043c08b16ba188c1d6809907ae02ec0f38b74810304dc187407d95562c7420c407780ee2daa03cc6ef02d901de00383d480eb2dac3c98007129a0532013c02709ea198c2898b6480df144c4b2814c80db08ec302402780da004c5af87050f26004c5af84f5040a024400380ad105a105411d85d1085a016c013811b05421b6c2c6829d03ee114c0af406d8ca22d6a013c501004d016e03a806f03ed004e006801316d1009e28785030af1003600681f480270204268817316ba01643c9809100b614bc00180c10ca204b40b28405002601b411d8239046e1814013850300f2021a013c40502ca14bc268829105b601f4044847108d60dac03b81ff0b2e03c401386ae80db10b4036857881032d6c328407980f202040ff4087835e06c41bf80da80b71e4c331866500b6052c3628b6480b7001c3c986630cca19440b98b5d00b2021c4ac894d0542125c6ea83dd16ca144c20d805b1d163a2415b83f905c20c7a02dc01f060a3bb476c8dc11a16120c08680d90dde02a426785390e020924233838d16ba050c06a8dff00b5021e0038793029a2d92036c4ef0a061742033c10d0dde10dc0588456804b2d8c01c82af04f6009420f4047835615d40dd4033952e24940f7402d9b821c04097811c800f2d9458b8047060a3b646ff8b15021200cc5af800d1b8236340fc80670dde1adc609817316ba16442548d0b1e2e001c7768f7f0ab201b41f3808319ea00c41f5838d010e00b467a8109001a16440518132805b038c0b0861b04aa00b47b3406d962e011c1828ed900662d7c58a8b69099237fc084800d1b8236340fc8b6100ce1bbc35b8c1302e62d742c884a91a163c5c0038eed1efe15645b18e8b00da119c7b3838d0c2e00b4328408796d213247bf819303ca1a941ed8e9f00da3a22041cb610ca100b66e08cf51af600c4016404796c2304c0038b65019e011c50e849880db042415e829507ba0e5c08f809f02d60594117406781ca14fc0ae8cf480b704245af800d1b8236340fc8d0b0a7e1bbc35b859119ea00c425c81611efe006c35a8d7b1ece11bc036400b801602a41f98dc1021901565b0881b0c0900ce5b0870516c220b40848c13082a112430180c104762d7440d880f0066022c0cf812308622d8c1158043115a0bdc0e88b6480672d84609882d082a203c40d844916ba08ec060860302122c140488033024a15ec02685e50456010c5b188ad05ee0b2c1fa834b0e5a172456280670bc100ce0198179089e2c540848091162e0c145b0882d18261124685860319ea2d742c880d91bfe120c223805b1b8212a426986b70062) (ReplayFast.packedGroup 6 0x24c3868b5d060d000e5b48f671e2e00bc1828eed1db237fc05b80651baa009404a8003099e10dc35b809d0492370467a80e50a7219e41f5838d0c2e14bc19b80fb00361ad400284731d1212e40b0861b018a00466ff8b6116d200946c68b5f016e3c5c6bd8173017a11bc04c81e8800737fc00280b7005e14bc19b80fb08e62d845b480651baa04240488ed91ece009404e8d8d16be2d946e08f1702f204ec0088043008235ec5b18e89152e076c45689e10446051c0338cf5123e1adc0778323042e119c01e84b90d52185c0b084790c3602640f4800302aa03c40b98d0a8023001405b802f0a5e0cdc07d8179065200246ff8b6900ca375408483051dda3b647b38025013a36346e08f17002a3a7c0108023002200240e6802f0a5e0cdc07d8109012200145b48025003a2d7a011c30716b900860eb8b631d1227841118cf509560f841c680670c2e1adc07780ce803b1c340308038802b00240178109012214bc19b835d07462da40128b5f09a2013c155801d00221044147801500d600840128b5f009e2da4268802f02120244297833706ba15ac2b680c3064a0c441ee8b5d060d0086034836d06220c9401d823903f900765b48009055600945af804f039e0424357834708022d740b9400996d214bc19b808d0a9500166ff8025013a00bc0198109066e02dc297835104e23a241118b630122002427f827916c22da40328dd5060a3bb45b28021003a1ad400280231db23d9c04a8b5f1b823c5c54b8055076e17cc67a843701ca1adc29c84670cf20e3425c861701ce186c06280bd03d2026423c81b5006b2d8432f403380662d8432f4033821200d4019803f005e0244685852f0896008400e86b51ece3c5c01780b71b82009404a8d8d0a7e12a437786b701ae3b646ea85391af61b5c0e18e9f03a601ec744857d017500d65ae802f012214bc5b4802516be2d9401a818b058600dc05f805716c6010c54b83370c5e027c169403f9efe2d845b4802516be2d7401a817d057a2d8c331803e806b00bc2978b690a4a0cdc134403380ca2da2017c02f009a2d72017c02f086604245b4802516be2d8c15e8118805f2d8401780350cc900be5b08b69004a2d7c7b38f1700b6018c74f80451bfe02dc6e080951b1a0134685853f0dde1adc0e9805d02122d742c8806d19ea04cc0c180790d4a00bc30b8d7b1baa2f747768b651efe0c14056816100be186c5b18e8901be1a044eb88ad07ce000c2b1810b00661394038804705d20ee2036cb610ca101760328b6880b7042402e859100b501765b08b5d0cbd016e5b08dff016e013468580310ca233d2026cb610cbd01165b484050a960cdc02e403596ca00d45b28663015500960128b5d16c2197a012c10916c22da4202802516c6024402280ac80072d9406380031efe0d4c04b40458a460132017c0af005d00a61108b5a804b2d8401480250e0a011402d8683105a105440c8b5b012601345ae865e80b72da420280ac809b1c1401286830d5e20b420a823b009900a62198028809b2064065403f807e2d92012cb69080a02b409080b716c600a421980910a5e2da4202804d13e622b42b389cd0cbe2d7432880c10d060c5403680d9024e04a419b80b10a9602240ac856b06ea0e9c2068024809b02dc6e08d7b03b604340548e8916c6013432f8d0b02021bbc251812116ba16444168dd50cc62d9454b870516d200a478b894312ae3b6404080730d06114418a806d1bfe016c04284f508ce03044e08499103633d409880d50d861b1421e81eb1efe0f9c03e81b30a2a21cc5128f670be63e4c05c40818cca15640148957009a20b43318b65067a03544c9808080b737fc6bd8d0b02020fec05b8dc1036e131437f404d80ca2da201fc6c5050d00ae30484dd03be026a014cb61018200ac32f8b5d07ba19445b484c7052a152c2028109016e14bc0488337015a09dc34182ab00da009413084a1005213b2012c05b004900ae5b484051ece042477680b71b823c5c6ff84c519ea0f8408680b5016e37042628cf507c20434382802b1efe37fc5b48405105a3d9c0848b650cbe028c37780790d6e01340608b69080a042404880ad079a148c18a8275007e1492026cb63152e275c45682470222010c06880a10c7602440568683009902d676c8305015a030432f80b516ba342c0518b631d121644377807907ce1adc1c686170062033a068c10916ba164468580b7006100ae6ff8b69080a3d9c0848eed16ca02dc6e08f170d8a0344262866319ea030432f866509320f8405180eb0002043437780791db21adc0488305015a14941c68683016a185c0368b631d1200ac1f3847d019d03c66e082ad0271026674483db030a05fc76c806305a900f6744840b01323b6401e802e81332d8c5b480630866026205cc479017103be6bd8225064603bc00683f316be19e41fd851881df3704059400389ba000a075c0350a420352068caa701a102d607581d7057a2d7405a40eb83ae00fc04883cd16c21a0c5af865100da03ba074c0430b7210c2073ceed0916156a070c1250565037e16a817b03d1028674f81d31e2e2d8c74483e703da028205ecf67017a066c05240db96c21942050c163014100be76c8305005d02ce6bd8225064602ca069cdff0cf101de0038076819b2c7c2b240038332000c7b380d30349028604c81610c2e)) (q (ReplayFast.packedGroup 5 0x198a004c9f30cfe273427f849d0a2e1262000c009004a2d845b4833716ca001436280030a5e2d7c1d58379011a07344f9889b019a00045b28b61000a1b14001889b06a900065b1800f02ee000438680db16b5003e5b0866480132d741834005860e2d74002801f00322d940078b63152e00bc084809116d2101429780c1066e108413d8191015a09e424481d501d20b4a002c00516ba0c1a002c00508e62da40128b5f002a006c02886b51af600446ea800919ea005a004cf7f1ece3c5c5b08009016e370401280951b1a076c22b86ef0e0237fc33c8b5f001e0274744822308ce00f430b84d9005e3b6425c8b6906461aa423c8099028a186c340819b0149005600a8b610ca100561838d7b1a163d9c78b8b61001202dc6e08025012a363467a80e50dde1c045b48b5f1bfe19e4007809d1d12088c233803d0c2e00bc76c84b9000a05e402580151baa06fc2398f7f08de02640a2861b044e0f8c015401196d2009400840178ca22d8200acb69004a2d7c26481690023014c288400f805e04245b08b69004a2d7c049865f16ba0af4292400980122d845b48405000a113c08480e10122085c6f4852f004a2d7c5b28337015a07540b98b5d00be09bc5b18873123e22b40a0814709fe03b2004c10916ca2a5c5b18b61000a113c04885e480072d840018b5d0cbd000e0018b690a5e02c2001c109005e000c1e68b6309fe14bc5b48b6517ba002400781910752023c13c8a970a9602b419a81d5076e0b4c021847a801f0024084807f00060f345b18091066e14bc5b4802516be2d9454b854b115a003c02c83dd07fa0f6414a831f06920324493818b0802010c0a3400f805e042400183cd16d200946ff800508e62d8c5b28a97016e05cc0328dd51b823634685853f0a72003c7b38f17060a3bb476c809d1d12088c24180670d6e119c1c6861707ce033a007c0251b1a342c29f8b65016e370433c81b704de00a2004cb69001e005c2924003801200bc0128b6916be000c0848093057a1492004cb5d060d000e0128d8d005e2da405b80651baa3704002800919ea0f840338dff0d6e3b6478b8e89003a12e40b0861b16c62d9454b80b7021200547b38f17005e0c147768ed91b82009404a8d8d001233d40728dff09522da40328dd5000a0f8403386b71d12119c1c6861700060244297833706ba0e8c2e1827901f611cc058856b0ada05cc01482d3036e010c1c7823706660314008401d96d202dc0328dd51b8200946c6800919ea37fc059401596ba0c1a004cb610ca1000e017810916c22da40128b5f0012073400189e116c6024c386816e800700940178b69001207340848b5f0006) (q (ReplayFast.packedGroup 4 0x65b2800102e62d72000c10900022d8c1f380171dda00941828e89001a37046bd81db021a029c08386ef0946000c6c68103000a001c00e865119ea197c07e802d08ce1644685800f0816063400986c51efe3c5c76c801f0afa0f6c6ff8e9f003204ca007cdff0061000e0028007003a0054332800e8003042400d8b65002e2da4012802b1efe0c141e6800d01223bb476c8005000e0074001800b00123d9c6ea8dc10ca2197c33285e51e2e33d45ae8d0b002203542278d7b0b8a03f42c880011b1a025404e8437005a034c1d4827b04920fac0148473004e37fc30b846101c6043c08b816102aa0f8c0a48020805700140038b65003a1b140094029871a06240318ed8803700140848b690cbe2d7415e801b0212197c5ae8b690676004c0a981810b55006e5b2801b0039000e08483cd0676000c09a4021818e0082000c00100ed009e0008026804b000403a4023800201ba003c001000d008600081dc803f00040f2401d8002053200dc001000d0066000808a802f000407b40158002021a009c0010105004600080dc801f0004103400b80020122004c00100250016000829e8007002c000c00116d202dc6e080651baa14e429f8d0b00690006001800116c2255c5b280050d8a1262000c02f066e2d945b080050d8a000c000800916c2) (ReplayFast.packedGroup 0 0x2d840008b5f000a2d94003801d00160024332802301a9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000800800000802000080000000000009004a000000420100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000800800000802000080000000000009004a000000420100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000800800000802000080000000000009004a000000420100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 58, 85, 87, 90, 100, 103, 155, 173, 183, 207, 219, 234, 250] 0x40004000800800000802000080000000000009004a000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
