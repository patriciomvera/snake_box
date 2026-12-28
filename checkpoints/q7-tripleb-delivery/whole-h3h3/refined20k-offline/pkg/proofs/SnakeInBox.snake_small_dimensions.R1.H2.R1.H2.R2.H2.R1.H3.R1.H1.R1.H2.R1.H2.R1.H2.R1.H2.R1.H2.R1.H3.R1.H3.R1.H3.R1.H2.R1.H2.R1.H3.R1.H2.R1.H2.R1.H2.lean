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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1202272cb170f95138e152878d0d821af2270c16f08a1137e5788ad489bb2d7c36e874e89b70ea41d2829c88f71c0c23d44d983562d7a266cae9153a2ce225dc00915462c3459f449d922a307448c449b95e22bcc1ac44939442288c14d4491924a247c14f448796262daa242cb630b6e249446b448387e6147a240c2bb053111ee36e8a230d791136091812505391126289844786860d0414c4441867e0cf414c443d86260c6414e443ba0124062172c2e51c9910061728e4a87ff0b9472443ef85ca391a1f6c2e51c8904360868d6a87d704346b443e9821a359a1f3c10d1ac90f960868d62838b07146ae43db838a356a1ecc1c51ab10f2e0e28d56879307146aa42b9857235021e2c2b91a7d0f0615c8d3c87730ae469d43af857234e21c8c2ed19b10e3e1768cd687170bb466a438785da334a1bcc1a5196d0b7616e8ca686e30b7465242e385c63262183c2e3192d0b2e6448307059631ea1b4c30718ed0d3e5aa888086972d64373434796aa18521a2cb590ba90cc65ae80a3065f0f7408a432d856e12aa185cb5f0eb22fbc3ab43098eba1b1c39c42f382322d72172ce410002390a16bc7d70fb21f6c3ee829f127a24fc5bb42d5834e2d7a166cb5d022a00d408d42c9810e01fa163cb6305f2018418042bf995e024c65842b99a6a0a9469b41c59aa2354c0b8c6e316be05c2086cd5f05523582080cd090202342a005c00b1a36342468581c500160b4c1768d1b021a332466c8ceb001634746808cf4838b33745d2410d9a16342465f8b9d1981002e184810d05da336c1698ccd05ca32f416e8cad038a0afc16382c9059a0ae40059017202a30f2005c00b18950ae615c8c58859b0b5463142c9859a31c2163c2c919010afe15f8c90838b0b5c64f410d85da0b4c0d282dd05c633bc6788cdd19b233246658cbf198232e46538c99021a0b2c1638c7918f631d463481c518cd04366448c83190a043417943099a0a33d2183c30718ca0a846334307858e31a2179c68516b90bb666782a719a10b4e0d282e51975069617682f305a60b2c1638c8b191a321463c8c7b18ea31a40d28c6685e70b8c64d42ed85ba32a2172c2e505c60b5c64e42e585ba32aa171cc930006325216ecca10546328a16bc2bf05a6323a15fc2c9057e31fa164c2cd059231ba166c2d5059a318216ac2d505ae40548098c3a85af002c62442d58572315a169c2bf059631f215fc2c9057e31b2164c2cd0592317a166c2cd05a6404c8088c3885a7002c62342cd85723152165c2bf058e31aa15fc2c9057e3172164c2c9059640448078c368597002c62242c98572314a163c2bf18b60b1c164900d201630ca164c00b18810b1e15c8c4e857f0afc163900f201a30d2163c00b18850afe62882b996ae3132005cb53187d00260048be500150ac60048be300150abe0048be100150ab60048bdf00150aae0048bd70015001e0048bbd001500160028b87000d0aa60028b85000d0a9e0028b83000d000e0028b81000d00060008b7f00050a960008b7d00050a8e0008b7b00050a860008b7900050a7e5ac8b5516e50a765ab8b5316e10a6e5aa8b5916dd0a665a98b5716d90a0e0058b4f00110a060058b47001109fe0058b45001109e60058b430011098e0058b4100110986596800a84bf2ca4005425d956e002a12dc8a1000d096642c800284af2154001425590a6000a129c8510005094637f8006849f1bf4003424d8df6001a125c6f7000d09263788006848f1bbc00342358dda001a119c6bb0005085635b800284231ad4001420f8d66000a103c641000d081631c800683eb18d400341ed8c62001a0f5c5ed000d07a62f5800683cf179c00341df8bc6001a0e2c5a3000506962d080028347001c2cf80048343001c2ce8004833f001c2cc8004833b001c2ca80048337000c2c980008333000c2c880008327000c2c78000830b000c2c680008307000c2c580008303000c2c4800082ff00242c3800a82fb00242c2800a82f7160400441798afe00220bbc57d001105d62bc800882e715dc00441638aea00220aec5670011056e2b2800882b3158c004414b8ac200220a4c55b0011051e2728008828b0fa4004414387ce002209bc2b1000904d6157800482630ab4002412d85560012090c2a9000904461538004821f0a9400240fd85460012075c29f0009039e130800081c7096c00040e184b2000206cc2530011035e128800881a3093c00440cf849a0022064c24b0011031e0c28004818b060c00240b98302001205bc17f000902d60be8004816705ec00240b182f20012057c177000902b60ba8004815705cc00240a982960002053c147000102860a2800080fb050c000407b8172001203cc0b7000901de059800480eb02b4002407381560012037c0a9000901b6053800480d701e4000406980e60002033c06f00090196036800480c701ac002406180d2001202fc067000901760328004807b018c002403b80c2001201ac05f000900ce02e8004806300d4000402f80660002016c02f000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x6a60d48b5e80e3000c03844a989522da2251c4a316d1129e2538b68894b12945b4467b854a1af2180c30116c50bfe17f8b62895712ac5b4467991a62d8a33bc2b1167119d646b8b628ce72b645b5467180122cfa32bcad316d518f64038b608b7b2b6c5b5458395ae2daa28acad516d5045e08b8b5c822b04545ae446f8a2a2daa234c0090b050f06234846f16e9010e02185bd16c50b8e1e0863d1a5234ac6908d1f19ea2d6c0958b5d1a12343c67c82e319ba198231ec63d1a12195c5ad8cf519f20b8c66e80c08b9f3c042e78f028cdf0b0416182988cdb2dac58a87930c1d19ae5af818902d20b52334cb5d047e014c08a465d9b3a1d946cf43fd87fa0a620d9c067007a06ca08dc11b16b9196e4d889b516ed18ee31d8c868c7b18f4689457f8afe3f7232cc57f1fb5195e31e8d14857f0afc659461b8c36330a32ac8d516c5194e0fe8bab04010c6e759831b1d69193e6f487df1bd5193678089a31e05192e54b88da8c93389c1228e248c8f37dc6f48bbb1bd5191675989271d69190e5ad80ef174203b2320c29508b517460b7845885fb2d8c1808b8905f9016e02d85d116b918fe5b484090c27132425046098922184c14f41af835e2d7a2c9caf304ee10b2250c4a9179612821c7c2770a7610b21c5c27308c610c21bccb5b01ee2e24079424596c20de4122883916bd0de641e8b5c85db164c5b542d396be1b842f742b982ae07fa0e2c3f9096a10b20d2c4d70c1104364a7894b053504065ae82f31736047a07dc3a707462dd2061ceb3064e3ad2005c63f0c8204340e282dd1a9e0ae41c783790016069416982ed1a62347c6998cdd19ea03ec66e8d1f195e030c5ad40fb996e332c0808cdd1a42347c65f8cc101f619fc5ae410199b2331c66b8ced1a02040468b437986f2339c1c5438f99ea0e3c6808d19001634ca320c6251af118fe6bd8d88878b18946bb42dd878a18fc31e8d1905ba0e3c681463f9a5e18f46898d091a1634b46908ba91a3d18f616e838b99fa33d2171c2cb19c50b76165837919d10b2e1c5863d0c7e0b74171863b059518fe15f8cb48c7b186c662463b8c762d7464185d1190918ee641805b190918e671980071c6918de73680051cdd18d673d88b91cf918ce3198b5d1e7a0f8479d46339e76281479e46319f5a12dc7d746299ff20ac47fd4391a0020024801438f86f233b41c8861b05a633221bcc38f0c520afc1bc46298c36331a312cd6d16c21c346b746239cc20a5c72f462187e213b230ec6e1105a1f4a118cde9046237aa30dccbf014a3302291cead1d823b0c272ceb31d6a3a9c5e78e9e83571b844168522834f2dac56c8adb12c61392056cb5f034e02b40d54619854e0a7230ac28f05820992309c87111b518463ed87d9092111b67c8846d1f250cce19983290539183e5b58ad3184e2b62036c06d00e607ea306c07b00ee07ea196cb69098e0cb228cc51916d5182e1ca80fd0735182614a84508c0f1c345b041c7838e072414c460596c60c041638435085a04d405b829c896312c425c8b748a6f113414e804101f1086e29b821b03f9180e11d80f28c03072403f405b8ba6016c5af45ff88c6119414e44118826104414c45fd9276250414f42fb887a0bea2fdc219053917e640e8b5b079a17de04880ee8beb2a9c2f745f39f2229cc7c945f1936626dc14f41ff83f62e440ff44b7896e2da2162c2c5094d17be3a78b5e8bdb2da42548bcd094517ae14684630bd3116c5d684548b1b0cdc2c645e793de27e45bb457d8a9e15f22f2c11f053e001422645e38ee61de45bb452192ca148201cc03916b517663c8878f0bab22c414d45c3898e170a2e7c9af13520a7a2e5c86b0a760d622e4c7eb16ed17166d18db6843b37a410e8dea8b870a54188411d823a2d722e0c89b154e15722cac3f30b2909665b48405099216ba12acb6304aa096446945bf8db61f2a2ddcb5f03622eb426c458f846a163c3e945b98e1216d636186bc8b672da42508bdb094916465b484c70b2116be2508b688b5b3f041568fc28b570fe428e45a99e020eac78145a7823e2d722d2c83f10860bca28bc3370a2d168e5828b110ac904665ae8b9902310296052862916b9168676b8ee88b3f3d241558f4a8b333f8c2cc459d97a6146a2cdc88d053d091e1238fec8b33091c7f5459794da29ac5bb45958a5614722c9c51d176e144a2c8c3f10941163e126824b0e61163629585168ae32c7c2b8458b86ba2f0c1af458996be134426c45878ebe1d8c5bb4581855a16022c2cf9108ce3e4a2c0c4af08be12f4274457f9fae14f47ec457d8396147a2bccb6311a6307c468457793562dda123cfe7055e3fa211ac235048e1cc22bac79d0f360a6a2b9c49315a515c637087ca8ad32d8c4918a9111a9097e2b487cb04be2c445bb44e58f321e5c14d420b82e2082c272456f915a14e20d8c1b116bd15a63ea8c130f99159e3a78c070ea11596490892316ed158e3998c070e61158644889108abf10c45e18432836705bc26481b28abb244c60f89108ab714e45b54555953e13da2a8c4571792116229cc95913e62732298c71f0e520c2a293c793100d148e3c98b150f9514864b1829a89ff1e4c5b544fb855e15a2272c79309c913e628b8b6a89ef0fc425344f5853e1244445891889db10b421a80b708c60a72273cb5f02de132416a4481857a) (ReplayFast.packedGroup 6 0x223448d409381260d1a3d8ca15142e0a6a3d6c8690d1918263048b628f1b28543c6453d8a7a14ac2c1405f80be018c07a47a7836a06ec26d47a594de29c414f47a190d21a7a3cfc52f0f3314f428a478d90da1a7a3c4c4a3176212aa1fec3fb07f91e1613586888f070a4c34445958b2a2daa3c0cb6b0a5e073c28c477d83a6074414c477984de1a223bac40f081a0a623b9c09106b11dc601f818b006d17de5ad8043079e17da3acca1b143a0a6a3abc5650fc212423aaca1b11221a321e7c3cf13c62d8a13dc27b10f22d8a3a9c5a91e1d1d465b087050e9f204c31e454596c21992266c4610a8a116a158c9df05622094266473f96b603dc5c980f08e7b12d415b84a682db155c0b684508e6b023407943ef9eba3cc41f746eb9e0e3c6a374cedd1ded1aee76e8ef08d733ae476746b786e23a8a35ace8f1d4518e67478ea88c6b18e431a46b39bde3812358cdef1c151abe3128dd88d5b37146ec46ab9b8a377a1f2c3e51b6d1aa66bf8d96875f0ebc6c846a79afe3642352c6330d763e0a319c6330d4a1ae47af46338c663dba352c6a507de1adc79946a58c921ad478e46498c6e1acc78446378c461ac477946238c461abc76f462387da1ab476843ed8796192475d43cb86e218dc75243718c460dc41e583ed1cad188e3118e9086e31a941b886ab1c391a9635186a91c0d1a8e35086a71be11a8631286a51bb5189631286a31b8d18961f286a11b710f9616486251b490b261d783e51b250a8e151801308820b221d7c3c9075e36022aac55516d116e61528a1d0f3616e2105c0a5048a082a318c8450dd5178642285e08bbf281c2ef45dd95621772314cb250dd1185e59888828b5b2cc43be43079662185a165c2cb1a1e0c1c3188d2687930b2c1e486291a2115fe2d6857e8d8b1b142bf46cb8b5a1b2a397c6c50d951ca67c78f9e8e433e347cf471f9f1e3e7238ccf8d1f391c567b28f7a8e1b3d947bc47019e4e100237fceff1e291bf677e8f148df73bfc78946f99dfa3c4a37bced71dd51bd67578ec48de73ac476246f19d5e3b1a377ceb11d8d1bb61f48e9a85cb384417246e79c260b92372cde71bf51b8e6f28dfa8daf379c6fe43eb9b7e3742005c00b1b5d0b2e1f582cb19c90fae6708cfa87233fc41c843db9fde0e421e2cff11fe90da67f78ff485bb0b746cc400b85ba002c6cd42e386d2360a16ec6d7078a0fac1ed82e305ba353236bc3691b0d1b3e1b48d8487233fcc1c842479fca091a2bfcfd50afd1b2e7e9857e8cb33f4432c46c99f9e19622d6cfab0b591b167d485ac8c773e9c31d46bd9f4a18ea30dcfa30c351aee7b586338d723d6a200cf3908010ffe79b83fe8b3f3cd42cf86331e85167e2cf8f508d731adc35c8f2f0c663cfa35cc59f1e991ade78c86b59e0a1ace77786b19db61abe76686ad9d6e192675086378c463a321f4ce5d07d10f9e72d83e687b339641ec46359caa0f2a311c3ed0c6a18dc72986231cc518de31b8e708c6b18d473f42e59c460b921dcce2107710e1e70f83868c73386c1b843ed8d560fb431c8e190c9238a231cc6391c6d1aae70186a99bda1a9e6eb86a59b861a8e6da86a19b4218966c783e5875e35f21e4cd25060d0ebe318862507ca0f246a38d23075d18963128d708c633434314cce119ed0afe63a82be887731cc15f439188760e443148ffe87230e44803443b887618c43148ffc8c630e4480245ad8b5a3efc3188fb48b5b16b47e4463b8c763ef43188fb28c7716b47e3461b8c363eec3188fb08c3716b47e24401880218cc7a344018b3e3d521ffc3ff0c663d121ffc59f1ea50fbe1f786331e810fbe2cf8f4e87d30fa41f786231cd50fbe31b8e7887d318d474343e787ce0fa43118e6887d318dc73b43e78c6a3a121ecc3d907ce188c73343e78c6e39d21ecc6351d050f2e1e583d90c4639921ecc6371ce50f2e31a8e8085cb0b941e586491c610f2e31c8e3e877310041dc86491c5d0ee631c8e3c870f0ffc1c386491c590e1e31c8e3a86e30fbc1b886491c550dc631c8e3886d30da41f482e31a960f621b4c6251ae90c1e18383e707960ee46a443078c4a35ca15fc3870c360afc1b8830706d218ea313c04316b518067db84cb1f71179650e86c50f1a19ea1f0ca0507c22d72224c62716ba029430f85e482d32dac2a58448813b0a8c04e8600829b0a940c4816902991a7e00088b51126217a03fc2a3010a01fa34ecaed15e609dc21a46418a96190230ac0010c291a6e15180bd013a01fa2fac65f16c1164e57685928ba7014c5af85d30be916ae5b5852b0b5516362c68b6a8b6b0a942da4265800209b41fa82648d332dac5768a1b15a911ee152847a894312845b4469787362f241ce411f96ba018c01d811e80df01bc03c83988d2b0e7c5cd83988d272ff44e641198232047205dc2a701751a463a98b5e8a37146c5b545138a262daa28ec51d16d5001e003884e8d1f1d5c5af468d8002217a345c2ad15750abe1578b2e8af70ac42bd40f381e62d6a25dc9f909750d2e0b8834a8d130004132462b814a2d6431542ab85562842342c8db16c51a0e46c8b628d030a940a6467f85521c0233ec2a300fd03b60768b5a81ef03dc5ad40ef81de2d6a078c0f116b503d607a8b5a85f30be45b14037854200da0d6c1ad16bd0bde17b8b628567001415941878552061a274c2ad09d1))) (q (ReplayFast.packedGroup 6 0x2d7447c89690166034426d803b020125a64b480c9019e08f44b681fc92d32d840d781010e0a18f440e814f12d21cfa4b6c92916bd25a601984da92cf25543d38961905a2d7a4aac245105a06ba4a7c0a5023904f603e894f16c21e2c49884db16c21e2c5ad813d095d253e0fd81f901ae252625780fa928b0f3c4eb8358928322c4346493f8cce017a494c92916c124c65b0815f1261058626d8160927b199c41780f69277012c499c23f05a9245e3828738827b03ec09e8b610cce197c5ae80fb122e2d84025893196be24a248bc101048a08f448b492f8cbe2d72495ca1316262b72417c65f105e2d6a494c82d0ea1245e3a88b5e922b03f409b84351426116a489c101019203ea330c6650a410b3648482cd0c160a72060c0c10cc22d72487ce9f1d7a3afc3228e8b0d6924265ae81230132046a481c3dd01460e5224dc49b04ed24065b18277096a0be20d3cb6b162a069a47ec1f9016a07f247dc1710dc2115247cc12702522dd247bc33505261e12478c1370539239e25a838e8ae72dac58a85728f032dac47384130f021042473cb6b0a5e146c28e81cd08811e06220878091c30f341e989cd079322b45b142ff85960f2443e8d0885ef2d8c17b8bcb05fd236e46d835691bf024445e853b11b72f441ac48d98a5e0d6246bc3cf113f0f844e6489d81b2032426c48118eb21eb23f7c27d113e1a3221dc43b102222747618ed51d7a1fba40cc43b10311f9e21d87e68d8b10ec36246a59022227415f88150c021a92380c8110e010fbe44e881107dd186e21d861a8c67180444e8811057e20543198f868b3f20442cf46cf8c021b3a31ac8150c690dc63008815057e0dc475443d9902a0f62351c601057e1a8c70543e7902a0f9a376c8150dd90b8e30082e285bb180416e4623857e205430086231de10f2e3008815057e0f2a35bc2bf0c02205435b46af8c020afc35746a18c020afc3504637857e2054300863687db0afc300881507da3b3a1d7c2bf0c020eba46ac2bf0c021a8c70243e58c020afc1f242c98c020afc16443c98c020afc1e442cb8c020afc16546258c020afc3128dde87d7002c1f5472f88761cba2bfc43b0afd1b2e21d86ca8c7710ec31d46bd88761af238ac89d0e291c3644e870c87ff20441ff440190223ca420048d3913a3d82468c89d1ec51fce14983948fe31fcc3f8829e904b224c41248cb899205ac16a48c783522ec40d848c596d213440c585ae876337a41178dea875b0eb41d88b74917b024429d8356915f2dac3c98b170cad22a658a86e10fa5213676c85a910990c5e15f8601059217141f2865d1b190c5618a831716e9229e5ad80f1172203d2452c16f035d228e21d8f8b10b61ca436586bd1133091c3648599113122863e68c0d0f95227e45588af0535223e0488b5a801718046bd888f001522765b48f5708163d62300cd4302ae351221dc60116d10afe15f8627087520464088b5a91333fdc1c8488f85c60b72446c295110f131c2284049809200e401b459596d6152c2ca4885951a2a2c14f40518e82070402885ba91070f1c1e88b74910320fc3de829c90ff0a341d2869490c32184444868c90fb34840958d1e90f72d6c23284630bfe113401c873e81ab037c06a8358808f00e402380368ac72a5c366856290f309bc43a425b8caa096c33c487585221a221e1c13707860a722b3c56716bd1fe62ff85508ebb2d8c24887f9053d1b565af875d0daa0c2a404cb63092220223f7ced31dce3be43f7486f96c6124414f88730d091b6636c868490d72d8c492881e86430c8414e43098eba1b1c1848beb0e7521962578b7490c71d7414f485f82861f9242ec36d06d617a242dcf990b092166431868c90af3e147ca48559b3a07046cf485382ca11942a848519bd21fa46f5484f8cba363435345338a6613ea426cee110973bd478542cb99ea0b2a424c04301dd211e7498ea6908b36743b78d9e80df03cc077806f00ba0a72421c0f300ba03ba41fc08d0752162a1d9cf0107663c0a41ec455178e116241dcf711f0920e605287ca906f0da41ed480b96be0b4c370880a906b37046e4424d96be1b543e9824d0d1d20ce08e860b089920be0928b5c905737a43f68dea8be33c042f88f0284931f4412487ca904f0a4c228482590ce1a32411c0970175208648a8c1b122d207e5b185b7153e1f1a40ccf7f0b0a1c647c48f990fcd2056727827d1ca1204679583d31e591f9623087e48d7f1afc33d480b83ce1a3a3f7c6ff0ea61c04791870d07fe1fba3eec0a507291f5e3eb87dc90130a7c30488710db32fac34141418fb21b6209dcd211a3e04ec0a0829c900f19ec14d4805852617a226ac4d508d1200e0df84e88fbb1f745bb48019df23c3a040c0810cf91ffe7878f228ff7131c25547f990e619d20f4c73303d21ce23fbca9709091fbe38c8f630fce3dd47c48f988fd70ef414e47e78e5e1af412386c906d216641ed47e588be2dd23f0c7db053d1c1e381870705351f266e48ddc8f131e245b447c78caa305433a44c388be130c22c47c58fb6187c3e841eb90ee19e40f586848f8714bc23744bf897e12bc25547c1926624bc5bb46d98db21f4a3ccc52b0f311ef613a83a506c11d5e24887e70ead1c46388870f05351eee12c8b5e8f731c2c384829a8f6f0fdc1fa82988f6b05ac34047b38e1216d21a3c29f0922) (q (ReplayFast.packedGroup 6 0x12d453ac0b7086917ee04585fa8e07060c0c987030d861b6c52e4a7382de26c2538c097143d29be11d863c8bfb3acc2fe8eb494db0f8c18a4a1996b6048c50c4a6b8dbe19ea533c1710db61b7c5af84d708a1299626b84e094c70cec32b48d19c2e08ec70a42dd91a20b745308d9485bb0b746d54a619b3a367c6c68bb31b15297e765833b1d9129763ac880694b307e406b81fa94a72ed40fb45f78cea17dc3424a5181d603f41af4a4f826e04b41af4a4d93ae0f3c4d0812106b10a1e143868889c3153427047c396d611043e147fb880a1fea151c9c5054529260d284d7052a2f642294841908227e458d8670934b219c086868c8aef26942bb41bf836e06fc26d47159bd208ac6f546e586be2e5c1b0451b96d614b428d42af95ea0aba36bc6e50dae37a46f58de117763752386cb6b0a2a304c2de47018e021c52200c4010e290f66200870c870f0e1c1ec48d185ba36b238ac8d10e29167e4688f7687d3167c7838f2087cf0f9c40a83e91d3928c61f38e9891a70f9c74b459f8b3e234a1ffcf2507fd08ee11d8b5a9047008441149db96b604944e280f4936719bc14c83fd13b525564a68954930f0f3c51848ab93662da23b9c53b0ee509ee436827a904b22ac41248cb8312232a4afc4b516d11eee38286070f75172e43385ca8eab257c3aa48f796d62bac5098ad490eb28543d0473d8e7a2da23b8c2bd0ee10fd61fa82930ef117462a685d08c97192c5b142a3801a0a8a206c2c110e90ad620682b48f6b0aec20388f688e7258c4c3446d9f223e4c236847287f70fec19a826f0c29102620487b4918f231c5af47c78f8e2d8a4a5c7870d821c2433d478d92961e321a7c27d069d1aa636786a88e6b1cd45ad4a4796ba025c08d4a45962616f2521caf10b05290658b8582947f101c204829894731e2c28a4a3193ae28c45b14a3590ee2d8a43ac40710e928ce79183fe80af015c01b4a3196b600fc07a4a2f928e2daa060c0c116b528ae5ae811b171a0472512c7010e19287e5ae811b171e169a50ccb5b01160de22f0c5e1156928467858a0f91a63c7c2cf45e39b3a178c6cf4a0d9b3a070c6cf4385870a3bb2505c07700f607f2431c76110c51e463c8878f0535093e127829e8bf7008400f80190bf6208a3ffcef90ffe0ffa504c64516c5281e7598bcf1d691bae37583ee86ff0dfc7764a0596ba0f7402c811c94072d843828a01905a18f22eac8b30ba9146e5b5846f17aa146a09fc12b16b504e63f28139027e17fa4fec13105390f0e78083c31e0527de6ea864f13e337746f949ed8992115c5e4850685ff2d6c67a82fe93d7275c5b14823889a208a2fdc2170bf527a6297851e93cb1144087845893c7255c4ad829a856b0cf413582b510e90be601f82f893532d844d449e18a7609d431049dd824e04a41e0844c90cb12cc43246479bf2191c6ea8ddc93b70a3c19a877893b3101c3c149d590a220ac14f447388e62dd23f8cde90fe237aa4e7c48f0912136217dcb63096a0bea4e5c4b516c527264e2873e938f027c33e49c5817a02fc14c49c391a23dd24ddc2950d29205e40b8a930ced26de04889a0936b2efc1ae49b389a21cf24d8c4c908a1141e264845880772d6c01d81530a0d26ae33289a98cc60a6a40ec2751335141e5678b6109e6141c286881d125226a240ec9a9012220b440e49a996be1ed208bc1151742045a3dac1890f6926861e789d706b900ee01d82a516c213cc27e850b0cc2197c332866316ba0a6c4d0889493472c5c56e4895916a1a3444888950d29268633282a50cc60a6c5ad827d133621b40a9827a933f0e6c5e2839893370d845c9835a932f09d414e4915824224524aac78b15e22b7249dc93b16bd24c63c98b1515b90bee5b182b705f5244e226810084f7219c13d81c516c520765b0813d0e0a18f2333c16b08a1149e02088a682a3029405181aa81a3054c0fc403d814a06aa01dcb6109e6141c286888f007612640a881b116c220745b08665054a198c14d88b10cbe199c330882f007a2d8438280d0807b24f4421803311ae1c1401e82f3048a149a40ec4db12aa05863c5892882a32d8c4c784db02c21a040a8481196c609dc30244e9912e1a320d8cb5f099103465b0881d130103265af804b047a06c2050caed15b900ee068888f16c215ac2b684f30a0e13f4286850b0142127c49884db132e24c426d8b61131e0284498803b09b622e41528b610cc21994331829b1336197c5ad84db105e198c3328667074a2a5c4348811052e032449f806f01ea010c01980610cf2244c4eb84e9083a236a4cdc9710692197c4178667127e210c07a803300c2244c2c0499796c6263a064c3cf139a238c342403d96b6204c0a9813c8077136c5b0837b06de199c32f882f00760dbc1bd811d023600cc064873e8077047407d803b007a16024cac9f30b81263e333882f12d9261e50d896e93032d84416852692ef2d7c0d68b8d035d24c64988955829e1a0405781fa92632d843c589310d0202cc4aa87510cbe2d7c0d681af171a2d724b8c153085925be45887ac92db2d6c02083cd01e924061e6890092d3181c2534325864a2dd2050cb61094e06240508b5f0e2620b43c987510c7a20740fc49678066040209ec23b03f103464478b610ad615b427985070a1a123c244813d0d020e9c4a4817f0f26259c333865f16b6) (ReplayFast.packedGroup 6 0x1134179408981120272041c095010518d646a8634811f023c05d4bbb9bfe2dca351cdf30d610e1e351838694b7171435546498d7a186c324490993863dc47c48f851f323e5435e8598859b2d7448482cd02020a7404f80450531212e42583fe94af296c52b88a09773011414e4b459d7e2d125dac2450c792ece2268a2a9033270c40c4bad8a9617aa5d5c64f1be5196668582ca826734840998d1e8b3315fc30d82470cb20f142cc8390872b0f741ca4ba993a227bc4e6433186622d72584cb090ac9045e08b8b5c974f28cc4e188a2974b0a7402582f29747167c7c4434580b60d1240aceb31d6a15ec40a4ba19f120ffc4e14b9f8a8613e2487cb45140e243a5cecea7171d2e66599821d1be52e5e28684f303f103260648b7496772cec5ae443b9d3e191421d4b959c1a0ee23f9c54b0532111c3f94b939b4e2d021cac3430729145e2978516971f3af45a24331847e0cc25c5c08b08790e365ae8543071a23e451547d99be61f625c4c1cd039e0a624cfc07300f6267a282c1cd0a1214121cac09f07291f667538e09070e3a4a33fc7d90cfd2e1e2e28dca970b17143564b838cb216625c0ce951d4d2dfe77a8b7d9d7a2d147704b7b95de00144ea443b9d4e10ea599cdcb166522664e18fcd11312cce6ea89f71bba2cca5bccef514212dce70483868cfb17146e58ddc8107020c33e439f873e2a644784b719df22dbe37f8753144a2db65198b678e32270c44ccf891f321a2635e88988cd3028c3344505839e141414c828f851e1a2236acb5f105a1b524ecc34113b11a463488b5e96cb3b8c77a8b598b523c2a5abc09914552d5602980bf0ee12d4e11e82f28c2b185414c4b51800226aa08bc0a3022d14a602d810087ab08e41ea852892e314b44b846b78d6e0fb435c831b86363a225a7c6b50d712d3608b8b5c94732dac5788a3896972d843c98a029113054c34047c19d661f0475a4859911221625a4c797168f1b6c33d4b3b91f20402324c57f0cb2192258dc07905392bfe43688930d192bbe6f4822f1bd5297e153829e91a300e459d48378d6e1ae240ac92d053d1b262d486ea8c93091c2cc88368c2b111c30a46018d9216621f7c53f15d610b215fca5f15de2bfc46883ef102a0afc30086491e35228e58d88a28877297c58d843a862f2bfc577831690332c6c40c47e796361f9a352caff15de297c46886a48c67297c57f8aef11a218ca35cca5f0d710dc657f8aef11a20dc2351caef15fe1a8a37bca5f0ded168652f85a08c47297c5778aff11a2188a1e5caef15fe0f2a35bcaef15fe1ada357caef15fe1aba350caef15fe1a8231bca5f15fe2bbc4688636875f2bbc1d748d595de2bfc46a43e595de2bfc1f242c995de0b22165caef0595171657f85c48c4b2bfc577862487d72bfc1f5400b95fe002c6df8dd2848f2c6c1234599963616625a2ca5f1da52d0e57f8dbc96832bfc6dd4b3f94be3b5259ec53f0a5a145259dc045006d2ce65b5851d177211ba3f0c7d90fc10fb657f8a5f15de0f2c35c8b2107d9226658d86cb1131221610e8dd488eb11d41538884966f14fc04888da966b2dac17681cd088d2cce6fa8dc10d592cc6019831094e7155c5394b2f95fe2bbc6bd83e4965b089c5ba46b18d620e1a2f7c1710bdd2cae4fd8a8296532dac5768a38964f054c23b4a638b0630bc5314b2595062d8a031c137018e0a7201ac03500c616ea210c421084a0d62591cb6b129a290a590ca071d3d2c6e7ef85591fc11e9e6f18646837f1e9c0df80fa845f08bc58cc22b05392bfe6d88db30f2b1e545b04431886a2eac2184a7f93863e2245bc8b5116e0a6a3d2c1a1033e1e9453f84b515fd16365b5854f0b190be61e682f896070f345814b0f84ee0712359c6b30c690bee5b1829d00820bea586c2770a5610d2583c27706012c0e020830296031aec3754aff8a5609dc1fc843495fb136c19b8362885709dc2154ad7879a2b5a57dcaef16ba342c43e82c895f30a6c4f1868c95e7054c0a642ff85fe2bbe66e80c095cb234c755494192ae250256dc3f90a352b6621e82250629199e3ba82950ccd2b5e13b88de871709cc1c58bab08692b5614e899784ea13b2159c99709b60acc14e4903852a155c4814ad38752026434b42b38bfe0aca565ceb306663ad2561c0a3072d2af61c38df31c112aee19a829895730cdc55b4397872a2f441cb4ab789b621fc1cd8099053901de1ac807706c10e1e46883868c6b234431a43b991a20ee2373c8d10dcd0b9646882e4879723441e546b791a21ada1f6c8d107d90d7e14e84db04e20d7a4e5c8ad13962da2142c2850d112ac61fe84b509592aa614a864101621142552c6811547111c27c48b38db617922ecc8b30bb1268e4ac89a2953f05bc22e4a9b8dbe05c436d89b116bd2a661cf807507292a562a585590ce5137e5b5894d09bd2a4e5b589590cad2a3e0e78343013e01fa546c15508ca10ca545c64d1dd920d66fb86470c9e20d2543cb5d00b20402542cb6b0f262c442c1460996c6124430485b70f8d11de29d81f888eb11d423b829c8817102c5b449359b3a1ddc6cf457b9d6624d475a424f83d2093c39c45298a5215ea541c9d7115a2732190c77f1251030e7598eb501860c8239dc73b17d61ce23b0c80f10362dda348c5c70ec21a42540c005053d29f644384c714f702c422d4a79838a)))) (q (q (ReplayFast.packedGroup 6 0x14b41fc827d16c6275c61a80e1058a134413e8b5d00b20f745b189d7186a03841fc8b89031600dc3138c370af10b166058aa5058a1054257838d09f20d9c1c08a05024a30e447c4aa589a20fe45b1865f16ba2a3c13e805907ba08bc55889d7186a0384605852d094e134413e8b5d00b20f7461a856b0ada04441fc848f096e12bc2118679071a189c27c80370702111c5528a0502be113261cc22909f5302e0c58c0a986f12dc2534c3596c60c4445689270db12ac654783dd07f201642688c3516aa2ac261acb6313ae09f426884ab181a12dc0708c2098672f0c3a3c0b1018a25da36cc6d916c50bc60b8874705a90b7e409813c85b70b6c16f88a685d70bac17888a6845b05542264229845a08a414e4c2d9af6213a554c54b155130565ae8059047e3052610cc2116c530a6414863c984f3e8435e4c2582ca141a611c1650372231a608ca1705351f363e68c110f9d308618888ad124e1a12258c5470a8212c260fc08b01ed30762a48b749837152c4464c198396153c27c4aa3839a073c33749f1847603ba25ccdc913e22dca1eac4b907a9213e3548b93109e2d02548c1cb0a5a2bcc2a78aa2845f10145ad894d0cbe08bc384860704fa13444d58c1911720adc5b189d7139a2a441618001133d2a462548a909833197c5ae822f0e1226ac000860709a216bc60c865f16ba134402c822f0c0e1c2406086630b5e25a425b89ab000209f44eb85d505de19e43138037133d30665b18b55133d02765ae80ad01392fc64eb8a0b8baa227a170cb5d02220272117c22f0182282c5b18b5b0cbe2d7402c8771056e0b8259ac15503fe031c2194a0b9416197c5ad8b5d129a1344547866f054a26ac4128666963306240e6816b1111199e2a5866694172d6c117865f1416275c4a6827d09a22a0c45684ab152323bc5f8411181d604441884a7196ba048c5384a0b96ba2d54170c4d1151e2ac2117c65f16ba2d6c5058793129a08bc122863d0476204c40d880f17a20b82505cb6316aa09b44cfcb5d0da72a3c193c29900750b865ad850d09e613f4285865f16ba2a3c193803b0cde0b82193c99f0116048c04c8a0b01750b865ad865f16ba2a3c1ee822f047e09144eb850d09e613f402c827d09a200ec36986411552069414a812d053a06544568311064e155417086848da71e4c3318665129a13442498b1512622b8436980eb16b61994060829701c21c0c14c89ab03161b7c53580490fa62c6415c46d393ae253413e8311150622b425d856505c2179c5488684845f2d6c33186650182197c4a68bd1045d1afe0b284651079085e3c98759166906ee10b81ba845f143427984fd0a1615ac2b68b5d00b2134419883dd150e2d3409280a50d7e1e4c4a68493162a255441289ab0dbe29ac3e782b91376048411746bf8c822aa44ee407f8da61afa034cb5b138a0a6403f806911fa11341bc4c1596ba0f7408b4c0d89a2231460585ae92133bb45b28753141e0ffc4844ab184da2ac4605c189053106ee0aa81fe836b06d40dd829c980f1e2c40986f0904b28844124bfb8b0630c428a4a4796ba048c52346f197f618f22bdce9f0dea1bc47598eb50af63aac49688d313aa2e7e6f983b883e71fa4540822e83c307cc0f084f88a4b14945cf4be591a62f92111c223030d301641487d28997132c5b44c0396b633d457d46c99d821bda311c6230d9130065b583f30a9613e25fecad90d5e2ff25ffc6451d152ff632786b2946b28d433c48dd90ee237232cc6590d4d289e513867891d32d8c45688e90d0917f674f8645169d030e06182a70bf91c363ac870c8d2f27540018aee8723027c34b4247848e0e425fcc09902392fde24989308fcf0f6477a87190fcd1a6e5188eaa83a7074c34d4bf5888e271a403c711100d1f565fa87d497e708bc0fb476795d62f4a347cb5f0dc2202c3478767053d2fc625b8684979f14bc19b857c817b2d7405e8bce97df199433189ab0f6221b42744bed81822fae32f8a1916b90f6e575893086d30da41ed4be9916a26aa59acaeb134505a62a58b3502d11da64fb8b728ecf1d9c3b48b7697cf0b2c3534be59d562f8e7608b4297bf3dcc7c28f9b0d7a15fc1b48bdf07b52e86297809103f91f9e3f38f0b17423e623f8cb8f168a15ec35a87f10d652f867b98f851f361af42bf824707222f7e5c1861b17b73e542c24bd79d122cfa5eaca8f0c2922ce33189ab0e2222ca5e9ca1312612f464f98a82979f027c08e4bcd978a2dc25cccdc11b921aac5cc4bcb9df63c3a5e4c2970bd12f1e0518a2a967f18e43228b8e8b333e542cc4ad99b8218d635086b3110a18d218acad904460c52596cde91bd608c459649a58b3e3e242c28f990e521a22333c013001e199a151c013002a0a8a381c8b103362692373c19b0f2e1c0a1f3c6e707cd0b9617283e68ddb1b9c37643c585ca1bb2123c24707890da612383688def2cfc37b4bc5967e3b9a5a1cb3f1dc90b7616e8b428773383c1dc4b419b522d02552caa516d5145e28b8b6a95ff285457f42f985f22d8a531ca6316d51fee3fd8b6890832aac4204823803e208a4f0c021003a27823f7c19903361fba547c0bd151d2f0e1908b609197232c5af4a178f1e285c36f87b287eb0cd41fa406380f6018a5dfc47d08fe11325a9cb5d11f22d4c5ba4bbd810a1a6a46ac24505e511be296846e813b) (q (ReplayFast.packedGroup 6 0x12c11e812f05e51c6e4e68be88d6333d45ad8b5d1a1621f456c46a19efe2692336c7951405146e17f86cf1b2a2e4c35385c5173237041c3c6a1070e221435843318e3a1c6c33c42898a960a541ca866e845f1f5c49c82d6821b2d8c54b8a34809f0fc4027865f16ba2d6c3328663058608bc086894d0512124c3c9866d167a2f541528153135609ec34f4289809e04344a689eb07c2197c5ae805916b6199433182b716c6275c16188b9045e13443c98331052a16cc266851b16b6197c5ae80c1017a027c4178123024e04a408a85ff04860a2228dc66f054a26ac4338c3a821b013c32f8b5d16b6199416082c3117208bc5b58b89021a1dc428d8bd5091a0a944b88aff13551dc6027822f0586197c5ae8b5b16d60cc6268866717a904c62a684f8821b04341528bd4809f04c402783310816137a198c13116d6013c198894d18711c362ff86538516116a198cb5b018204c45b5804f0f16204c2688b230cbe15645ae86bf0bd601641ee8295089a0c4422d84cd05e61854515823d048625a404c8865064617fa17ec15508ca10ba027c3f109a20cc425a896916b6199433180c10cbe2d740988b6b129a08bc3c9870d0862118c2308465089a0bf45ad865f16ba04c43328b6b129a198c3c98331096a08bc386843108ca118c22684d112d2030454183e1052a013a17ec2fd087a28645c58237047229b2198c0c10cbe2d7402c83310ca516ce5b58aeb0b65194e6e0865f1a160b2c36782dd1b9a2d745ad887d19ea30b46e48de30c8e0fac36b8e890dda2d8c4eb86650cc601640988b6b129a3c5c7e5822f09a237543c9870d0ae63da47bf858507ba0a5461a8311140e2f44456892710e23bb47d08d7b062e2e64356865307721ac44698e930de6148c37b8bcd167e1a2e6ff86b28ca70ec44ea8003103e189e2ff843081a7034c06d815503ed013e5c5804e8bb32cb418e82268b671d6428a431592a2253460c413196b604c43bf865f16ba14b432981310f2a0fe411784d1062a04c43c7865307f213444eb85d90b6625444e689ab10ce1cf461d45b382621e543c983258a5a300218acb63096a2d5419282fd095a15b418a81ff02a62f5223fc8670db104c60988b5a88fb2d74226829d012a287a1ceca7508590a26432843084630554216842f08fe2192098c3370cbe2d7411883f9045e0e74329865f0a5a08c41fc822f15e616cc2b68bd10262029406088ad13ae13441fc8c3716ba016414487711886189c2bc865511de25ac4e6439d96c612d45aa897117a90a3e53b868a8107020c14c428987f20a3c60a856b0ada14b45ae805917aa14144cf8c4712e222242928559095e05c447c88d50f9504c65ae805909a2030423e8289073a04c41884c47851e267c28284f888fb2d745a68a2b047a04a4092844d02aa10b4217847d10c916ce26886530b652f464a18bd095e7197c1ee8b5c88fb11fc0ad815908fa1134579829c8ca7197c3294c45892629aa5c5cb5d143208ec30a408397122714041490582aa08ac0fb48ab944619ea30acb5d00b22ed417942318cbe185426883f90c0e22ac5b18969096e08c230ac3f909a2311462384d10c2a204c3788b5d00b218f462282f10cc615141fc8b8b0cc61ecc08689051355311630a8b5b10261bc43294615988a18541fc84d10cc619945c5c7b1094e1064320465396ba08bc1fc818903162f5230ac3f9045e134430a84b7094e2e2a30ac5f516ba01641fc84d1188a312430a856b0ada17d45ae852d045e08ec5ad8653188a0fe4268873d0bea08c2329cb63096a2d542828652989318f4331866505e21ecc4d5810d120a311e39e8b62920b275c2ea896f120a2732178c24505e108c643b89d716ba13441188294988b08bc1fc8b8b8bea2d740c5818917aa2d6a329cb6305fa0c540ff865302aa2e2a30ac52d07f208bc2688c45129a16cc5758add0ab2062c0c48615088e147a622c4d10b660fe40c581890a3608bc1fc8615839e1852621c0bf006d1d9e4a6876687ab168437c43258ad60f52009c013002e0c9218ac31306320c52620cb890f8530fe1218468984314bc04883cd08820d8a192c413181908c602c83dd1841089e6f48deb04622bbc11383230649139e40d84e6862b08a418a466b847e19aa61ec8630eb527ae45c82b713d6273242bc23b10ad07ae0f58b6288df2e2423742eb8dbe252a117c27d045e2dac17588b9056e2d8c4a689d7139a30ee47786d885d70bac1f844df96d61e2c26f40e581d2039261ccb6b0f162bc45fd4af3811602ea072c0e503ed2ac614c81c715e51c365b58aeb0e190bae1178b6b0bea0bac3368aa5944628844d54839848a20e2175c4d116ba0f7402c811104fa0a545ad8853089a0bac027809901822812520cb6b0f262902537c16f0a0d294e0dc829c93cf04b452944e793ce139a529c0eb08a5290e5b5878b1485215e529813c89cf2b9c33b438d816e07da1c0c24514dd0d9e5da811485f708a40fb404f853a10f4027831085d72d8c4eb8c3485d308fc27342e19efe161442b42db90ca10ca162c4b7095508be060865f16ba2d6c54783f9045e19bc58c422f8cbe2d745ad8a8f07ba0fe402c84d1022208bc1368b5518162e2414c888902be0b842268191140a0bac16d809905f60a741748070845f08bc32f8b5d16b62ac42b5856d09a201641ee8111151e) (ReplayFast.packedGroup 6 0x24ac0928bd481bb15d411282530bea2d7c065850b09e613f42868b610ad615b45ee80dd047a2d6c048892b18160c9c5af84db01f6130446a432786b60d7413e8b5b0cc603043c988ad0dba235c0758895140e26ac3dc829d14d602ac05b850681bb2d7c065850b09e615ac2b688ad16b6024406e889f134206fc26d86d30156014c46340dd8a1a2d6c4958b5f064e2d7c2868b5b1256302c28584f309fa15ac2b68b3d0076014c5ea81271022125c2608c4301f603741ae4811817e2d7c02988d5013a136c1ad83ab81d61b72193cb4d00a60c9a1a8c44d17a9094e5b0892e844b2d843c985750196142c27984fd0a1a2d845ee8b5b044a061432f88b516ba2b440488acd12f608dc129865f16ba22d40cd897d12f21a3444a871b069a0d4447181550db2263c57e42539256094c381868d16c621b44ba83cd0a72227c0a984b507361204408425396c2032c32f8b5d0a1613f42b5856d17ba0a5c1298893133e225405f83ab074a03ec4c184bd130e1144055844c92f72d84065865f16ba22d40cd897b12fe1c6c34688e30da61b645aa8b4b16bd2b365b080cb0cbe2d7445a8b5b0a1613f45668253133e225405f8871069a2d8c42489d71506238c3414acd96c2197c5ae818516b61c0c5664ad196c2197c5ae8b5b0476223c5668b61111e08ec065865f16ba22d40c28b5b13ae2a0c433870311c61b4c43886d8959b2d8c438899f96c2197c4cf4a019086136a112cb610182197c33189ab0f7219ec112881312aa273e3df863c844b19ec1528b5d16b615d427984fd0a1a2d842b5856d17ba2a3c14c8225047618f44168b5f1816014c26482f0844b2d6c04881fd11fa19ec0b88b5d021e113407b80f300720f1c14e8229044a2d1c5358b7509862d7a438cb5b079a00fc321410f8cf605c45a38a6b15362d7c08785068aeb000427e8b6117ba199433189ab000215d43dc867b02e22d1c5af86df052626c2180c01700220a145ae8b5b012211341808b5d15062f441f0839b17490c065b183cd096a0de46108b0d10220c0411b8159076e051c5ba4803968e1ece2a289a8883f0dcc51540cb89e614345b08acd12c6259456887b916b6032c20f8813111e04f40ab8b470cc1107e568896312ca032c5b087b91401033e137842c81972d84568896312ca1ee45ad894d09e62d7c04880cb16c60f3446d826b019e08ec3788b5d045b2d5436940cf929a032c5b18b6115a2258c4b287b916b6024427983cd11b609ac28589b50a1a033c1d283a916b62d8c0488b61102623f414e898e819f030437880ef16ba00fc36940cb96be2d84568896312ca1ee45ad8acd0a1613f4286856b0ada2f7404880cb0a8a204c60385210c7a03045ae82a50d82252c12289c702e229ac54d850708ca0a4c4ee8bd481972d84568896312ca1ee45ad894d01222d7c566850b09e613f4286856b0ada2f7406584af0bea2d7449580cf16b625340488b5f02ae05542118c3b1336136c0df804b139d033e0fc8a59027a03ec31e866106b60d7412282a51895032e5b0892f16b613cc6248b5f0bea1ecc1168b5f0f66311c5af87b302aa055c5ae8b6115a2258c4b287b916b6253404888ad0a1613cc286856b0ada107c214835910e2266c1e783cd089a136c0df804b17f208ec5d080cb019e03ec49e84c100c2200a623cbdd0ada15ac27e8acd15a22d7c5b0896312ca1ee45ad894d01222d740ab81551876054c286892b0a1613cc5ea826f086a266c26d804b17f2311c5ae8b5f0836266c031804b189b04040604c4b84de037c5ea4c49929a09d44384c47847607f25eacb5d138a2f5261dcb6112c625943dc8b5b048a08f431e80c10cc208ec535867b0bd605c42268507012a03ca065cb5f16ba012c54b88c7020205c40658a5d00e216c4493865497f318f4060824502011ece2868b6115a2258c4b287b916b62d744958091159a13cc27e856b0ada2f7452c813d0c7a03043308245054a04b454b86c30f661ccc0b88043142e141c23289dd0fca0f1c07a412d96ba2cd4219842d025a09bc2268bd58532014c0804bcd815e25da544c48912ed165e5bb8597151219025d5c6650cc62e66249829b0a421a7a5c5c0eb0d2902561e387e4810302540404b5795da1d6456e4b3d813e0c9a419c83316b92cb65ae812317f12bfe3328216926f0a5c44883969257027c151482380ee1812110caed1255087e411821f04422dd2495c959125512ee41884ba8dbb1a544d0856e8cd71b74403413182622daa18ac94d062a2daa304cb5f09a2016433542d796c622b4304422f845e24dc16b49b5936a0d6a579cdc91bc620d21cdc01f0032026426d839a95631d940dc8b5e94ef22b45b48a758f6a2d8a19ac33505261a52539c3a90132048c05d453584ee0d8a17dc53505f504be503812e8c4b05944bb80c508ad146e17f86cf1b2a2e4c6e586251756146a536c293080e29ca529cb6b129a1452184c7050611281e5ae812316ad10ee776843a93d7014c14c49d596ba342c43e83ae8aab13242aa43fd87fa2ac23f1c7e30ead26965b483f1099212a24a8ce890bf924e619b894d0a9614723d6c8930f59240620289b08d0f36746cf865d16be21545294115814a1a1c08a48d5815602cc4bb48898f26195a442cb6b16262a4a438c33b103f0e944cd477189b6266a38ec90116c504be5ae85ff0fca))) (q (q (ReplayFast.packedGroup 6 0x17e5ad80910dba2d8c5ad80cb0a1613f42868b6117ba213c5af806d00be123424488ad00e625544eb8bd11256227c01d8b1510a60fd455b8045053101ce36e8b63115a2d8428684f301ba2d6c16f807300be12bc244848f0182032c2fa884f16be142c2b5856d17ba0574279850b00be12240368b610f162d6c2e286dd16c622b425b848f0cc603042fa850d01ba0b7c4278b5f04de1054040827d16c2198c06584fd17ba09145c6863d018a1ee45d58bc90fdd02060c8804b00a6043c3dc89ab0e720a9433d829902e2020406f89768323122424780c109e62d7c065850b0ad615b404e84d911ae06fc1ae415d885e266c1ac8159078e235c5a9804b037e136c058897681bf2ac414e40c596c21c2433d82f10c79017e36e8b630a1613cc06f89a1079e2d8428680dd16b60b7c0398bdd085a09bc13a84330182213c5af80cb09fa15ac2b6815d0dba2d8c28584f301be26e44eb83cf16c2143406e8b5b05be01cc5ee842d04de09d421980c100da1e2c4278b5f0e1219ec31e8171048a017c152804b00a60a6404085fe80bf231c062805f0aea0a720aec9ab0fde0a5c0878891133e132422f846500de062c44e80fa8273031422640df96c2143427980dd16b60b7c0398bdd085a09bc13e84330cc6032c36e8b6300da1e2c2fa884f16be15ac2b688ad139a1b64471892b00761a3414c87b900a62fe409381388143031c05c80af151210ca036cb61018213cc06e850d14b22d6c0ff82df00e6213c5af86dd16c615ac2b68bdd00da02840ae8191129210b41a4826f01ea00e436940a181ba2d6c36e8b63109e2d7c03684f30a1a29645cb81ff16c20b7c039850b0ada2f7405081250252037c1b18275053a08a44328b3481431b745b18b610a1a13cc06e8b5b0cc6142c4d080a1109e2d7c32f80c114b207fc06582db0e121ee42ea81130d1a043c0a382f285b7213c5af8b610cbe030436e8b630a1a13cc06e8b5b05be142c4d080a114561e4c27e863d048a0bcc2b78053167a0cd20adc42d085e0d64257815b078e2dd2067c48f019e302a0c8c063085e10cc13a848f09120a7405c8bcc82bb0574092812900c60b6a089c27d04f6266a050c0cb014101b65b0865f0182143427980cb0a16048c306806d134228ac050c8ad113d01ce36e8b63109e2d7c5ad80cb0a1613cc5b080a10e12044c0918a7300f601cc4d085f50182198c5058a2a82272d8405087090dba2d8c54b884f16be037406584f309fa14345ee835116c2028438486dd16c62a5c4278b5f019613f45ee819116c2198c27980dd0a1a296401d8b6101421c2430386dd16c62a5c4278b5f16b6032c28584fd0ad615b45ee87b90baa00044348473138a043c2fa83c1028e044c08488d7113e2fc4151835d01ea293414c815d0286010c01c8b750e620a7426081c317990f0616681a886a307ec0c8caed17a626ac434847314960a5c23385e8828f043c14b80010196142c27e8b610ad615b45ee8bab126e22544cf89b10bd2040c0c8806301f600e40a38070859b2d7c46b889f134229340ae814316ea130426c80ad127e0a720d4c473052e00044e28b5f05e606a401187a113ba17a20d4c2f3024a2d7c04e8229098223e2087c00100a6267a050cb610f262d6c36e8b63152e1ccc02180cb16c21bc431e80c1048a028409180f514e601cc2cc811a814318f41228b610cc6030437886dd16c62a5c39985b1109e2d7c5ad80dd0196142c27984fd0a1a15ac2b68bdd007602841228a970e6616c45ad80430e72043c5af88b108e60a5c16680c70f5a17a2087c2450cc62d7c4d58a5d02e2285c0878a9b0a0e10e4063829d009606a2050c1fb15da02844958b170f7e2f4c52e8001099221fc4298350859b11cc14b88b100022d6c3d085e913ba1cfc07a80d7079e0f1c46b83c1139a27cc16641a9838206a2427cb5b01ba13cc286880290232d6c14c8039008a276c04a843290072f0c09e8b4a808b00e4022848f091a310a36ec50d16b624ac01d8b610f6a271414c8b55007e2d7c2fc8b4a81431e2c05045c584ea207a2ccc3e111c115d65ad808d0196142c27988e1092f0ea41ae446d92560a6446884db053a2e2c4cd43a184ee29e2193c039127903765ad8b6101ba1c142fa8253044a15d428584f309fa0c9c236809116c20ea404c839b136a0d6c1d08b6304fa0a5c3c98941100511b601d89c50757143427e84f3012202d4495850b08da0e944da835b16c60eaa236c44d00760a7414c803901ee07f611d8b4a816b2d8438280b5130208ec40981fc864f0244065850b09e60f84470835906ba048436980bf01960f845b088e101221c1428683270212180c4c04327817e02441938101004a03d2193c44d016a2f0c5a5823b17410afe226860281bb094c2ba8b5f01ba08b45ad4133815602cc46340dd96be17d46858253044a3b642ba850d16c63a2406e803b064e37fc6bd82e305ba0b2c4278dcf1b1a1a9c5af88550b8a372c6f18647172a234c01d813300161b5c1e285a90a1a2d8478b856b0ada08fc11e8dd5166603044178b7316b633d4749809112562ff42918ead18160a6459f8b430dde00e40238ee10b42276c39f88b905863bec37d83cf078e07940f78fa11d3e17f478785391bd2370432286e914663bb415f8f0b0802283c2cf8f731f1618cc3948f9b0d7a11b42cc432796b6) (ReplayFast.packedGroup 6 0x2d66bd82e305ba2d7c32e8d8b1b2a2e4c6e78b6119ea197c68583171b96378c323800b0dae37fc5ca83e70c8a3a2446986f3021e3a4c29186f71f422f4477684fd1e2e2f743588b3f178a3be437f87531466100405a8a97025e17f44468b4b105a05c429840b59e2e275c4568b6117a2032c5418b5f0cca198c7d0865f1bfe362c32e8d7b0d623a2467a8d0b062e043c7498b3f1dda0b8c16e8d951726373c6e58de30c8e2e544698523178a3be43a9800b0dae0f9c32286f30dee1bfc5198401016a3a247bf88eb12161b642fe88771ed2161406240b589fa2f7405a8e8916c22d7c38285fd121a23bc4468b4b105a1f1c0b88112816b04bc3ac80cb16c22a0c45689d70cca21dc36c88e30e0626ac05a85b8828b2d6c55b8091131d04e63058bb9106504be3a98a331efe3da44e18f890e52161448441138e4e1d6a087c51b16e5038e35886b301bb0ec434340db82ae033e13681c4818b1c6448440378a1613cc5b08bdd006e2d8c03986650cc62d6c3ac83cd01220e844c784db0a6900de01b850d12562d6a05ac215041e01b204eca4d0add00de01b81530a1a102201bc037111d01160468b5a806f00dc0658b6116b6142c279850d115a197c04e804513e615bc4708a4d0182017a022c04501962d845ad850b09e613f4286856b0ada2f745a588030a8a08ec06080b50cc6031444f88d7149a0afa062c49307360eac55b8335100a210c0a2812e813b2d6c279850d00da01e60ab880280bf2d2c40180b5057d01160658b6116b6142c27984fd0a1a2f744eb8a8307c227cc4df87931006055c02f8224806f032c28584fd16c22f74089804513ae2a0c4f989bf0f26017c5b0806d006e03143618b511815017e264839b16b6198c32f80c10cca2afc563849310fe214c050844d0006263c0258a2b05e6046405282450f9609243e88215101226ac103820504ae260a022cb5b0992032c5b08bdd0ada15ac27e84f30a16044c022805f0bea223c06d80cf00f202744f9856f0cca23843318a4d01820d6424980e3053200ac4ed80f50246028204ecac7159e0e6c06e83c70182199433184930bd6214c050812f089a012c28385d1145602740b8883881bb0d643de80e305320a8401589db0cc6124c050407997ba15b42b58b6109fa13cc28580cb0226011402f85f5111e036c067810f13e615bc33288e10cc629340608359092609bc25380dd084608f403c410f8a1613cc27e850d16c22f741cd80c10cca198c249885307ea11b2067c48f093e302c5d880cf0ef209bc1ad8435021e102c48a410f816e1134060841e81b72d84058ca1d143626aa022c04501b6055c089850b09e613f42868b6117ba00dc58780cf159e08442fa888f01622d445b040b18532014c4f9839b16b60b7c4e2810f02ba040413a844d028e122421980b1118e04e4179414782ae2d8416f80dd021f08445b082450c7a26e44df89ab04ae0cc206dc1570226032c28584f309fa2d842b5856d17ba1994060865f0cc62d6c02280370422124c4d585d50002273414c805301b6024403cc9a1149a2044050807900ea28aa050c29d0bfe3092022cb6116b6198c32f866502ae044c06584f309fa14342b5856d17ba1b0c3668759014226ac44780011816043c022411381960f845418b5b0a1613cc04881470532014c5b080cb07c2062c0898b5b0f362a0c04884c90e12030428584f30ad615b4470835d02b60914084812d0c79056e0df84d8828f09bc4708358825b08ec079411396c2032c5ad86630cbe030428584f30ad615b45ee89ab0baa000444f829900a6044c51080db136e050c3f2885c82272d844d580011816031206dc17f02fa08f459d40c589e601b40ab888f0a1a00dc3668a5903f61b0c0398b630196142c27e8b610ad615b45ee88ad16b6036c1f088d71506198c1ae83590cca03044d5860d04fa2e640008473021e0a6414b82cd0bd20424062806281b701b401b86c316c2036c029829916a1036e01b80cb16c201cc5b18b5b0142223c03686c30d9a055c28684f30bea13f42b5856d17ba0112062c039114d0286279806d02ae223c28686cd14b207ec361807316c62d844d58869028e11ca022c1fb035226aa01bcbdd09e601b40ab80cf111e032c28584fd0a1a2d842b5856d0cbe2d6c16f80450f361c2436080c10c7a0ae452c8245014203145ee84f300da055c067850d16c22d6c02286c1111e0b7c3cd87090c7a09145cb80c10cbe014c5fc812d01b600da062c29904de10b40ad848d060100de2468036808b032c5ad84f300da055c28584fd0f66044c1d48b6109e6142c065807316c62d4414c8bdd00da055c067804516b603144d5404596b602fc0658b6116b601b40ab850b09e613f45ee8011032210b4217815d091201143a389ab04f6136c44a4113822622520c8c0cb0a1613f45b0827d045a014c0658b6100e62d8c27e856b0ada2f741d181bf135609f43f7869f052e17a40c885ba845b22544d54191847a1f920aec03b0a1613cc27e850d17ba10b4217848d09121d1c23640c596be0314448848d0fde10b206fc9f30ac103764e2829900a60272062cbd1018226ac000889105321fbc023842d085e266c244874711e102067868a0e80e717d45ae8b610a1a13cc0368157161e1b3403986c316962d7c4d58b5b000208b2039c23b111e07e2036cb61125e)) (q (ReplayFast.packedGroup 6 0x113440c828d0bd11fe65af816f1265192e3fc864a926f01d42d3492b9b2a2e4a48acdff172924264fb8bba91ef03ec4cd42f996c60af417c475b8cc619945f4875a91e3156419d850114c523be5ae881914550b1e1638b628ccf135c33348eb9bc237da462ce9f0c8a2e722cacb6b066e165245fc705187922ce5758b368f4324d43d048af866e14bc4da48ab887a0c42452c54b13d11e6e3cd8b5e913b2d7c02c8b5f02d61e6e26b82d48e270a6c2ea8712820f024429781068e9b2dac3cd88848997016c265874d05a9044e0898f028fdf288444987ee91130cdc401486d918222fc39948558a56120a256c4b509a212b204dcfcb01350f0624983c0909f024459389b281a314b406848259466283c20086a090332774235847111f12046493832916c516be30385ae900714ac4404497811a125a3fccc170ca91c1e3838b468b3300dc2cc47f18a7e09dc46d4627971e189c75a44f7896a13da3f6cc090e611fae4a688f68fc72d7c0c5805305d1190626384050c81120e2a584828fab1f4c0fa87ca8f7b0fcc3f284328f6705ac2a846c78b62043233fc6c70cfd1eb65b4866f0b5d1d3e3bf874e8f43211452f86868ecb2efc47c475b8536224457c41758db620b43f0842a8297173c001826481af035c0a5817516e9110e2218b6a8e731d6459444518ab22c5c228471393c6032a386c49311091c0e33286630eb222cc4b18b288de3152c19b887e8dcb0cdc28a45b396d6254c2d944438eb22bb422146dd8a7e14ac52046d387e213244298b5d0bd6028422686c38096040229ec5590a791a3626084cf16e919ce3708c3c8cd728041ae466996d625342d946538eca0c2a323c3f10ff118de5b5852b07e604c21e0cb130782303c32b4627971e1fc44968eb28c4b132c488460b8c3e15dc4ce409b9dc206a2047c09b011d17be0b8816f0f9507ee24081fa8b771ee4399459d96d20b0c462459996d2132420284a88b27013c5b4457596be132445245438a8630722b0ca8d17820bf2292c4c716d1148e16e8d7b05c504e609c8b5c8a37060c335451395222daa082c94317dd03fe07f810487cb0f9428d450b8306311227ec62516bd043e1f2810e88df11bc5b544f3981a2da21edc94d07b505a60b48b6a89d309e43f140798f3601e2174c2e916bd139e50a87ac81972854065401380262da2244cc1916d511ee2928b6a881f103c58c446d89962ab2228cb6b0b3a144a221cb6b0ce630ac28a41d3867e074a21cc08d14e510ae3ea87d2822b091408a4423953a139a0f9c7ed03e510564a98824839307245de426584ca3c021e0ca4516d50eae00e80190d0d0e6e011801f0d0d0e2e13883a50dc90d4629f859317b210aa1a4c66916b90cce7b4881886632f1c5ae43018aae17aa179c23f125d0b7e5eb8b62858f12d416342db98160962166c88916d50afe15485ce851f2fec5b542859172272c3c4426784ce0a1213dc45b175e115a136c0b3053909ae31b86ea84cb3c0c1d987ea82371e2c5768672821709dc3b94109811a189a083c26b06b10416091810702160424082811a8493048c39a422d84fa1b62112ca4f14a2115a10bc269050d084e137842e80f701ec03a8212841f083c5b5421196d62564107ca41185e22ba103caeb14a507f65b48189082612820fdcb69096a0fe43c441d3810e074a0e2cb63096a2c1a0d4cefb16dd0646361847a82ff14fc297867282fb1c4c5b0415d94f6114208fc13303ee02e405788c6823702b426c811f0539044e4d389ad16ed032e43484e8818b2d7409483d7023502d622689dd0ca500de5b08037125d01e638488aa80e72a84147406d888610d2034c27d06b5017e386829c80770a5453e403796c21994331803b09262d6c01b8b5f09e61434036888f00f100ee01b80cb1af613f478b8bdd007601a401d80cb16b627cc47080c1006e2d7c28584f30a1a02441ac835d0242017a034c0690b523bb476c8f7f1bfe0b8c16e8b5f0cba362c6ca8b931b9e2d845ad887d19ea197c68583171b96378c3238b95021e28c400586d707ce1c141e688e116c63a243228e9317861bcc29186b11f4216845a18b3f0df23be44268753141e28cc2cf84011f121ca45f086eb0d7617f4485890d111a20b42f7406980d22d6c060803716be142c279850d111e0d6413783ab100501a65ad80c1006e2d7c091873503f900ee05a8b6300e6031401b8b5f0a1613cc2868bdd007601a4089415b853a09cc276411396c62d845ad80c116be2d2c089814585260992089c299007e17e2034cb610cc61994006801516962f0c10b823b00d212d4231838a818b2d6c01d8a8f090101ce6ff8d7b006e362c5af865d16c233d432f8d0b16b621f418b810f016a3a2c749811307ba3a7c753850d09e62d8c0a280c5171e3bb417182dd1b2a2e4c6e78dcb1bc6191c5ca8a310a462f1477c875300161b5c1f38ead0dde1bdc37f8f17146610040ad815d0d621ad435c8147016a2d8c5b086630cca1d64039415d96c21e2c3a840c596be3acc75a833316962f0c062415b96c200dc4b041479e2e3e840974145818200dc5af8a1903f9044e01b8b5f169602d45b18b610a1a13f4285803716be2f0c279811281e32d6c020812501e102d601b8b5f16c22d6c43e80cb0a1613cc27e850d13ae22b45e8889f178602d45a58113828a031611d888f11f9) (ReplayFast.packedGroup 6 0x1a7c3f785cb103e266c4a283f9078e0f441d383a90a7204e41fc8a8f006e302c0d5851f039a08c411e8243033d08c65ea8203024e08c4226413996be05442a5851f17120bf409c419f8d1a2194254411f8122198c332849301b62d8c19b88ad023e258c34f88d70b95047e01b811f027b10145e7411f81b63a24039824d1bfe0bfc36782dd19ea21f432f8d0b185a373c58a879316c6198c33284930a5e02441f083dd115a26ac36f83471b1a2cbc6e587a7172a234c00586d7078a191474f83df1db237545998b731d263a9c5c78ee1027a09143fe87f5105219ec0cf815716c622b425d852f066e1e8c08f84e913be27345608a9d0ced047e5b188ad0976024433186650926197c060849d00b60404417824b04fa1b644ef89d3136e26f41d384db1262047c130823916ee0ab459d424b8122207c06a8bf2833f37ac27183d707ba0f7c78b8dff19ea21f46858d8d165e3b643228e9f1d563b045a18efb0ea628cc37a85a10b521bec20087930dbe19ec0ab819f0a5e00dc11b8239142e10142a588a50f7a1f940ea84af10ca03ec299419f848a00dc0488a8f0a5e0cdc6e081f90d5a140c35985fd0ff6283c2cf887d1b1a0a941ee86451d3e3c5c5cd85a91db2285c7b48fa11ee23e2c42d87290d7a15fc1b48b830c36067c1d283a906de1a1c7768d7b07f9067e45689b7133614e413783990532302c227844b07dd04f603980db16c60f74060865f162a1e4c3318665092614bc04883e1115a26ac36f8347066e1f2c3ea87d3027a1ea43088bf7134612744de862b0c5a18bc30b85dd068a067c0ef8683022e305c1a7413d8f722d8c45680910a5e0cdc33d863d02ae092c11d813d092207dc281822b082a08ec5b188ad074a0dbc1b5806f079e1cb43958654882b26dc4cd822c87fb18cc3528f9687df014c16a4347905a1c44403863d02ae08ec3d5885703ee18743ea87e9068d093606d8b6307ba22b41f086630cca124c19b8793162a2d7c41686e1049a09462a781cb0d6909365af8aa70c3a1f541a3824d04a21c444498a6887b72f0c5af4365847a090c47b4343847a090c43241ab86da15241bb8a2b024e1134432839c822f2d8c33a865504fa251206dc07301b62d541e68337151e02440838b8918160a644c788af029e136a06dc40516be1b8441686630cca124c3c98b150e0a036c3ea8b5f154e20b43c981ab049a202c3d2829e81b700dc5e74073822e01cc5ad894d06ca01cc547894d16aa1d9c331866517ee104429f84b506860a9436f807901b60a621b2cb150f262d7c370882d0faa1d9c25a83f90cca198c5fb8ae115ce14fc24984bb154e0d944d58be910b22ea4382868e86cb2d7c3c9882d0336146c38781570356119c219434393562eac000827d12e20a62039c117006e1e4c58a8b6313ae108c5ad8a8f080a01cc4a6865f0ece198c3328bf7092614fc5708415097622b44d587b90dbe01e403f89a702ae1b6413e83ef085e12dc25984af05ae1f54122882d16be0d9409381290eca150c1a14365854a2f544ec4343899e0f7c2344203899e11a2039c8b916c610144eb8423022e1e4c58a82030306064c50b8a230dbe01e4384807f02ae14b44a68bf709762a0c57089a70db209f41f7842f096e0b5c3e387d50e4a20a403985e684072d8c20a89aa83772a9c4168672822f2a944a681170a7e24c208bc3f9018200dc0e5854f0a3e0d041a1865f07b62d6c1fe8b5f0dc220b458a89550cca198c3c98aa7022e2d7c55386e1105a072c5ad81bb0cc6197c05180c1096a13745ad80370396153c28f834306820d942fd84b516b6072c0dd8203003a09cc310420396be1b8441683e116b61e4c226829d0082229c1e788d70e3622d4152851b0e1e0a6415c85d30406040226ec6810ace016c08e882f02b5045e5b18415150626ac388880707c2137415c805b0406045a340cb2d00b6159a1fec3fd16ba0d245aa83e11649057e01b8c38829f053c0af84130d01243e5ad8021003e11344e44771866e1dc245fceed109906760cf819d105a1b8445f48a9896e12d434247fb9db2166e3748b58894b181c2524219921e2e3a047c2190752023a273c8ad12c6139a2bec037082214bc2be41f596d615ac2ca405d80ba259a098cb6b0a5a0fcc0e5813083572a9c0d588a9162a1b8440581f5049a166c53446b58a5e131401b84050a3d134e5c78b4516421ad21f1c3e309a611a2286c50d11721fec4e549bf8d6626c61d5893516f5042e1e6810a935b25fc5c447ed85222992192cb6b06491d765b18a970eb91cde3f68736868f124424e8aa70b8e0d1a4d3c4e9180a15924cfc1710dc226762028c1a89bf2dac26f8c311645261e0b3846508a916ee5b0894b0cc116c651f888c8437024410d4181830a060454b85b10b7504fe6908d1f027d260e13b84b507e20e74276843d1605229619b88a4928f2dac4a38a42930314b42444241848211a24bfc3cd020d25ee290857292eb2d7c6c5865d125525865798b9492bb257429784c48a3308fc48444c58a322f7427c44bd897a13145ba495387c227ec5a649498cf6055c2af85fe91e323c41cb4941873e116a15fc2bf04c9044e0898f0092070a2c231827a8de7256419d89028ddf1bbc3798b211d551d5e2a58ab884d309a440f46a796d213443d645c985fe1a9a274c923124213a42e487569267))))) (q (q (q (ReplayFast.packedGroup 6 0x37040c58d7b05c625d46e48b5f0cba362c2e4869f0bea1ac474a802f005217e416f40eb854200bc0758209032200b408c802900620f22120cf690b361ba45078f111ee22e9a10dc3e1150504662fa8b5b02322d845b5894d041b198c2b9411987e20462104cb6110262dac2fa84b3095e123c075894d005200bc11d8b5d02ce06445ad802d054209ec33185730aae191c1208209041a086c59d40eb84f62dac4a682a116c2062c5af86630ae605f436a882d1baa3da4014802f0476204c2fa8b5d02ce06446ff8d7b05c625d42998dc115e62e541a38dc90cba362c67a85c90d3e16cc3588e950b321bdc5ad887d1a163f2c07584b7139612d4247886b1f422d8c7448b7b0be2275c322863909a60f2c16b85dd1dc61bec77d86471e1e05c41ec87d506662c5c38683fe81d700a4017823b16c22dac0c58b5f02fa17d45ae8167129a0a8433185730bfe0fc436a882d032210c41aa80ea87930f845b5894d16b62a0c38e427b805200bc11d85f516ba2d6c092873e81d717fc218827d151a056c14e8b6301d6275c456845b08ae1b642ac81710faa12420b3cb5b0246307a08ccb5d0232049409185ff086209ec075844d02ce155c22c41919bfe35ec171818b12ea14cc5b088131b822bcc5ca83471b922d7c32e8d8b0b921a7c2d985f50d623a542cc86f7005e00a4008800f092a122c7d08b610bea2d745ad823b111e17e439f890f13e22d8c7448b3f0c7217741e487d30322131a3e9c1250a761f2a01ec119007a04720c8cf17079e2dac7e585fd0a723b8c3868eed1df61d4c1ff8a0f0b521be420086a10322139c4d547cb951a2b523decb6b032226a23d5c09111b11ce639c8b6a8f4b132432347a396b60de407b8151008628d23c3c2ad1b822bca2a7ce930a9d1d9614d89e3112e25ba35ac3370d69105e0b58409082e141a324c9c31ee23e24170885b0c91120e2968482829b003c3be814c8eab3a5431c474f97fa080a241cb89088e120a392c339157512965b4896917ba1292250c40b094213245b4438d818e0e32388c4c9153d1c3e434875482fb06340be8b5e8e1b3bb45b247039596282237bc6c909ca174a377c2950aae0f7456146cf8cba2f9c5c241a98c722cfc30b8ee11efe06a2363c7a117091b065f1861709c91ae64bc8ed880c3018459842f18fa20bc43e646ad8e0a181c3fc46ab96ba049436146a987e210c2102c8ff11e61a120f6c1ed040a1f3217fc2ff17262d0453085c88d4b1acc3438b848d3f296c34acabd0a9218ce10e86328d1f35ec16544079af6146a148c4070522221a346cb69099207f2341cb5f037e25da340c6c716c50e562a58295072919de19b82508ce70cdc2a58b890d69196e5b5854b0a2d192e32d886284830f7c12044d987c227cc3ab432f80b20cba227c87713ae1a120d7c1af16bd0fbe1f781bf035f06bc26c81650096136a1f7cb5f066a1a5414c844f07dd18ce6ea8b848c5f20b43e5462d96c201ca315cddd173d188651b8a3d0af10c564a68b6b0a5a0c52165c2cb17262d045308be68c3b35ec285434787d60d1a30bcec3168517767618bc48ba73b0c37b45cb9d822f121e5c3cb0d7116ce51886ee8b3328c4756457d91a61bba2a7c8d31d590ee66fa83b88a9337d45b945238a4637322a1c5231b9d002e291800a85bb0b746e6453385ba373a28fc2dd00150c5e18b86aa8a370c5c356450b862e372a17fc2ff0d51138e17f86ce85970b2c35441bb8e0a06ea26ec2b71305133e3818b6a8507063431e427f84fe098c1418b630aca22b436c43c187822daa262c95d16d512ee3868b6a895b0adc25643e58e9e2d820fdc1fb16d105d63c38174870f0f941c3434f869e2d820a7c189029d11a63258b62840f081c5b544678b322da208dc11b16d5112e57887f088670cdc42a424984922d6a20acaf7102d100e56d8b6a833306642d943fd8fd62daa1ccc4c516d50ae646788cd0e65093667a865f049737fc17f86cf05ba30b412682e50efe2e5415c89290495032e458895701950d3e6ff852305fe30b412682e5172a0ae41a7416182c20dae61682fe82c305845b08dff0a4609341728b95057233d41a7c65f049736345ae8d0b10fa2cba115cdff0a46375411582ff05ca30b4125416196c205821a3c6d712c20b92125c24b17290b4e16586ce8573373c6e587a6855b375432788ea84c31dfc0c987090d82142a126c00b1b9e1b5a125cdcf1bc220d207cc44d01f108c62918dc10016373436b422b9baa002c37186d70c9e37046e642198a961b4a101c95116c507ce74f81ab9d4e08620cfcf690df628943ff833282a32d6c1e980f2823f0f845154115880625c206dc07f092101ce4978b6916b61e4c58a80c10cbe198c33284930a5e024408f80db13561b7c0a880c100e6036c4d586df023e2a3c29786630cca124c32f83370f262c540cf82eb142e10143dc8079035617140ab8a8f033e281c15280910a5e0cdc01b8949053a12cc2578115057207dc281823b046e18f4122820301f623dc625835c82a32d7c0a8882d154e1c4440382d31016055c02d811d105e0f6c31e823b10ae07dc0f9861c8357197c060882f009628ac41c8100822b08ac06387d30f9e084c4f58114833f0cdc1a4857c827308ac3e940db823e01cc06086630cca124c32f80db16c600dc458896300020244297833709ce) (q (ReplayFast.packedGroup 6 0x2422009c4570396115c03783e910262d8c3668181073e004c35080b080272da4202859d1546004c2028168873f2d6c5ae85950122099c5b48337052a152c1ee8395080a1674268843b02ba199c1cf866f03ba018449e43e996d201bc5ad845716ba2d542c9848a80df0fa45b1806f0d522da4202854b066e0bb21f4c44707d1122e0e68441135907ee21e81fa888f01bc1738b5b16ba2da4202868d16aa01bc331854b088e2bfc17642e797a22d8a037c6cd1026115c6bd806f05ce01bc1f4c33716b62d7422b8b6916aa26b2173cb63152e06043098eed0b523a7c6858cf516b6138c3478533055a24547448ae50a3e1b5c1f3857d16c6191436486f91db22f8c77c8f0f16d22d746c686911d263a9c5c7884d07fe100419b864f1baa21f47d084050a961bc40eb82ed08721a1c34582030d760fa42cf8f170dd63dcc7c5872917be3dfc133ca170c3501be5b484570d822da45ae8b5b16aa204c22b805b17861e545b484950506091434684470a96132420281e3039e07745c481690916099c3c182930ece1e24173815d018201ba360cb63115a275c43b86d911da2edc5b1840512722a0a2e7ced90b522c02089c5cf0ed6044a20ac9df08291a2e357868a875f2e1c1d789291b191afe3da829885e31dfc30f87db05e1115e5b484568d5322b438781190d410bae17587648d431dfc57689a28d2333d417f8b5b10fa142c48446699d4e17c231ccbfd1d29189e2698ee082832c7c0a0461b8a422bb45e942218f160882309c741122d0aa615481b90ef517ee4a38ed90b423f2c4a3819f1db22f8a2f8cb8f0bb9169e4e2847c8b371afc02f453182621e1a0f3c1e70b9d14761578b7689cf09dc2958076887b0f34043843c86533a4c19441c596c609dc1b081c5058e01dc4fe4499970e296a0f3c76d0225077e0f381df0e610ca62cc86c0827f3a2c5b18d0b16ba35ec5c786271d663ad409f86af065224b43d0449596d21014309448b91961202244cb6b0a96101428e411b96d6284c08d447b97063e8430d436184ee14ac1b0447996d6046c2c189650eb110f613b852b06b1025e5ae80970246169a21dc54b0eea116a201c3cf13990f2603d85fa85bf26045b5424193fe19c2018c5ff0d5100be4a68adc805b00b40148031079100b62fa8d0b16ba37fc0c58b5f1af60b8c4ba853303522e546c5800b0dae0f9c0be85c9028e16cc0178ed90b422d8421d888f0b5203ac19b852d1b8200b41fc8f690cba20b43168b5b19ea0d547e684890b8a2b5c43e8e9505be375474485991dc218e430b86fb1df63c3c1ec82410c5a0fe43ca865a848318f411d832715de3c5c7d083ed048100be2fa8b6108f200a4017818b02fa00b407584030f2a072c2fc8b5f0dc220b4407881b13ae22b4553853110821b54348830b10121c9c3ea8b090ca9100e23c8b5b005200bc21d8b5d047603ac296802d07f218b4201856d0ad6123c59a8b5b066e1cfc23d843c88f3062c5af80eb0cda115e35a854a887b113447c827508f210c221dc18b07b506a65798bc31b81051e32e8b87032100b678b8fa100622d6c014802d0e3a3b646bd82e3031625d42998b5f0cba362c67a85c9170e1e9c00586d71bfe2e541f381471f9a16147b485f516ba342c1aa887d021e16cc74a85a10b3206a41c0cad71d11064632e8dff178610ea016cd7b05c6062c4ba853316be19746c58cf50b922e1c3d3800b0dae37fc5ca83e716b6051c7e6858501d60fe47b4802f005a00a4018819109323c5c7d083c90bea2d74685835510fa043c2d98e950b321bdc3228bd11dda115c16f8b8f1d4e3a7c14a8aa907ba0c44596843c832300a401883c9031603ac5b083810321115e7bf85cb16e110ee6e0869e8797166c50743c996b61c721c0c3f90a5a24e44eb88ad16be20b44cf89cd121624342b341919bfe35ec171818b12ea14cc5af865d1b1617245c387a7172a002c36b83e71786370434f85b3028e16147bf80eb1ed23a7c322869b0d9206441aa8e9517a23e847e68f17087506461fc852d12722caa0a3c0eb005e00b4014817d16b606442a586b50f2a17d45ae86f10702062c5af8d8b01d606442fa83551bfe35ec17189750a66197467a85c9170e1e9c5ca800b0dae0f9c6858b5b16ba21f408785b3006200a438e86450b5214ac77683f91ed211941d086411d123a7c7498ae51d4e1bdc5c786f90bba3be478783d90406051a1c0c44d0e7e0e0408043558cba37fc6bd8bc30d6106460c58b5f005e00a44ac8b4b03210cce4f988e085af151c2a08b7481d7062c5af8b6b01d62d2a13dc3d916cd03ae5b08b6b0f2637fc6bd82e3031625d42998b61102637045798b95068e37245af865d1b16172434f85b316d63f2c0178029054217d43588e950b321bdc075827b05ae2dac4ac819193e6064216bceed05ae2d84334866285af17e42d48b631d120b7c37c86391dc217744268f171f423bec3a983ff141e100435084e70f7906460c88b5a84f72d845b58ed9040e066408cca1d135503ae08c8f69005200bc5b0881316d6062c5af85f51bfe35ec17189750a6637045798b95068e372432e8d8b0b921a7c2d986b11d2a166437b8b5b1f9600c40758ed9111e1c7477089f10c8a0f3c5f18f170ade3bec45f86ff0ea6283c51283ff04133dc44e18fa11145064644788e113e104666ff8b611026) (ReplayFast.packedGroup 6 0x19145f2427b96ba21f46858687075e33d20afc1870f1615145b4803704c21484106412f89920fc44298a0716ba0a5402c84cd0b862d4c191831d053900be2fa8b5d030e00bc4a6812f089e061c5b48b5b02be2534366878b0a8a204c24a818d0506198c5ab87bf14ba2a3c0008c0a825f2da40c3878b16b62d744a683f102be37fc68582d3064236343478533055a2e54115887d009e3a7c5788dd51ed216141428f17175233d430e87690b661a6c0978b6916b62d740af802f07e212d45aa84c9095607f415d8482825f3f2c5218a8509be2c147d08f7f05be35ec13d402f830e1e2c5b184230a8a25344568a830cc60bb40178a9716ae05a42d188e30b9a11cc3dc402f9d1237fc5ad8b5d10fa0c846c6818719ea342c169868f0c3a1da47498b69009e3a7c29982ad172a2b945b188c509ca08ac2be86450d92116478b8a3308023bb41808ef9129a2a0c1f080c1140e0fc40178dd50bd61a1c7d0812e85db15642a58b22825f04bc6bd874e82bf17d45b48187006e1e2c4a68a39073e37fc68582d3064236343478533055a2e540c38b69006e2d6c5ae894d14862c140af8f7f15e22a1443e822b1f96013c74f8dd51ed216146bd8f1719ea3e8428587690b661a6c16f8a8313de09ea16fce9f0d363a2c74986f71d4e116409f8a2509ca2db213dc42304f6178c31c42898cce0a2212ac4db0669094614e828d1281046e01b811a805f1e2c58a8af1005e288413089aa83c733d430e418796d22dac19b825116d60cdc0c38b6916d610142a582ec830f2dac19b8b6916d62d6c2fa8b5d030e2d543da867283c32dac29684f8836f36341a141af899206240b58682830f2dac190822b1bfe2da42fa8d0b05a61a3c29982ad172a3a242be8b630efe2d7478b856d10262d6c776839507463b642d481af0b421be474f86450d8e2b945f18ef91e1e0b7c5b58b69072a0c842fa8b5d0ada14ac2b584050a96132420781e1030e0fd419a826f093e12343418445086d061e5ad8b6916d617d45ae89c5142e0c842a586b50a561bc45b18a970ad615b420284c9151e07840eb81e303ba19cc605843907de08f44d5832710f621d414e89bd04aa05940c381b710921a0c27d888285bf2da45b58e8916c610147e68dff1dda35ec6018fa1170e0b7c4128e930d410e8e5b18a9716d22dac2fa8b5d0ad615b4202854b09921abc4298933115a0c940f181dd0f4603021cacb6b064208ac6ff8b690bea342c1698d8d0d1e14cc1568b951d1215f45b18b5b16ba1dfc78b856d10263f347768f69072a3da4190822b1bfe2da42fa8d0b05a636343478533055a2e54744857d16c62d6c5ae887d1e2e3f34776804f1d3e191457286c919ea18743b48e9308b2231451284e5146608245078b6504062d745b586f116d6152c35a8b5d10fa342c20281d70872122a1caced90b52168437c8a25035e3a7c32286c715ca2f8c77c8f0f14660824507884d118a3a4c1a1c06f037f35ec5f341af8ad615b4202854b09920e544dd83fb074e0e8c0df8c0b035e25dc122834302d618f4144896889171a1c1bbcd7b0d310db63dc863c829f33d44ea4107879a2dac19b8b5d16aa2f74297848b07162a3c08380910a2e0a644da814f06da0ddc2268a2b01811b565ae887d1a16101a27ccb6b09f207840678b888d8f0cdc29585c507560e6c11683d110051b0636386b2845b2d8c45683371b3a0eac1cd87a10d0e06fc3b8891f011a268411646af942e1e344d546a39d26283c350c8c51099172e1ef8c3e84f719144628eed0d92172c2728ef914661bf413d42df85be1da234ccbfd05be3752312cd8d021d186e78b8a0e865f0cbc5ae40b1908a24d405844e59dda1d4c1808ef888b33bb42d486f88603172c27285dc84933bb477087530fcd05b6296861b02b5035e74f869b07d1014e5ad83cd16ba08fc05180c50d56155c0b784c308b2214c18085ff09b6014c1248a47087202341ef816d01ae14d20b6c3390e4a0df43db816c86032d7411f86ab0602028c2ab809712a60a744c38853052e18921fbc3f70f651a2e19d86e48c7f09143554035809600d408041ab9d2a06aa30dc52d151917965ff88368b9b2034614457b8046008438141a38342068c40a44cf8032006c38144a187e62aa444440ff802603fc2508b6902fa204c5b586cd15da1e2c141896312ca151452e87bf08f11286009844f96d62bb43c58515073d111e2c183f10ab2279221dc83f0c8d0fa65f18bff065103fe32f801301fe2da45b5878b00b62d7417487490e8a17342f285210d3226aa1b3c421134903fe07f865e85ab021c24040ff85aa004c26786cd10262dac1088aed0f162d6c02d890716d2198c07f8b63030211cc23c829b0f7216e44e742d580262dac08d821107d216a476c8eed1e2e3a7c67a84e316b60dac29982ad16ba21f4685851f1baa193c3718aed0f163f2c02d8d7b10261b345b4850b1f4213246ee8b9f07ce133c6c680ff16c63a2432288ad082a06042bd8ae517c611e42d08ef90df62c145888f0f104a22fc5c78ea71d261a8c28c86af05aa178c0b889d313de16e429089cc81ff13245b58b5d09422d5431f87b50a2a2a543928299138a258c4b2887f013e1ee41b380ff176a040208dcb6b162a046a1f4cb6b0f162534103839f8d3204620b4c44f16c502c654086868027004c32f406f970e))) (q (ReplayFast.packedGroup 6 0x2da4129887d1a16142c0a683e70dea16843548fcd0efe37546c688ad13e63e8440986cd03022a5c20a8f170e7607a434880d7049215b41f285cd1062079c13d82b9139a278c1528b6904a63c5c0828fa1005e2f4467a8d8d1baa1aa47e68ed91d3e19146bd82e305fe14cc156851f0dae21f4685850b029a0f9c37a85a110262a5c36681e90d22035c124856d07ca20c439d84150efe17340f3827b16aa0f3412287330086030420284c908820114017810517a22da41298f171f4233d46c68dd50d523f3476c8e9f0c8a35ec17182ff0a660ab428f86d710fa342c285814d07ce1bd42d08813152e1b340f4869101ae09242b683e510621cec20a877f0b9a079c13d8b5508820914060873313e6060424f805100b60d1461185df031e2acc130418f80862da420288ad1192096448d8267181501460178bd116d2062c2208ed91d3e19146bd82e319ea0bfc29982ad0a3e1b5c43e8d0b0a1605341f386f50b42363434880d70df603046ea8405099222b44f98fa11e2e08947448e93118a3b8477d8753104a1fec2fe81fb1b3a07c42a5818f13c901160db825909020a64112821700a2113414e804501e909ee37d8ed91af63a2474988c51dc23bec3a988250ff617f40fd86c684cf0a5c3c2426184ba11b212cc3cd010e263c07a812306bd089602188130e761dfc5b484c9005e2f4445689f3079a0ae446489cd123220844c6898b052e222c12e846d0f0a1f8455782990f9e16b40438171055203d4112844c849300bc08286a90b29078e3f181e284432dac5b484050b3a2dac5b4867283c718240e981e2843f2da4465879b169a1eb40b880a500d61144450420d915a2dac20287db041a248c49085650aee2c2c2cb82ae841b2dac22084050d0a082613e840d18810776048864303ba1f0a0fdcb5d10fa342c6ff8bfc83e321143d081a109e904160828b6883c71dd43f6829883731fec77d87530dfe20920dbc165037225da082c02f020a08420cfc2d713c9041653a819f16c60414129856b0ada10145aa80c1171206dc0b5840903de07c41bc881913d906de5478298833f067c24a8b62833f29d45b1819f04a606be5aa8b88833f2d8c3da8c0b0312094c4e28b6316aa02145fa418792761d1c14e41058efe0412083c56b0ada0cdc0c3809f020d061e14c81af0a5e266a083c08705460cfc2788358820b061c5b1802f0442041432f8106827f3a7c7538cf5027d061e2a286630f621b343c6829b0f7229aa082c02f04422dac5b1849503161a340af8105005d057e22081fa820b285c0828a1717d105366ea864f0c5504be5b1827705f1031625784c10951022613e842e805f2da41f8802f16d2057c536816f0aae13245ad8a6f0bea2d740a681890316302c4e287250111028e5ae80a30da6031419883a9011a0df4097858a829b2d744f282f3186605340b1c6ab01810536226808f053904be1e8821e80a714a4029411b87e2155c14684630e2101be209814c805f17d40c3878b0a8a01bc5768813025e061c5ad8b5d005e046c3c5854500de099c048881316d2152c219852b066e03040eb84390da6091414183f109920d9c25483d1095e10941b2412f88f2198c39c8759025d01be5ad802f15ae01bc2a58fcb02be00bc76c8b5b16ba046c1158dff1a160b4c3478533055a2e54744857d0b4221f42d48eed19ea18743b483291e2e3e840cf406f805e16a47768ed916b62d741158dff1a160b4c3478533055a2e54744857d0b421be45b18f6910fa01bc7e5816307ba0a1478b8ef9144a33d4787861d14661da4351820882c701bc7e5815f16d20fc42f58f7f005e16a47768ed9030e2d6c5ae811b178608ac6ff8d0b05a636343478533055a2e54744857d0b421be45b185851ed221f46ea878b0182281c13d8cf50d0e1da474983291f423be46bd824917fa2cfa037c16316b600bc5ae811b16d213242e5815f0d8e3dfc2d48eed1db22f0c1158dff1a160b4c6c6868f0a660ab45ca8e890afa168437c8b630b0a3da41ee82851e2e33d477c8a2513aa3c3c38c806f14663a4c4e188c51f1221347cc8a0f1ee20b8431d857f06d211ea0b1cb6909920fc40af8853030e2d6c5ae88130f161d5c0b18283034b030431f416396b600bc5ae811b16d213242e5815f0d8e3dfc2d48eed1db22f0c1158dff1a160b4c3478533055a2e54744857d0b421be45b185851ed206dc74983291f42096477c82891e1e23141ec884d0c361c641ff864882bf061c3c5854504c21484106818700e504be4b185bb0f72273a08dcb5b005e2b5c5b48187006e2d6c3c58545025e2bb408d84790ab2057c0c38b69006e04bc7d0811b1e2e00bc2d48eed1db208ac6ff8d0b05a61a3c29982ad172a3a242be85a10df22d8c7e58b5b16ba21f41428ef91e1e209442688c51d261da40f1415f96ba01641ee84c907e2214c2f5844d07f60b7c5ae84c907e2214c2f5844d052a0f7402c81a508b602f40b584190cde129a097cf17005e16a47768ed9045637fc68582d30d1e14cc1568b951d1215f42d086f916d2061c01b8fcb16b63da42c28a2502be3dfc38c8fa10d123e647c489c314663c3c77c83290ed20a1418e83fb16ba0f741f884c90bd6118c4f0855307ee058c24684af138a04ba18ec1870f162d6c0608b5d07ba09ee685868f140e09ea16fc0bd18150a167448b631d3e) (q (ReplayFast.packedGroup 6 0x91c7cc825884bb08247cc836904b31af40fd424f8b3e1c7a125c59f1f1509264e1871e846b270c7c542259df21bf2110cef91e21087e28f86e2842f147c36b400b80161b5a106c3eb0dad08267e5872e83f73f2c30041f39f9a1cba0f6cfcd0d9507a67e6860083cf0a3c22341e385b62da20efc66f16d107763bf85cc8373092c5b041b7850209fa0d0c9590989066e0c9819b0e0d06665768350831f063418b4185830a06620c6c2ff0a1506060428536829714b413b8091071e2c341ce853503de04dc50c85368263135c2cd411384de1df2082c5a10df5037e24e84cb1235032e5b58b17128d02d609582aa812720a41b640518cbe030453840458a8e090c1f140138cb22e12004cbc3005e0844082802f0012032c50b89aa80132da4004801303c6094a009cb690012041436680130e12094c4d58001152e02d408288130d9a060401780130e122da4028877f012626ac43480010cc61754060818d0012094c02c84d1152e1c5c0db804509a206340db856b0ada1c2402c84050eee12140d68b55056e05ac0d082f50949011602284d1009e00bc4f9870913c623845aa82b7094a0bbc08340458cea0114308828b085605c411a81ad0eba070430c40b58e6e010c0ba86728127004c3fe4051820a204c3668181005e004c38489e316d200243dd82c10efe002408288130d9a060401782210cc62c5c5ab4045952e121433a8611085605c411a89010eba15643e2401396d200241298813020a1b3432f80c10e7601642028045002615b42b583e5048a308c0dc4045805e0414456866316d200241298813152e1b34399804302ea1dfc060865f03d21cec02c8405009e13440c08415008a15b42b583e50b9a09144188c231196052c028888b11221f8414d809313a60f3c06f8559016a229a06fc6cd03d21f8406f86cd03d21f8430f84491312093c3b6851c81bf1f3c06f4093852e232c220856d13e610144e688e9131a262c13e87cf081a05c45338299118e13ac2a08087038606f40c74051906222b433189f310261dfc060865f0d9a1cec20a8051012626f409840938d5222b44f98813152e1b34399804303d21cec5b489cd012620c454b8415123e18442b280df0d9a1dfc4098af50f5e2c2c3e781ed130a093c1574093848a2da40a5833b106222b44f98b69152e24741308aaf060e1a1413e8873081a1f8404980df82e22672028c8ad0cc627cc40986cd0e761dfc0c0841513c604c438d40459026044c4188051020a204c366802f152e2da4004804f080a167412980590226091446584410d521ccc021804503ba0f3c06f41dd805e094c02c82451196110408286a9080a2a5c474820880a300245b484050b3a041401786a9115a27cc4098a970d9a1ccc0218253030207745b48009009e10142ce82a5088200bc08288ad0d5227cc4098a970d9a1ccc021877f03d2094c26884150b9a0114028891d123e23043088565139a0834585824f10de0abc36889850f9d07764f1840301bd06e62a58933150d068622088ad0cc627cc4f1829b08061c6c0008299010e03d422680b509d629320c7c88306b105d602c818b0586310a049c77f0d9a204c4a58a290f5e2e2404984c50ab207b20a5c405079a0adc15a8299010e263c07a847d0252049c05a831304e212c4181413193a621b448e825d04c21f5c5bb8aaf15ea2c2c18387af0c16024a089c77f0c7903fe187821e81bf1dfc409863d03ba09140c4889c80a32da420280510882101454b8205041101461e781dc808b2da4202832d079a0bbc3d5400996d2041440986cd03022a5c01789f3115a198c02280090ac60c2438286130b8216dc39d84f50e86068426484051222037c14b829b09c205d2004c02f020a198c40986cd030200243d882ea808b2dac3c584428013197c08288130d9a2a5c01789f3115a2da420284c90012138414b805102de15344f285d103022d7411f8045031a1c243568575030e24ec4f1805b054e11d438d891909ea23043b782350cfd01160048b69005e041420284c909c20a5c4098a970d9a1ccc39d89f3115a01440c0877f0d5218f4418818f1182273419d81308013197c129887d020a00bc3548fcd1af60b8c67a82ff0a660ab46ea8d8d0a3e1b5c5e88ed913e6191474f8fa110261b340c08a971e2e342c285814d07ce1bd42d080450e12278c38d8dff0ed2035c0dc810510261b3454b802f13e622b433180450f7222440288b69001215b45e88ed91af60b8c67a82ff0a660ab4129887d1a16142c0a681810e12278c6ff876901ae1ff438d818d1d3e191428f86d707ce1bd42d086a91f9a1dfc6ea84c9082a3c5c38b81b701fe09e41318b1d0f8a163c27a829f068a00142eb85db0b5a18a43bd834b038210ac14e87df087103fe6c688ad13e63e840c789231186044c13d4009805e04145e88ed91af60b8c67a82ff0a660ab45b4825310fa342c285814d008a27cc40986cd03021c244f18dff0ed2035c3fe871b115a198c3dc8891031a3a7c322851f0dae0f9c37a85a10d523f343bf8dd5099236347d08a971e2e03fc24a891901be23043088731085606dc11a834b029618c413d8ab5001209820dccd9f0e6e07ec4678e95040607cc77181b8831f246448d83450bc20982028c92503be2462022c02f020a2f4476c8e9f0c8a35ec1718cf505fe14cc156851f0dae) (ReplayFast.packedGroup 6 0x33d40dc86f50b4237fc03382f31a160b4c5ae887d0d1e14cc4f988ad018200245b483f11ed23dfc2c284c901360cdc78b8fa1014600841d980970df2016c6bd8a251806063438c87a704122e5412381fb0d7a3e6453f8a331002035c053807a81472da403384c902de028c32340a7926a07c2036c0030a8a00bc4ac806d014e032633183c0814f000c0178b6900ce05bc26489f312b2238421d80a385e6058a036c003005e019c17989f312b203044708b6907e201cc26485d108ca1aac401406780da000c017895900ce29043c58b171526002436e8d0b05a62d7443e8cf50d1e14cc15680c10c8a3a7c5b483f11db23da46ff81b90a8a2e5437a8fa10b4218743b480d71e2e198c2498f7f0b0a132404d82211dc223147498e89096a09dc0cc869d073a118c226809103de0de204dcb5d070a0dfc1c185eb10a62eca036c003005e25640338a410f162c5c54980090dba342c1698b5d10fa33d43478533055a27cc47086451d3e2da41f888131db23da46ff81b90a8a2e5437a85a10c3a1da406b8fa10cc6124c7bf858501463c5c2b7806d1d123a4c462809a80db132425a82770332233c466869d094e01dc1ce84ed02ae118c16782d9089a012c03640a396d2000c017878b162e019c54985450cc6124c26489590dba27cc06088e107e2204c141824510a61aac440406f896a126c16a878880cf0cdc001802f0ade01cc4ac86dd13e60304470883f04fe26da001c5f516d600245b483f90a56019c268800316c60f341d082b7038a0cfc19e8c0b0e79000e0338c150005011e33789c5053205d40238043053a09d440e813707760ed4217886502ae06f439b4003805e27cc017877f16d6204c001806f048a18f42a287090cc617544f18403066e20fa037c06700062d740918059189901ae0c48021003e00645ae85a71815000e5b5833700de00bc58f877f16ba019c5b484d10012204c0358245047a090c14181410f8a18f4384870b13c6030433189ab0baa00044e680a30192000c092829f10c2029a064cb6b0ad6100c5e18b6b07f214ac40188d50e8e157c25780fb136d01ae0b18b6916d62f0c5ae806700b2134429580c916d614ac5b4806716ba016401780df16d203040c4818b00ce26cc035832e81bf01fc1cc40c9815a171414e40a794ae029450240a396d60fe42ce846e80fb01f44cb407f96ba0f741c98b4c80f737fc0c681910c4901b603881c10e61019e01789f300de2d745b5800916d20fe4295881300ce074c11f816f0a9a01b419d833d11c2302c03d87950efa2d543f18b630e0a041c4ca407b80f6302c0b7823f005e27cc44d88ad01be273445d8bc313e6226c3f182e90532016c15280a30ab901ee5b184b504ee0e8403d811302b501b65b580670a9a2d740e98b6900120fe4264806f0a5618dc59c879503a201fc605849f091e01b203fc0a716c615140b7823f005e27cc44d88ad0cc6037c06487e305d2039c14c805b054e00042ae84910f720a6c52a807e81cf05bc11f84c912761f8c2ba85ff05321c4410980e704de0a1c1364113808206cc17b407b811a01ec1ab41078e9618f2064c9950e961d42033cb6b066e019a051ca550eb5019e5ae8b6b0a56019c60081d70871019e0518b69099200242c28e9f00de342c1698b5d10fa2dac1fc8f170a563b647b48fa100ce191434785330a6203242b6856b1bfe2f0c1158cf5172a363437a861d0b42242406b80a71d123a4c4628ee10b52171411686fb17962894519824903e6091c0f486bd1f3208d47b88a110dd217f41bb40c996d62da40ac40a796d60fe429584b5161e10f458684a7087e12040538398814700245b4806f16d60fe429581fd093e123c0368b6916d6062c339406d84de01b43bc406f96ba2dac5b483f90a5600bc26480a30e121c2c303870513c6032411f816f0a9a174449d87e30bfe27cc470808d020e0cf4220877d00de01ec20d835681932dac19b80c8820f2dac2958637022601da064c0a30c0e2da4064802f0e161c244f181fd16d613245ae89f311c203042508107058623420fecb6b02b314ac2444133858221e2083c56b0ada2d7402c84c907f2152c33383dd1366214c49980bc81932dac19b802f13e6028c385870913c623845ae8b6b026600bc051870b0e12278c68582d30e0a3e8400485851efe2d7443e8f171ed21a3c299853119ea18744848595135600040648b6916d600bc4f988e104ee2d54083413396c6139c03340c98c8a3754169864f043e05341f382591d3e1a6c3648ed901ae3a2474988c50b523b8437d8bcb04f1028e5b5833716d603245ae8b6907f214ac59c80c1099213842a6816f098608fc2e8846513ca11342b680a281932dac19b8b6b05021dfc5b48b5d07f200bc4f980c10a8a152c41f8a07087223841c487df13c6264c4c88a9b0f9d01f62ff829d015a04cc247855e80cf2da42648b6b00120fe42958b63079a12d413b8b0f06c210f441184ed161a0aec240804102b2117c60581fd00fa0bdc2b6856b0656019c5e180c885032dac5b4877f1026030431e8245043109fe1f98b5d0a960dd41bd836f0bd228ac09285fe84f3289413c427b96ba0234091858b00ea2ed450f42798e3228cc44c425d8e420972133c2491131098e124858484c33dc411a42599d3e1bd45ff857c8443089477a8a2504421c64519820914fe)))) (q (q (ReplayFast.packedGroup 6 0xfe40608b6311c209dc08a806680a301445b48003005e0fc42648b5d01961744270846508c61134060805280a300bc00180cb0efe37545b4800907e22f445b185931d3e2d745aa84b5049a3a2c78b84c91f42342c169887d0c9a3da44098cf50d1e14cc15680c100b6091414187511bfe119c6c68b9504b22b9430e851900a1016e5ae8b69000600bc5e88b63096a1dfc06080cb00b6119c17682190246281c0808389032e240202dcd0b05a62d7443e802f000633d43478533055a204c3bf8dd516d200241f88bd116c6164c74f8b55049a3a2c78b84c91f4219347b48dff14062e546c6825915ca18743b480519d261bdc02d86fb144a0144519880101360bb40f0406796c62d74220814a80b73a2c7498e9f15ca04fc180405387120cc2028cf691efe161413340478a5614d2001c65f000600bc02d8009008e2d8c13b83cd00061e2c017895916d20fc4264806b05e6014c15b8903058e014426e853d0141014e035816f00061e2c1798b690992011c5b184b5005e0fc45ae895900a614ec004804716c609dc01780030f162da41f884b51d163a7c6ff8d0b05a635ec165853316ba21f467a818d0f4e2e5457281610afa204c0be80c116aa06240338283079a256458b81dd106229045748ae30f8201b424f8725104501b60048277005e0fc425a839d086a3e8426483cd0f1201bc78b8481013617ec043898f0785014e2548467094e030445c806d0a7e155c0f38a6f08ca1134029406d818205bc17984c90012011c5b184b507e209dc1e68bc316ba10d4231839d089a24ec2ba81870212291c39a835702f205cc06c885e80d72da42648009008e2d8c25a802f00061e2c1f88dff0b0a3dfc13b8161079a3a2c68582d316ba21f44ac88131db23da46ea86dd178610d46c6845f00d6091406082831f421cf4254846719ea3c5c347861d0a661e9c0a685190afa0ca474985a1027e3b84110809b06ca01fc0b980f080d72d74004804716c609dc017800316d20fc425a89590dba10d4231839d089a0f3403584dd011a03041ab8075143d01ae5ae8009008e2d8c13b802f00061e2c5b483f1096a256436e843508c60e742268b17079a01ac5b48fa116ba00240238b6304ee00bc00183f1096a256436e843508c60e742268bc31b1a37542648b551bfe16147bf8161079a3a2c68582d310fa3b647b481891af6030467a82cb031a14cc3d3814d0ed215f41948e930b4204fc77080670202012c2ff8077013601ea035c4670182160c080804b0212112a033c03702bd011e0018047005e016e2a289590cc6019a023c05b182a000c01780090b0a3dfc5b4805b09a20fc468582d316ba21f476c8f691bfe08ac0238097076601b401b8f1719ea1a3c30e8fa10a661e9c0a687690b66168403e8003005e2c5c3c5895916d200dc2c18a9316ba048c2a2805b10260a0c03580c10cc609140008a1f0536029410a87a90f9901f639e8e8906521bec51287190412091c0fd86bd1f3229fc519880101360302036c0970766011c001822b1bfe00242c28f7f16d2016c268802f07e2342c1698b5d10fa3b647b4807d008e01b45b4407d895a3a240608fa10b3a17b404d8cf51e2e1a3c30e85330f4e05343b4857d0652168437d8801144a28cc53f807d04b9025e0238003178608ac6c68dff005e256400486dd162e37542c28f7f16ba016c02c8b6909a20fc468582d310fa3b647b484dd1d12025c01b8f1719ea1a3c30e8fa10a661e9c0a687690afa0ca474985a100da0bc405880c1013608847708b3f1af62ff204bcb69005e000c4ac80090dba016c26e8e89008e2f0c1158d8d1bfe2c5c6ea85851efe2d7402c84d107e2342c169887d1db23da403682f1016224ac29982ad172a15f42d080c11f4216742f6809b19ea35ec78b810f17fa0ca47498b3f1dc2088403ec5110882140420b406d8316062439240479786000c0178b1716d2016c268878b07e20ac45ae8959102604cc03680371526011c091806b0e7a01f412280c10c7a198c38487b90baa095c04b83e113ea26e451586d9014a027203ecb5d00b2232c4e28100808f000c017878b162e2da403680371526256400486dd00b60ac440984dd008e2da4017800312b2002436e805b0f1601b41f8813317862d7402c84d1102606242478283138a0914355807c808f011c122863d0cc61c243dc85d504ae028c4fa89b90db208bc4cc87d081472d7433182450c7a1c242ea80c112b21b741f8840301460494502839304162232051c4d100fd011e017800316d200241f8805b02662f0c4ac86dd16ba016446589c50d56011a04ec22f0fa1025e201883e80d70a0c122806a80ff214c440404780b213440568589119604cc098829d00fa05dc25b8047010e027203dcf17044101b601789f310262d74001806d00b62da43c582450506164445c802f07e217b425980c5048608f44ac840300f602342c583bf00fd01ee409800300da016c5b4878b048a0a0c2c8802f17860fc4060807a80ff0edc5ba407b89a22d74187830d060a13f4159882f1456082c1c9888680db00bc4f9802f000625645b48b5d00b61e2c1f8813300b22f0c46589c509a2204c470806d0c0e1ff407f85ae80db09ec5ae83f1026627143558b5d00b201fc098406780e60f0202dc02f000625642a2806d00b60cdc064405b80da3b6474f8645005e) (q (ReplayFast.packedGroup 6 0x2e8c390810d123e1a5c35980ff0291043636c827d10d2266c4d585b902e22a6c4f6837311dd001e58a8b5b162e2b1c02e8b69080a00dc4528c130bea2d7406286f115921e7c2ac800716b6024419b84050f560d745ae8b5b083a044c42e85e9089a107a003c9d716c2108c43b8a9716b62c445828c13021a05a40db80431242168c2748761114e20a431e812b000d03165aa87b5171101766ff804d158e2b2458b8b1516b6304c02e83370f3217140488ad7018a2da408985f516ba11340a3833716c22b245ad8b051826280c11d880f10360544335873f0806010c2b485e6828f36347bf85851db23bb42d486451d3e2d6c56b8e891a160b4c0298dc105ba085c1e286f507aa3da43478af3172a0a1408083d90e322da419b87990b8a044c09d86771e2e28cc67a8a7f0102026c0cc820303da05e407383cb03cd031658a8b5b00ba2c5c56b8e890b523b642c28f691bfe01343228e9f1dda3dfc5af8d8b000637040058523078a1bd41ea85f519ea01b44ea8af3028e2e54423828516fa040406183d914fe09240cc81791f2a20ec030cf1704ad01765ad809100c22c545ad8091158e304c5648b17066e0fcc5b0855916d2108c01b86770226103c4eb865f16ba086c0178ad30eae1b4c122823d0cc6017411d82390c7a181c3dc80c510ce03ec44a405d95922ea402e406196be275c5b08b6907e62d6c60984230e0a280c407827f0b4611fc5b08423158e304c2a28a031352203c5a385a30e5a1cac3e3405d96ba2d6c0928b17151e2d843318c130ab224f419383790086017414c87f3048a000414989ab0f722a6c31e8569014a203c12f404d96d22d8458a8b5b182617d45ae8a8f009a199c0ef83dd0a4a0a5402c83110372156401b8641080a29f43dd8135053a024403081a501532d8431e823b127901365b48037080a013428688a4809b2c542ac85f516ba2da401b8b5b151e013405482c303f901362ac8b15162e2c1458881b916c2304c2fa8b5d0a4a2d7c501881b0e0a20b40608b69009a2d8c4cf8405006e0b1418587270b0e274c4908654809b2d7c4cf8295080a29f438283dd066e2d6c128804d125d06e619b8b17052a156454c83dd04a505ee35983f9043a20ac577800516f6026c6c68d8b0b8e06ec5d64149832606e45ed8178828705240bd814285132f8c5be8288851728cc12b828e85130744053828a836717c418d814c80e3362c0388b5e835706ac0d9828880072d8400183da85172894519871914fe0634145428f97460a5a136c9f304d905e60bc828e852f066441d81791f2a0a3e23d824685170664144c1e9048d0a1e3aa835485072214331824a85031fdc5b1414382862dd213fc3cd0a5609dc4c78a7915f901c66bd86ce809b2d7c0208319009a049403885a50ca5070615d81c084f716dc46e427991f60c2a009c0130d6509b64a189cc84cf02644788ad280bf0fc41ee8295098e29f402f839684bb3a7c42342579dda16a45bc424d80861cfa125c545092502c627b8b68800f1c5c003400996c6191476c8b7f001101466bd82e31002074c7808f030766211c4d780b100a1090e78b8e9f16c63a2432282ff15ca1f243ec822c846b275c2b7422d8b523bb42f88101146610045be822c82c73a7c34d8162834715ec0d181f10d8108be5be81f10d6508b677a8a1104572e8c3908187048e07ec112c1990b09088655e89b103e50856519821394fe0662005c5230015082e2a1800a84131a3c2a141fd8eea22920f9c4990d2907c62bd84cf15dd074e40080a70c9a074a0b1ce9f02c605cc0f7cbff108d078674f8b8103c1057e271868f0a6635ec0af41778eaa189a0b0c161151605da0f6ce9f00f5079e0c98f9483c317c45ff814c83bb05045ff814a83af2df45ff862683a73b645be41d18b5205820d9cf950365037e3c880de838b0cdc24441c1868205120c1c3870c6a3a541b8407f96d6060c03f402f8486154c01741b99f36309a0d9cf9b0c7506ae7cc81ec83333e6461341939ee63e120c8ce950b3106367d081f2830f3e8410441799f421b120bbc5d3044905d62d0822482e71b2437c41638ba61be20b0c5d30df5057e0c687a682b32e1c3d3414d89a617720a5c4d31dc505065c78ee2827f21245ad40898a7e28ec04440c5818a2da2099c3e704b104c65ca834704b1037e06f829a822b1d7c3b1864a8227007c00d81650f49043e1ee8059056e22aa084cb5f02ca1d1c2a841079d2619a201acb5d006a2d7a02fc09900bd02a616180a90cdd040677685a9100102a605485b081c303843bc40ff8406039e77685ce81bf1b6c2da40d996d6195c6178582819725ec5b540c986720e42061ceed0b52212a053c5a91795028e6bd8e8916c61adc5a7839b108a030a04ec69707d9026e6e08d7b1baa146c4df8ad8812f0fc4473408d85361e4436d842a810f12d401840819b8235ec17f8dc9031e0b2455e83b11b821a7c55e882b016101fe0c987970ae501f65cf8633077101ee0d58ee080ef3dcc12540759d3e17941f6406f945a289a036c4e312e9019e033829c80d709d446f4067851a0aca02dcb5d1a1621f40c7405380062d82028c92b097100be1ef84d480133b6450880811e023c0c1d986bb077a1a9410140038bea00bc001894300a230e40178003128627cc5928b5d005e000c4a1800917a22da45aa84b513e6) (ReplayFast.packedGroup 6 0x14c22a415796be1e4c0268b5b07f217d45ae80790a5a03040a4c3cd01e101365ad8b5f0dce00145b08793105a1c14048804d0bea18f403c8b5d101e03044d586610002286c3398add10e22b7c5f48b63152e11cc43485f711ca238c3388564828f3b640808b7d051504f601b813c8273000c5ad40f1943203c2069cb5d165a310c08e80d3053904ce092852682632d7c32e8d8b1af604c4700865f16ba342c67a887d070d04c65af865d1af60b8c4ba8d8b03e6172207dcba30e420522078c0f10ac203ea095c793000a18ba090cd0b0d1d04665b186451d3e3a247768ae50b5205ca08ac091079a2bf2087c44112fd043609087aa81ff25645b5408b96ba367c6ce81bd141a0e6c1d58687089a281c1ef808a817714bc19b835c8117022c5ae8a07075a02641eb80bb04522dd207dc4b502b503ce24c8006819308cc2df40c795562c7412040b796d625943ce865681672f8c30b8b2103dd02ae579813081132dac3c98005129a0362022c04500362d7c3c98b5b154a14ec03c8bc316d2131c048804508160e34029855080f308ec501404596b6006c5af87050f26006c5af854500060244002817f105a18f411d88fd071a014c02282cd0a421b6c5a4815703ee215c09c40458c5a0112029c0af015607da00dc02300362da2022c50f0a0620f2011c05316b5006e5ad84d10bea2d7402c87930122006c2978037018201cc0b28405008a01e411d8239046e280c04485030046007a044c40502ca14bc26882910a0e02dc063847108d620643a381ff1106229c0148b8880f30e34079883c804702cc05c81fe803f25dc46386071769006e2fa8b5d09a201643c9801f0036198c33281130a7612ec06585730926069c15286df137a0f7450b807909ba055c0b2829507e2119404480230f96117461a84af0966154c33780fb019103ce277850311f9025e059809681bb176418f8226817b0b7457988eb01ba24aa011c023003e06d411140b5879a09c41c588b30d15025e05c81f6811f2f54355825480d32d8c01580390aaa136c034867880fb0fc42f5407590a220ac404405f952e249413d40079b822e7c4d8807c800b001458a8b5b16be014c6e085231bfe001c58b8eed1efe156478b85f506d62d741a38af3172a2da404b805f162e025c2d48ed91bfe2c545ad800516be014c6e08d8d0a460dac5798b95182617d45ae887d068e342c78b80071dda3dfc2ac808f0c8a33d404085b307aa01d405a8cf516b6014c43e86ef013502d674f869b045a211c1c0408f812e2d6c5b18ad680bf2b5c1f881130bd63a24226857d011e0f7402c8a4900be0fec05e816b181619bc4d989c5009101d65b484c91efe06441168b810eaa3a7c03a8e88812f2da46ff8b1516b600145af80531b82148c5b0836b15e62e546098f170016001c58b804f07e204cc04b8207030a046204bcb6916c2013c5ad85f516ba3bb47bf8559022617ac226808f8b0a3da474f85f516ba21f467a80531bfe342c040869b16d22d842d48163144a1c640c3824703f6066453f8a331002023c060853b012212d404b898f06f2056c0f28438811f2d8c7448645020d01d65ad8b55052a0f741cb8267013e043c0b285b080c3087c10b864f1b820b72026cb611036280a00cc08b024603ca002cb610e0a2d845b4882d1bfe001c58b8eed162a2d6c7bf8b11160a304c2ac863d0bea030411d8b5d1a1633d443e82d30d1e14cc6bd8bc31036203c0d48dc101021f045ca83470b66001400c83b30762022c5f6812302ce2d8c7448151008622b42a7856902e61d8402688ad129a2ea2026ced9011e017c6ea8242800b2d84609882d0c7a203c40d85f516ba08ec0608b5b160a02440028125108602a44c7815100862d8c45685a30ad219542f3872d11c22b140cd8660800b2c545ad8091162e16a40028b61105a304c2fa8d0b19ea2d7443e868f1bfe0b4c2998bc31b820d1c0d48b95010216cc32e8d7b0c7a2da40038eed1efe1564577829d0a76017c08981551d3e058c6c588570d360d546ea81e1170201d408081dd018610041158060800b2d844168c130bea2c545ae863d103608ec0608b69162e2c44582855910fe0cec5ad8091000a008c00e882d07e209d4033804d1022161c4f788e111be03cc08a89d10169013614685eb08c609e2003c007158e304c0268b5f16c21c144168be90c7a1b6c5a38723061501365ad800716d200dc45c85f516ba2a3c53b81e2800f17d45b4803716b6001c5ae8a8f16c603fc5b08b6916b6001c5ae8b63158e304c2a28a030e0a08ec060866317da013406f8001012221c4339404d880a01341e680f081ff2d7c24a87b51815024e207805d83820a62026c95f02d9001e0608b6100ba2da42028037152e2d6c6098091114a17d45ae800714061b9c11d880f103626ac2d1800110d22e2443885f6800f304c5b08ac700ba2da45ad8405006e22942fa8b5d066e2a5c5648b11160a15645af80c5000e0f3c20189ef0cc6013443b842302d20d340db85a3112a1d84049404d962e3bb40268645162a2d6c0018dc118262d84563805d16d2101401b88a50bea342c16982dd1b1a1a3c5798dff026216a474f8b9516ba2d7c0628e8915ca05cc33b8dd50f922b240038cf513aa088442385f102023c5c51984010daa0f4446b83cf005e1bc43cf83371efe156476c8b7d04ae))) (q (q (ReplayFast.packedGroup 6 0x1645b484d11e2e37046bd8c031bfe342c1658dd50f92088417182dd03aa37a44758b951b1a21f467a809b03223b641f4850902163a240bb80a714663da410b83e70b6606a451281cd015a079c1e583ed0756020a0d1c203030f0f2c0f340a39baa026c7448dc1169e07c4051414d9b8217c40d1814c830b28cc0f3416b9af60bfc2e4816b0046193c5af8abd0cba19f20b5cdc1030d01ee6e084070102211c117807a82b71c840b540b7816e198c0ad40b7890e28bc2de8545030a02dc08488b712e609b20f4cb6916b624bc6ff81b50272370467a84e305ba21f432f8d0b0d1e1e1c5ca86630cca077c6ea87c91e2e060c74f8b631d120b9c32289d7115a2b9403a8abd016604045198e9f1d1204e46e0868f0f922af44238f691e2e138c16e80ab023228940f381b9080e1aca0f3cf6904c2098c0f1c22502ad077e3c687b101bd060e553818282cf010c0b341dd813633d20e9c1f7176e08020e2c329020907062f8816083770304453411f8d262734060811e8373080c0ee8256836b19dc5b441079d3e1a6c78b8b631d1219145e8810682eb2d7c6c5835482db3bb406b810102ea05b20d5ca330e02065a0c6c5f10319066e74f81e1170206320cbcf691efe16140cb4107820e066a0d4ced90b5204120d3c7c90349061e6bd82ff0b92061a041cb5d0a5e0f742e28771053a09bc5968055010506966ff8abc803f007c5ae419d879e162c5268b1a8327054c240412f825e11020b5c19302d616120cdc119020205b6512816c832f1c640cb416d8e3205b20cbc21302ad061e3e48220816717c405988471db2013c74f416d842a055a087c24f0332055a00bc011002e043a0abc16d02ae061a017c9c5005d014602881008147028c101401b80362d6a06fc70501bd000e1fc80030a25065625f8b68826704cc5ad418d83a604020c2c0370e99060e2e3819c81e7370407941819bfe02020b6c16d048d05fe5af8023046105e65af80231b82148a0b6c1fb000607a2022c04516d500160028b6a82d7000c0d540b5816a2daa0b2c003051105761418b6a82b7092c5b54157800606320a3c003038900f601e8b6a827b000c244412b8006196a092c00303e9048e001832482231bcc5b5410d98922daa084cb9916d503ee2118b6a81f3000c2c640f58dce2daa062c66116d502560018780811f000c2d5407392c62daa036ca2116d501a65708b6a809b25945b54049929a2daa01dca1316d500de5118b6a8007000c5b4402f8532020c0c0401f938a03e200dc123024a056a001c00304a50026086835c8007000c004805909a20f7400f8b5b16c22a3c02785f5181614bc00d802f0012000c5b0866700e500be4e282990cde281c024829d02221dc200fc3fb001303040018b5b151e00246058293003e062c208854b066e14bc13485f517622d840178072806b0e3422e402f904e05740ca8197122500265ad8003003e14bc19b800904d200dc202854b099222940628b63115a00d4026844d039a2a3c5b0803b16b6000c00f852f066e00241348037080a152c26488a5006a0134048823d018219ac1e88003003e2d6c01b84050a96132401788a5001214bc19b8269006a01340488b61018201cc3358805012900ee06080910cbe054429c808e806b0a4c0008b610f2608ec0ea80790bea10e401a81650e8e117201ac29d0182198c01a87b9176900266ff813d1baa33d4271806116b6000c011801f006e101445280c51d120f1474f8b630c8a1bd445681cd1b820b7478b887d0b523b645b089c500760f4c1e885390cbe3bb43788d0b07aa022c3478787172a0a140808a33080201a4026800880d3007c76c8dff027a375467a84e300c22d6c0018023006e101445280c51d120f1474f8b630c8a1bd42d488ad00760f4c29c8eed07aa370416e887d16c2197c685868f0f0e2e5414281011e2e28cc20081cd138a0f44378808b0ce6024419b852f089a002439f804300d101360018165080a2d6c01180910a5e0e3431689ec8013342c5b186451d12000c09e8f170f263a7c0118dc11baa075403c8d7b1bd236340398c030306188c7bf800901f500ee001801f004619cc01b8405114a07345ad89c50992024419b852f16c21e4c24b80bb074a01cc01d810902ca01e41c689ec8077113414e803901e9007e5ad8337003e0f3400183f9003e25345b08793000a00dc5b1821b0cbe030411a8073140e044c10c854b005e09145c6823d106602942f789ed09861184441401f80062a3c01d800301222d844a6865f0f2600145e8821b00e6030450381130432152c2648757048a2e3449f8843106608ec03c80a50bde007a01dcb6316aa024a001cb61000625342a5815716c604f45af8793009a0fe401b8337114a073c0e685f50a8a275c03c8b5d0032000414983f5135222e436d826d04361f74095401981822d8c4eb8b5b012214b41fc8299064e22b454184d9151a0bf425b827d06a6212433c400382ae3a246ff813d16be00dc02683f9114a07345ad81cf00da082c1e285430f0e2e542be852d066e171404885a91db216142a58b630f263da400180790c5a03047bf8cf50bea3c5c5ae8d0b10fa02042a783e9020a289438c801916ba0fe45ad8b5f027a267c01d89b307ba04ac2268055129d006674f8645115a211c0a3895913e615bc20189a10032210c33583750bfe) (ReplayFast.packedGroup 6 0x2da402e401596b604e45b08dff19ea197c5ae8d0b002a21f4040401596b604e4048801f00323a7c00a8e89108e2d8c3228dff16c22da40168bd10cee375401984e300c20f1437a8dc105ba22b44eb8f691e2e342c0908af3122a2b9408c8a25008e060c017807503d201c435940479e2e00b400a8b6316b604e4048801f00322f4477686451d123a7c6e08b690cee138c16e812115e62454572818d14663da46ff8dd500c20f1437a8119144a065a019cd8d16c2197c68580330d1e011a019cb5b0272024400f80191d3e0054744884716c619140168bd11e2e3da46ff817f078a1bd45b4867700662e5408c8a251dda2b940c68a3303ce095c0a08b5f1b1a2d74685887d02c1011e5b481390cee37546e087c91bfe08840df402f9dda2d8c3228e9f1d12211c0cd802e806705e46e08af306d500be0dc8184803f014409c81cd01a100662fa8b5d07ba007c02a8b6116d20b0c008800d005a00545b189d700a20064263829512d630d200fc5f516d226cc5ae8a8f16b500565b08b6907f2239c0a98277096a10c429683a116b60f340488051002a004415e803f0606197c09a801e802b2d845b483f911ce054c13b84b5086214b41d08b5b079a02440288441008e04dc0198015005e24ba019cb5b079a02445b483f911ce054c13b852d074212d40288481022a0104581806501d900b65b0802d1ed23c5c2d48eed1db204e46e08cf509c62d6c32f81210a662da46ff834715e62e5456b8e890afa0f5451286771baa2d74547887d1a1602440288d7b0102146c19481011466079c12b807b02ee3a7c0bd83fb064e2e24427402d88ae0cdc32f813916b62d745b480c1039a030c1fc809100a214b401683d3149a05444218129024e11340aa838d05f6157c43284b3095e15b404782d6805b3da478b8b5b19ea197c09081391b82138c2998af3122a042c0198b5f1bfe085c1728e890afa072c6ea87c91b1a1b542a481dd144a3b6419480d516ba21f468580c116d202442968d7b013605dc0538a33015204bc0f383cb040613442e2813916d22a8c74481cb1baa37fc5ad887d19ea0fe4028844d01ee010c04e825b186e0b140168504813b37043d0809c8153363409c81cb1baa37fc5ad887d1db2370478b839b0e2a0fb40c340339bfe33d42718b5b0cbe0484299821702723704579891505ca042c744857d039637543ca8b5d10fa342c76c809100a214b47b48f17105a35ec040851b065206a451280330e2a2414359842b02ee1b840538a33032d00ce6ff8cf509c62d6c32f81210a66085c09c8dc115e62454172810b1d1215f45ae887d1a16030438281cb105a02042a7879501220144296812f06b6050c2678327105e02a40198b89029615c4052836f0239052e5ad810b1d122da476c8f691e2e3dfc2c2840d04ba05920a1cb5b0a5a1dc2097cf691e2e37fc67a84e316b6197c0908533042e04e46e08af3122a0b940858e890afa3b645ae887d1a16020419481a9144a072c6ea8d7b0a360734060809100a209d4137844d171203dc01c8aef0d6605dc0538a3303ce0f2c041820281ab073445680c2819f0f4c4a28a4d04de11344e2812c819b028c1e540c396d22d6c5b184b5025e042a04ace890eaa05dc0a58ed9009e080a028cf691e2e2d6c5b081391bfe37046bd82e305ba115c0ea8de9039637544758b95019a08ec3368b5f042e0f9c744857d0bea300c68582cb0f9208840ee8a250a9e2d7443e8b631b1a2da404a8a3301863b640278e9f0c8a2f440598eed00a1030e09c8dc11af60b8c16e8dd511d62e5416587c90442153c1f481a3014d025609c8dc108ae072c5ad8b611af608ec2fa8c031bfe342c1658dd50f9208845ae887d019a3a245b1866d1b1a2d7c5b481e7012a068c76c804f02c23a7c3228847028102565ad84570f2a072c2fa8b5d10fa03345b18d0b047619b46c68b5f018607340e78b6907f237fc5c88237047214b478b80cf079605840708aa30d4e1674279819502fa110404a826f01820d6c06a81430c290776744854f035e3b641f481a8835f2d8c5b4804f17a204620d1c1391b8235ec1658dd50f9208840bb81dc81c304e4070416196c22da46ff8139009e038674f8cf50145033e78b8ed917a2095a066cb5b08ae17d45ae823b0cda2d7c0ec8b690a5a033c0d740c39ed23c5c5ad8dff027237046bd82e305ba115c0ea8de9039637544758b95042e0f9c5b0823b0bea300c68582cb0f9208842d980cd0cda36345ae887d19ea026c5af8b69009e3a7c5c0819103c2058451281d907f2239c5b18e8904062f440a581b90202030c0f340cd96b637fc09c8dc11af60b8c16e845703aa37a40e58dd511d62e5411d85f51806342c16587c9044219b46c68b5d10fa33d404d8191042e0f9c2d985091ed23c5c76c810b07d23a240d48177144a029c51981a316b6115c2fa8b5d047619b45af850903b207340e78b6907f214b455180cd091e302c070842c819b07b406689c501c21dca0f6c13916b62d845b4845715463c5c6e081cb0f2a35ec11d85f5180637fc68582cb1baa1f2411082e305ba07546f488eb172a19b46c68b5d10fa33d404d81911db20fa4284810b1d1205dc0538a331ed2085c1f385b3035228940e681ed176a1c244d581e700020f2c5c483ed11a20e6c04141ed96b604e422b81cb0bea2d7411d866d16be)) (q (ReplayFast.packedGroup 6 0x18e000822c80bf000406c405d8002032a02bc00100fd015600080ea807b000401e405380020442028c001040d01360008210809300041fe40478002083a021c001021900fe00081088077000407d40398002290201ac001152500ce00080f4805f0004062402d800215ca015c0010c1d00a60008072804f00040364025800201a200bc00101fd0056000804c8027000427f401180020122007c001007500360008582801314540004003812225b2000cb5b0012115c5c4800116c226ac001801716be00545b0813908ae072c50b8f7f006600345b186451d3e05fc6ff8e89078a1bd46e081791b1a0dac57989151baa05ac0ee8f171db2035c4238b7d014e28cc20085f516ba342c43e80e1079600a2006cb610cbe2d740068a8f001226cc5b4400d96d2005c5af840e80132da400b8b5f001a003c0c58013001219bc02b80c080132da433b802516c6191474f801702fe37fc74483c50dea2d6c5b08011001e0a846bd80031db205e46c68b5f0272370478b8dd50bea2d74685887d138a1a3c5f38af30f922e54110828503ba211c5be80a714661004004833b004e256c0168f7f005600a2004cb61004a005c5af8b630c8a3a7c0bf8dff1d120f1437a81391b8236346bd85f51a162f9c3478dd50f9208840bc8af3172a077478b80031db20a144238b7d014e28cc200800f16b600445ae89c516d214b419b8035066e00545b08025002e2d7c5b186451d3e05fc6ff8e89078a1bd409c8dc11b1a35ec2fa8d0b17ce1a3c6ea87c9044205e45798b9503ba3c5c0018ed9050a211c5be80a7146610040078b5b00222d744e2887d115a223c009852d13e60ccc4e6800906b209f467a89db114e0a040518aef033a0afc1e5839b04d600ba01ac2570b8a00bc09280e70116080c5c280e2805733d40664027802e2d7c5b186451d3e05fc74483c50dea04e46e08d8d1af6342c5f3868f0f9208840bc8af3172a077478b80031db20a144238b7d014e28cc2008b5b16d214b412b85c5005e0494073808b04061ac2012c003003d004e009803f16b5004e01280390056009c0018b69002e2d7c0c5800f027214b400a8b5b0122010c0098b6907f204e45ad8b610086024400a8b63152e009401c801716be062c150852d115a00d41e783d1078e03a4199846900de18844ab895b13c61cdc3dc804716d2005c0d840478f1e00b433d81710da206b42488097037a070c153819f053900d65b4801716be13245b4801716be062c0158b5b07f201442534013866e1714577801309a2011c3ca85f516ba020c1ee88d5015a00d406980e503a6040c210823b094a1852009c0030b523b64776801702fe3a245b48dff078a36346bd82e30272370433b8dd5066e2d6c29685c5017a2e542be83d5012200545b18a971e2e3a7c1428645115a040408b8a330802247c3d0892b0f922af44238b7d04ae00bc07382030bea004a028c003012214b400a842511b5011e00b8b5f00062da4268813916b602442968015008e005c5af8b6909a22d6c09c8091002a0fe429680e903f2109c253404786b20d7400484290c1a07fc14e8035817202bc0d6401f95ae2d6a001cb5b16d20fe42fa8b5d002e2d7c01a803316c6275c00f83150006227c05f8348803f2d845b4801716be013c78b8dff0bea00540198b5d10fa342c09c8cf5010237040bc868f15e62e5474f8e8916c62f443228ae50166040451980ab035e1004423803513ae017c03a8dd50daa1acc0dc8681003e3dfc014403396d217d45ae8032803f00543c6801e806b17d45b48b5d115a2d8c019c01716be2d545478092803f00543318c10802f094c5ad8b6116d2101400b8b630122007c095402f802a01dc0ad8f7f0be6043a00fc7b5005d00660a78b5a802f2d8400c801f111e115c5ad8017125e00be382801f0f2a2e24416863d047621c200ccbd1003100b60168014803f2da4202812b16b604e45b1801917a202442978b69080a00bc4f988ad0806197c5ae80c10f2a19b403c812d024e04a419b81470a9602ec335856b06ea0e9c25e801e805f2d8c0da882d0cc6005454b8b690032255c01781a10f2a19b403c85450182270440d808d01be031c27485f7145900be33285590032255c0da882d0cc600544f180df13260322016ca170e2500a65d1872103c500665b08018803f014c01a4019925e2da41fc8019039603e200cc65f1a160b4c09c8dc105ba085c5b48dff00323a241e28b63115a19145ad887d002a161478b8dd5105a2a5c67a812115e61f245ca857d0cca007c43b89d702d207ac03a8663157a077c2a78f7f1af6146c3598755038217c40808a3308021c640ab8199174606e40278205133e23d42b3401f866e007c3ca8122803f2d6c29683370b8a024400c8b63002a2a5c50180790182198c00f802902aa054c067844d049a15e2014cb6902722d6c5b1801501820cdc0488a8f07f214b423b81cd005a0f4c4a2815113421084077826f0252049c1d38299005600a425384a30ad612f2016cb63002a030409c8a9716b614b419b85c501222da42bc804302ce04fc49e873f053a0f4417d809716b60cdc5b188ad0a5a1b64493813d0b0215b447c401f90d228b406f401980322d6c01f80bf08ae17e4336401996b62a3c5b48b5b027212d41fc852d01220cdc1e6827706c600640e6815303fe10dc4c780628033) (ReplayFast.packedGroup 6 0x72d84328400196c2001c0368007002201745ad8f690002362c09c8dc10a4635ec1718b5f0cba24ac57985c901e604c432f8b5d16d20304003801107e2000c0ba8005012209dc473800d131e079421c8086800b06442c28f7f1b16002c2918d7b05c62d7c32e892b15e60f9c2d98f171d12041c14381b303a200140098101001100361f8853b0019000e5ad8007000204e46e0813116be19746bd865f1b16002c29182e312562bcc2e480f307ce16cc5ae80c1002601e40078bd10005003e5ad853b0b0a2da41f88f7f1ed2001c0088107066603c2006cb5b0291002602f81aa800f2d6c56b8e890b5200045af865d1b16197c685868f041608245ae887d1db233d400c81590dda004c09c800901e63da42be81810652071478b8a25000e00040ba8176800f029c51981ab03ce019412b400396b62da400983f1002e011c0008b5f00f214ec5b184b504ee0f345f582b70c09000667a8b5b00022d8c00d800d004600442d48ed91e2e19140018eed1b8217d468582d305ba08345ae887d1ed23a240908af30dda001c1cd80451d3e35ec37a8afb07aa03cc5128285020228cc0f3825716fa211c0c0400796b6008c6e085f51a160b4c16e820d00023a240908af30dda2d8c00e801b001a004429d80430b52024400a80290f723b6419d8b691e2e19140018eed16ba21f47b48013089a35ec601818f000e15f400783d50202289451981e704ae2df401083ab009637fc0408095003e211a010cb5b16c622b426d829d1342266c153827d007e1b6401b80da803f1ac474f8d8d07ba030401e401d96b6008c6e085f51a160b4c16e8b5d10fa35ec17f8af319ea300c00e818f000d007600d8f1700063bb400680110b523b640008e89004637042fa8d0b05a60b74106812115e61bb42be83d5001e04040d5400f96b62d7443e8d0b1d12008c013400d80023a240118dc10bea342c16982dd041a2da45b188ad02422bcc376800f0afa006c33280130cc600b40898005001a3c5c0018eed0b52009400e8021023601f44f080671baa154c2598927003e0f540d58801050a0ca406e81a6804b2d6c2d48b690bea00045b188ad19ea003c33280130cc600b408980c1000a003478b8b5d089a00ac76c86b9007625f40128a830436047c0db86d913f20cc405285e709d220a43e8402b96b617d45ae801b0046370468582d305ba08340008e8902422bcc37680031dda21f42be83d503562004013c3290301007e76c86b912fa22a2007c0231b82342c16982dd02422bcc48a40038026001400b8035000603045ad8b690bea2d7478b8cf50226007c76c80170122009c199806b089a003c2c5836f06f628aa013cb5b00023a240118dc10bea342c16982dd041a048457986ed1bfe2e542be85a900362d7443e83d5035620040408328803f0004173401b84a62d6c0008b630c8a0134776806d0b523a240118dc11af60b8c16e820d05fe2bcc37680091b1a1724009800500be33d432f805b000e15f443e8d0b0302153c0b9802f142e3dfc78b8ed900c6211c3aa8dff1d3e014c04d40098026001402f8033005d00060098005003e004401580010007015c01389aa80032d6c00f801116d20014009800d0a7e00ac205806d096a13240018b690226007c00280130022003429f802b081601b425a88b90cbe2d7400d8001079e0b4408f842d013e064a000cb5b003e00445b4865f00da044c00980050056102c006853f096a2d7400d8001008206ea000c0231b8200246ea8001003e00445b4804f0cbe04843e484e305ba2bcc036811300260014015840b001a14fc25a8b5d003622e42c280751efe018478b8f6915de0a745cf809907ce096408f86b9034a05b2001c0b100aa062404883cd04ee1c942188363131e0ea42ff400196b62da425a8009002637540118dc1002e011c01c83f10a763c5c0008b69002e011c03a4001800222e432f82b716ba342c74f80c110fa0b4c032806f19ea0b741e786b90d1e2a3400d813301e2229c57987c904ca2bbc03c82d9173e37fc6c6834f1d16096455e809b108e0ca408280308003000c000801e806301c40d5400396b601240048013004614ec5b483f1002e011c25a8dd51b82132454689691af617d409d8dff05c633d45ae8d0b1806048402d808105ba006c0af8347000e16cc0608f17001e00c45ad800304c900c602880310046013c5e88e9f1d161a6c423814c80632d6c5ae84b51db202441e6827701ae25b430188bd006201645da893680932d6c29d8b6907e2005c02384b5099202c45468055031217d45ae801b028a0a644e28085138e0de413b804880a320040d581a9009e058a007c38506fe28aa004c01316b62da432f8b5d16aa003c00487b5038d01260ec81db0859003e5ad865f16ba2da419d802f03920a9435f400996b6155c0b7865f16ba08fc1e48b6900120fc432f8b5d0cc619940608b69005a028441786c2801301245b484c902de01d40078b5b0aae0f34004404996b60f34039400f96b60124007806880132d6c4f289e708160144004853f01220d5c09b80fd08a501d6010801d04e6021a039c33b00220e2a01fc6650cc600fa02ec01300ae198c2a2805c80e3075c0c883e9014d000600080b680df00042ad4037800200da022c001008901b60008088800b00040024069800202d2032c00102b9))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 0, ReplayFast.get4 done.1 1] = [0x4000400080080000080200018000000000000a004a000000420100000000000, 0x8000000000000002800000000000000000000000400000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000400080080000080200018000000000000a004a000000420100000000000, 0x8000000000000002800000000000000000000000400000000000000], Replay.Sat f m := by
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400080080000080200018000000000000a004a000000420100000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000400080080000080200018000000000000a004a000000420100000000000 (by simp)
  refine peel_all [44, 53, 58, 85, 87, 90, 101, 103, 155, 156, 173, 183, 207, 219, 234, 250] 0x4000400080080000080200018000000000000a004a000000420100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000000000000002800000000000000000000000400000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8000000000000002800000000000000000000000400000000000000 (by simp)
  refine peel_all [58, 155, 157, 219] 0x8000000000000002800000000000000000000000400000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
