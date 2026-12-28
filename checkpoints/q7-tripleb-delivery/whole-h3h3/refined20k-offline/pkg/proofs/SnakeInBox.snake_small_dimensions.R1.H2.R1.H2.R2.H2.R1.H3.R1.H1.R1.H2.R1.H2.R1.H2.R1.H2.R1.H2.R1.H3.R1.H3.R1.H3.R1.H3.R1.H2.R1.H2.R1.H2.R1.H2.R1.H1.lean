import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21b435865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea39471865)) (.fork (leaf 0x11518f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xbf57723a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xde1ac33863)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdcdb2362)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1da2c45682d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c63867)) (.fork (leaf 0x16e2644b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xce595242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23746689d)) (.fork (leaf 0x15623445883) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1be36c678cb)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe7dc8250)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x14620c11803)) (.fork (leaf 0x1762b45588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a62cc49883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f637c6e8db)) (.fork (leaf 0x2022043f861) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394568a5)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe2dbe24e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b235c69897)) (.fork (leaf 0x1ea1d439835) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xea1cc1a833)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22644b889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xd5da4346)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x116a2b)) (.fork (leaf 0x10f18d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb6565234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10ea1b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xeedd63aa)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e2344678c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22a452889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da39452865)) (.fork (leaf 0x1a228448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc357f23c)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3345688d)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4b81f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xdfdb836e)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc5588f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd259d338)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xeb5cf252)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b635469853)) (.fork (leaf 0xea1cc29833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b45582d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d239c53867)) (.fork (leaf 0x16a2744c895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xca58d240)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18628c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1288a0)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1dc39867) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1a233c2884f)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744a88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619431823) (leaf 0xd9dac248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba56d236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023f460881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x12c828)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e2344678cd)) (.fork (leaf 0x1da1b435865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x72064)) (.fork (leaf 0x1722a453889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3a472865)) (.fork (leaf 0x1a224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc157b2f4)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43b839) (leaf 0x110619430))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e440879)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdedb624c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba3646a895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x131832))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f45688d) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x122894)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x1d239c728e3)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x112a23)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe95cb252)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ae35469893)) (.fork (leaf 0xee1d439863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x15222414809)) (.fork (leaf 0x1762bc5582b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2644a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc8589310)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x14622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe3dc037e)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235c63857)) (.fork (leaf 0x1ea1d432835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xea1942a845)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1722844c889) (leaf 0x144858))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd7da8248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x15e27c4888f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb8569236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x2023fc7c881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xf0dda256)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c48851)) (.fork (leaf 0x1de1bc35867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16625449883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc4d82302)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43685d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ba3544e895)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f63d479873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe0dba372)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23a473869)) (.fork (leaf 0x111197) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xd45a1246)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be36c6789f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c629451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xed5d3254)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c45688d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2744a815) (leaf 0x141852))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x121812)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15226444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1be35c678c7)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14227c4c821) (leaf 0x14a864))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe6dc6250)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1b23542c855)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2844e81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xdbdb035e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x85)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x5d03a)) (.fork (leaf 0x15229c52889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ca38c52865)) (.fork (leaf 0x14224447889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc05792f0)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021e43b869) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0xf61cc35863)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xda19431845) (leaf 0x12681c)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2b45282d) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xcf597242)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba3546685d)) (.fork (leaf 0x15623c45883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x129822)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233448851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12222408809)) (.fork (leaf 0x1762bc558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239c718a7)) (.fork (leaf 0x13a2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc758730c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f63746d8cb)) (.fork (leaf 0x2022043c861) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2dc578a7)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf24e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be3646b897)) (.fork (leaf 0xea1942a835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1722dc1c837)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e23a472869)) (.fork (leaf 0x1722644a889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x124818)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023846c8a1)) (.fork (leaf 0x15e2444788b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11b806)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12b8a6)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c234467891)) (.fork (leaf 0xde1ac3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22c454889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ca31452865)) (.fork (leaf 0x340580a012223846010) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc3d802fe)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646a859)) (.fork (leaf 0x102a03) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de33c5788f)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4781f) (leaf 0x14785e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe05b9370)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc5582f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d239c728a9)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x123816)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744888d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb355f2bc)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14e29451883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12a8a4)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61dc39833) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xde13c1780f)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c71867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xcb58f240)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0x10114b) (leaf 0x1da394668c5)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe65c5250)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc2a853)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce38c51863)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbc5712e0)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2023c460881)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf3de0258)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c66851)) (.fork (leaf 0xe21bc35867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7506a)) (.fork (leaf 0x1622a452889) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3b472865)) (.fork (leaf 0x16224446889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11e88c)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023fc4087f)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de39c5786f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda19422825) (leaf 0xdf5b736c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d439865) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd159b244)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2444688b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1c22844e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xea5cd252)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1cc31853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x10f1ab) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x120890)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec578ab)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x149862))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe45c1380)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21dc39857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xee19c2b847)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1d239464869)) (.fork (leaf 0x1b22e44c889) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd8daa248)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb956b236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf1ddc256)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x11620c05803)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11f88e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3b83f) (leaf 0x114621440))) (.fork (.fork (leaf 0x104147) (leaf 0x17e2dc4f897)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12789e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ea1d439865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a473869)) (.fork (leaf 0x1422644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xd55a3246)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xee5d5254)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b235469895)) (.fork (leaf 0x1e61cc31833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2c45682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce38c53867)) (.fork (leaf 0x10e195) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcd593242)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1922a444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee39c6b8c7)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe75c7250)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae31c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac32863)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdc5b1360)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea394718c5)) (.fork (leaf 0x11018f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11d80a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x87)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf5de4258)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21b43582d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x5702e)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ca38c62865)) (.fork (leaf 0x12223c46889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbfd782ee)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1b235c6a899)) (.fork (leaf 0x106a0b) (leaf 0x134838))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xee1cc33863)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd219431845) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2b45288d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xced96242)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3546689d)) (.fork (leaf 0x19623445883) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1b235c6a8d3)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234466891)) (.fork (leaf 0xde19c2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x18620c21803)) (.fork (leaf 0x1762b45582b) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c718c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc758723e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2022043e861) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3945a8a5)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xe2dbe37a)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1d42a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xee1cc1b833)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1422644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xd65a5348)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023846f8a1)) (.fork (leaf 0x13e2444788b) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x110a1f)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x12b826)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc35867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x610a212422843084)) (.fork (leaf 0x1722c454889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea39452865)) (.fork (leaf 0x1a22c448889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc357f2fc)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3986b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1be33c4f88f)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe05b924c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xde19c17827)) (.fork (leaf 0x1de2c4578ab) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c728c9)) (.fork (leaf 0x16e27c4b817) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xd2d9e33a)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb2d5e2ba)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12a824)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439833) (leaf 0x130830))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2f4568ab) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ba354668c5)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe5dc4250)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee35c69857)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb215c2a853)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12589a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbbd702de)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x2023e478881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12c8a8)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1b43582d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x73066)) (.fork (leaf 0x1d22a453889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3a472865)) (.fork (leaf 0x14224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11e80c)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e42c839) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023f44087d)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de39c6786f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdf5b724c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b235462895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2b44682d) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xd0d9a244)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2444688b) (leaf 0x139842))) (.fork (.fork (leaf 0x106151) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1822844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1d439833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x19222424809)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x120810)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x18622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1622bc568ab)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe45c124e)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21dc39867) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbe15c27847)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a472869)) (.fork (leaf 0x1b22844c889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd85a9248)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb8d6a236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf15db256)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc568ab) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x11f80e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11462126a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1ea3545a895)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12781e)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xea1cc32835) (leaf 0x1328b4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2bc558a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13225c4a889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xd4da2246)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be35c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb4d62234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xeddd4254)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xe618c29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2f4588ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce38c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x121892)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19226444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1de39c678c7)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1822844f891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe6dc638a)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14585a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdc5b124a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da39471865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xbdd742e6)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c2344678cd)) (.fork (leaf 0xda1ac3282d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x6a054)) (.fork (leaf 0x1622a453889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x16224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x110619268))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c440871)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12689c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1422741081d)) (.fork (leaf 0x1da2b45282d) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142854))) (.fork (.fork (leaf 0x10615d) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19623c45883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63cc6d8d3)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1298a2)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c437831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc5588b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x12622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c578a7)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe35bf37c)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be3646b857)) (.fork (leaf 0x1ea1d432855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x20230440841)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x146685508))) (.fork (.fork (leaf 0xce19431823) (leaf 0x124898)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb7d68236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xf05d9256)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e234467891)) (.fork (leaf 0xde1ac3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22e454889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12e25449883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc4581300)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x104a07) (leaf 0x13583a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17a2d44e895)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e25c4781f) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239c72869)) (.fork (leaf 0x10d197) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x10aa13) (leaf 0x123896)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a844))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11a804)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15629451883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xecdd2254)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b635c69893)) (.fork (leaf 0xee1cc31833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xcbd9031e)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19224444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3946a8c5)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844f899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe65c5388)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be35c63897)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xee1cc2b853)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da394668ad)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdbdb024a)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d2394718c5)) (.fork (leaf 0x19e27c4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbcd722e2)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf45e1258)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21bc3584f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1722a452889) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da39462865)) (.fork (leaf 0x1a224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xc2d7e23c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ba3344e88d)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdfdb824c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b23544a855)) (.fork (leaf 0xf21d439855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc558a7) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xd1d9c244)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c237c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227448821) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xeadce252)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x13a2340e80d)) (.fork (leaf 0x1161ab) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1722dc5a8b3)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x128820)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xde1ac2784b)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239454869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xd95ab248)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce39471863)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xb9d6c236)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xf25dd256)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233464851)) (.fork (leaf 0xde1ac2782f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x12620c09803)) (.fork (leaf 0x1762b4558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a625c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc658523e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee35c5b897)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xe25bd24e)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc2a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c64869)) (.fork (leaf 0x1722644b889) (leaf 0x145683504))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd5da4246)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xee5d53a8)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235469855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622b44682d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xcdd94242)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23746a89d)) (.fork (leaf 0x11e23445883) (leaf 0x138840))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1a233c668cb)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe75c738c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xea1cc32863)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3345686d)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdcdb224a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea394718a5)) (.fork (leaf 0x11218f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x11d88a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12d82a)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76c22544338f822afc3df44319c620ad4719442d8bfa282a213c80912e61f0a212c9ff0e4216120dac1b51405106e40388091435104e3c08a0a872b0e54534839687e3283c0ed83f0881f1fe455f87f6881b27fc39083ec87ff1dac4cf891887e3116c22343ef8886283a1f6c9ff117616121f4c2a107761dcc3ff43d982860ec21e1c3c30e8d0f2e1928321053d0f264c583c5835e280a1e1c701077f1bfc1dd43bd8ff62aec3ff43bb9016201415043b984c60a7447a88f311da283c504845908810ede26b880b0f890ed62c489fe876716344ff43af81ee03e414f43ab887e0b5e16c82d705350ea616a82d305350e9e7278e5e861b0c3466a43a5861a334a1d0c30d19a10e7e1868cce857f0afc5fe439d857e2fea1ccc2bf17f10e4615f8bf6871b0afc5fa42df85be2fba1c5c2df17d90e2616f8bea870b0b7c5f4438385be2f9a171c2e317a10dde1718bce86eb0b8c5e6436785c62f2a1b0c2e317910d7e0058bc085ff0bfc5b7435d85fe2db21adc2ff16d50d6617f8b6885c30b845a742e785ce2cfa1aac2e716790bae1758b3085bb0bac59742c196420b0416e8b1286970b04587434793fa13ea1a2c9f909bd020e4fd8082867716ec19cc5bd14350cce504876712a62472197c76712a61e5a195c2a50a5e20bc29140ed81da2802194cce30f023392186cccb00023332184c6e50dce1ba437582a11042208c50d43018356280a0a3c9fb028a051a176c06300bd0b965a38b4900dd0b8e5e282a7178d0b7e5f18be5028b280c0a2860314150b1e5e98a4f17a90afe5f882ab17e50aee5d88baf170a291c5c3400b96e6002c17782ff17560aec5af8b6f16fe002c17f82e117560aec5d68b93172a2e145c38b7b16da0c045ae42bb973a2e6c5aa8a4116ad002e184830d05fe2dc41778b6305da2d4c1738b4505ca0afc16382df05c60aec0058e5d1cb62b52005c00b15c50aee15d8af085c70b8c57d42df85be2c22163c2c716310afe15f8b2885cb0b9459b430d96e62e0a184c2ff05de0b845cb8b99170a2e1c5b98b7f16de2d84180cb4f168e28ec5a442c185822bf41518afe85830b0458042ff96ca0aa45b342ef85c20bb45a842e185de0bfc17082dd05822c8c5928b1d16222c4c5868b0102b62bfa17fc2eb16650bbe1738b4085db0bb417582e516690bb61738b4285d72cac0018b2c85cf2ce41528b3a85cb0afc1708b26857f0b1c15f8b16858f0b7c1638b0685bf0b8c16f8af885c70b8c1728e5b1cb22b4a172c00b15c10b8e15d8aee85c30afc16e8b14857f0b1c15f8b04858f0b7c1638af685bf0b7c1708e591cae2b42170c00b15bd0b7e15d8aec85bb0afc1608b02857f0b1c15f8af4858f0b1c16e8e571caa2b3a16ec00b15b90b1e15d8aea85830afc57982c1058e394c7288aca858f002c56c42c185762b9a15fc2bf058239547298acc8583002c56d42bf95d20aee4fd8ae4801727dc56b400980122a3400542b780122a2c00542b580122a2400542b380122a1c00542b1801229ec00540078012299c0054005800a28ac00342ab800a28a400342a9800a289c0034003800a289400340018002288c00142a78002288400142a58002287c00142a38002287400142a193fa27e450b429f93f627dc50a429d93f227f4509429b93ee27ec5084287801627c40044285801627b4004428393ce002a140c9d5001509fe4e9800a84e7273c0054271939a002a137c993001509b64c8800a84d71e4c00342698f16001a133c789000d09963c3800684c71d4c00142618e9e000a12fc749000509563a2800a84a71d0c005424d8e82002a124c73f001508a630b80068447182c003421d8c12001a10ac605000d084e2ee80028423176c001420f8baa000a0fbc56d000d07c62b5800683d315a400341e58aca001a0ecc563000d075e2b0800683ab157c00341d38aba001a0e8c55b000d072e28d8002836f144400341a98a1e001a0d3c50d000d068e285800683431424003419b8a0e001a0cbc505000d05ce281800682bf1314001415d8982000a0adc4bf0005056600384bd0009055e00384bb0009055600384b90009054e00384b70009054600384b50009053e00384b30009053600184ad0001052600184ab0001050600184a9000104de00184a70001049600484a50015048600484a30015047e00484a10015047624e800882371264004411989120022085c4870011040e242800881eb0d7c00440e586ba0022070c35b0011037e1ac800881b70aac00240d98552001206bc2a700090356150800481a70a7c00240cd84e6000205ec26f000102d61368000816309a4000409984ca002204bc2610011025612f80088127057c002409182ba0012047c159000902360ab8004811705440024089829e0012043c14d000901ce08e800080e30264002406d812e001202ec0950009016e049800480b302440024055811e0012029c08b000901460448004809f021c002404d80ba000201ec05b000100ee02a800480670144002402f809e0012016c04d000900ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xcbe002832e8c370c5c536831886571a841954619863628fc18a458793fe161c54c83b28c2f0634525818e872b0e54504409b8552026a223c447141d10fe21f8a0e8893112450743b18762282a30ac0070e8d184e000875485670acc4ca461192362822307c945141518364a68a0a8c17251c50542b5856a275a304c0050f2d181e4a18a0a8937252c50542b7856e126a065c0cb13fd16162c289fe8c0b161c4ff456f855215ba041c081010509d600082748aab02044fe85548a2b000c28a46038562239a1c9c3931411180615381228bff0aac30c45fb854a017a062c0c513fd033e06789fe818f031c4ff40c9819227fa018c2a3006106c60d88a02872f0e5c50441ad835a280a02bc00300ad0fee1fd8a0c87eb0fd450643f987f228321fbc3f71419177e15385de87fb0ff450645f9923a28222fac91f141117ce4908a088b4f245c50440eb81d62802074c0e9140111062208a0e8b47168c50045a5854a148a2d0c5a7140116762ce8a00893f169450043758e2628121adc5a114010026004849e85d70dd41ad8bb917762ec45d782bb0be60d6c5dc82bb175e2ec45dd85b3173a2e845c58b7305d517ce4ff80ff17362e845c58b7305d50d6e1ad85f30bea0d6c5b982eb171a2dd41ac857505ca0d5416e858b06962c2c5178b0c8beb0d6c5c38b8b16e60baa2f9cb8517162dcc17544219ad210846b545eb855a0abc14d45dd93fe1c7429b83b48bb7280c0b7813d0601176650689df07f5175e5008251008603a21ffc3ff14110db61b6829a81df03bc50045d59126226c50d458b8b162c7a221c4431c4d174e2218e2486b70d6c5d342e585ca2d2a2bac57516b1174664186ed1909170e6b488851ad5170664186f31909166e12c83530b3603aa2dec7c709ba00e44ff45bb800a0a7a2d7ccb504b232ca2cfcc8f1906299464245999a4e203469444f793fe031c52280c48833262c20c8a0a8097012c27b8a008ac30eec2b082a0836706cc501459584b21cc45018a0108460124180458d827e280a264c4d30f81096650284c904b2280a264c73b140112162a8859c86bf121450742ef826a09040c542e385461322170c30f1ab10b7e2fb86e70db50b1e417882b053903ce50080ed147e03ca15fc323063e2862005c2c70b1a0afc16f82e717c20b8c0058b7305c22dec1af82bb171d002e1af82bb05de2e4c5d4800b178516360b68c0a858f307460d858d058e30322c6c2e717ba0e2c1ce837782da3022173c3770b1a0d6c5d482e705de2e522c6cbbf06b62e945cd8b9d177a2ec45248bae86b70b9c5c88b7305d70b045bb42e785820b845be42c186b616342ca82e705d6162c160459585ca2d322c6c57516b5162e2c58a01163613dc58e458b9636012c58e4589997e001c660458399de0014678458199f61e9c67e457f8afe28046cb83531b2915fe6ca88df1b2d11862308a091bf225e46fb44619bee10246fc44438886388c2308e2088872824221435d9c7e0adc72042ff9c8e002472442ef85c22e0417f857505de2d7a170c35d0afe0b94170457f8aea2d720b6cbff180205b4506432999ca0ca4505829919c515ee09d81b9036515e650181bd007e0f1211dcc83047632122bacb5501022d5a2b6cbaf1762173c2e482a08ad734846988d331a4e34a468d8a711a2d06be3d088bb09a21f020d5ca03035602240d7456989b222ec219456785520a7a2b2c36b04f20e6a2b1c291055a09d22b0c7650f91157e22e89970891157637486e70775156e40b8a1a8aaf1fdc40084eb0a8e0a844088a1a8a8f203c2a345538a621b2a2a6c95f12990f4e6ed83d31bb9151e40a82a0878f376c1e38ddc8a7b282448e8ab7123d14ee29c8701083514e63818707077501de03b829e88bb1174290c461141111162228a0e8a3f0c4406a83168a3b188c502446193461184507451b8b5a0a8228cc58b13fd145e0b28513825a06e40c8404b8096280a288ca09080e0dac1c9450f87020dfc14d450d8806102c50c450b903e20941504509940216840e9859c8a0f24645044505844e0a7a281c06b018d13ee2e585cd143513e64aa8951129e254c15085c50b8e286a27acddb12ae3772279c899113e0a82204c409141913be50683fb14de0fd2276c8cb11ae286a21ec47d087913a62e885d314351396296858489bf1a9c35284cf8f3e0a72265c6f50dde286a263c3bb05421d5c3e34421911e222c15043c994060f2421084c594a206c2261c6f914350b6e16d84ac89830eec3e144bf9872313a115cc830456321225ec5450db903c60788a00897728341b984150965121e1b2848684c328341b984170965097e12f82610f8112e650181b514a60f1225bc9471576252a25ac5e70bbd0fce50683f314fa0fda259c3f3141912c670582b31c19125645d8494895f0da422444ad8f3622b2255cd69064e35aa254cddb1bba257c4b082a0894f0b3c22240818102154c50044a59a863552251cda10562368a245ce2d091512863b58a08893b0dcc21f449994ea111a24bc369088112563cd8ac7115912364ee8a04886310c471b448b886238d2244c951129e286a243c459089112162248a61087d11ee4a48a0a84fb09f423d447f8dce1b8223dc76f1411119e22f81db0889115e22f844485f30bdc53482f888a7280c20f83c48783376c1e08ddc888738842338e22887b) (ReplayFast.packedGroup 6 0x70461a43379ad20cdc6b54759853e19bc01b86c28eaf36fc6e846fb8df60a823aacc5b18c51d4e099820483d307a4378841b0c46286a3a8cc830df63212279cd6909e635aa3a7c133072d087636e821d0dad1d363fd8ab90ff91d2e27587fa8e93282c6e683c10cba374c6f1871e8e8f335c13e8cd88e8b09e414d47439b120d0c6c5472d8caa033c32b8d810cb20e6439647398dca1ce23a0c2a10ac21d9439fca910f8d1cf62f689550b4d1b1e37386c6821f2ec45d7810f02260a7a39dc77310fd1ce63758a1a8e6f35846b94415882a0ff239ac3bb05421dcc400472f8ece1f121dbc977076d1cb632e8db50e3e1cae6e187239ba6378a19ec33d053d1c7e2c0857f0862160c1bb848b05fd1c5e01c84328e271ba4150470798c631da340c68114191c0e3e18ab30f891c0629a885e8dff1ba42a486dc899b27fc26a87c30d9a06dc54b85188453133417142238452088c36f46f58ed606a63e081a90f911bce26a85ad0a311b56506840709dd1b4622f84408d9f13644bb87c08a4327fc46184d913fe14dc393858488d311a429046cd836e06a4302421b94121a1434842198432086c18046c988320fda1c7c419083e1fda1c3c387071e1122294c7630a511b1e2fb86de8d8b020403d859c8d87063452681928d8309ec19082fa8cdb283c23e835e822f0eec37a866c822b045c08a8a188d7f283c23e84668d7b134417146bb8d02280a35bc16905351ad6396873909111ace284835b036e1a1225bc4b71415192632486430a791ac6310861f05391abe26982e28a0700d428146ad824e04fc30046a993fe1c742d5853111760ed2351c1d503d2168a34eca0913661dac30846958c3e12d223fc5f708fd1a4e15083bb0eea2002348ca090be617d43b385ed05411a3e47588ed05391a363af86128d17151437486898dc22aa436e46878eba14a2341c8eb0d051a164a989550541131650184c507891a0e3b085288d030fd452c83fc86db0dac1b6450393fe09042814487890e283a33fca0f08be077c222446788ce283a33ec1e303c20a6a33dca0f08b60774220467984f209d233bc1b9037a0f2a33ac13d0c010dee1be837b053519ce0c48a55031519c60c9866f837206f414f466d88361bbc1dd40cf9ae612aa064c9ff019e28e4064466b9a96357a334cd2b1a79199e6848d18870b342468e435586aa0e12332cc87193115d66438c9c8ab7110c639455998be31ca280cc5f18f10e361c68c4e82db05b461544fd982230aa26dc16d184912c66088c24890711842ba8c8888c3110c2ad8c748887110c26d8c6088870e342588c50871b0e0c1c68c3a870705b41c18c2685db0a9400983a905d905b61b0816d18250e9e4708500871727242ac435793c613f2042c3570109052e241814a85830b041c542e585822e841728461176d0d861608361074e2e8a1d2c3a5088516261d285888b0316042c446639bb237a2330cdd71bd1197e6ec8de68cbb375c6f3465b9b6e372232ccdb71b8d195e6c2839e8cab359c6bc46539aca35e2328cd671aed193e6b28d768c97350c6ab46459a4634d231ecd251a6918ee6918d368c73349469b46338652344a186cca3061918a6652830c8c4f3204649462598fe324a2e9cc81192916be62b8c6a8017002c623439d801631121c5cba106c10b061c582c116f10e2e5ba8b8c85ff38e417f43779c7238f2173c2e7185d0d2e1738c2c80170b9c0058c3085d70d2c60a42e78b5e0ddc1ce838b05d60b9c5ef45af869630622c5c34b182d0bfe71d82fe886338bc21844439c3e110a2c4ce1d0885160e70c85d2874b37d41d245819be60e921d0cdf1074115fe6f783a0873f364c1cf43999b220e62251cd8f094615fc6cd44a38946369a194cce106510e4666f8390871333741c4438599b60e12186ccb106190d9e657836686b332b41ac435599560d522bacc710ab7317426dcc4d096330dc1c6cc23070705b46074361976a0b920b6c46102da0e341c18bd717660d820b6c16d180511865cf83a796ea2e2216ecb0d05b90d7658582dc85ff0e9c17f835d1c890bfe17f8e4c874f0e9c230835d1c85118617f8e4a874b0e9470484611bfd0e962588e1287430e8470384611bf90e862588e10873f0e7c2bf8d9e873f128c6d54399873215fc6ce4399894636a2194c399073e0ca4676439f8b0633e21ccc5811a090e461c88399065233aa1ccc58319ed0e462c08d0287130e241c8832919d10e462c18cf4871316046804385870a0e241948ce68713160c67943858b0233fa186c30d070a16bc65e43858b1233221b3c3a506ce16bc65d43678b12331a1acc3a106b216bc65c43598b1233121aac39f06aa16bc65b43558b12330a1a5c34b07320bac5ed8388869705b460342e585ca0e441c2836717b10b960b68c0485bb0d642ba82e506aa0b741a5858a86f3136c01c89fe86df0de4505836f11de28222abce010832380a1a9c8df06a628021e1c6e50dd21bac37385570eea0a8427587fb0a8e156a003c0070e2a0f0a1d5ca0f08ee0eaa2b1ca0f08fa0eaa091c2a702de04f4091454d94161dd42a6452980021e8c3bd87548a470a94294852280bf0a94030805e89f700042b14079854a027403c805e895f283c22c84ae896b0a9c25a44f9929e254427d84f88c470ac444988e689cb13944ff461d854a148a12dc25904b5))) (q (ReplayFast.packedGroup 6 0x13743e047f193fe14cc2d585188e8f320c11a8c8488c7118c15b46b5941e116c223462793560ad22e9c6270ba6320c6428c7b14ca31ba0ecc60503b21612139c50704e617e2359c68b077a0eec08b85f70dbe24dc499840e83d31be40f4465b94021ad435946599412122450d89ab0c21162e2c5865a873f0e7c32d4389873e19621acc35907110d2e1a58c4085cf0b9c621465b8fe2196a1c8c7f11b890ca61c8874706523452477c3911a21234e1c88d0e8733360c1cc467982a2234a1b6c5eb05360db433c478b918623ba022c09f008914a647585288d771aec50646ad82c21ab2343c82b0d0d0bb600682ec879b010c3c543c79bb637741e383cc86d70dac166827909f51fae3f58a028a4f1a6c29385410b49177e34f85e50c3e177a29fc6a10a7e149c2d2468390561a0a22ec88108ba266422244fd890613f2479ca0f0a1e1102477c53711c1239e3b783f491cb13543e348e38a1e09d2470c76b1366217a46fcd810731234e50486850bda1842466c5e90bbd232650589530eee182a462c8bf0c0522e63b586ce81df28040778a3101e122d62c586588f17027c0b1878a915f13d450548a587060e3425f875b183d014e027805304111fe66b784a38ff235fc25145b392ca3772080c1010b66280244ec05b00e2082202ec05500ba082244ac6a70d4a0a72449c021003e2ec45d7810f020227fc3de8a00911f0f042548a0a9117349c4068d28910b349c5388d28899f1e842674447941e110453b84469103277c50245c981fe17244ff487d8a561a6c2ca420b840a0164105487b98de174443ccc7719151f864ff8b870fc121de36d8a9d0dbd1cae2bf87f10e5515ee2bd8a028a0b00dc0de8194844b089428246fd906620dc14e4595906e153c2d2458d8b1a16522e0cc83190a170437e8a1a8edf10143b7459f9922167c6378c768cf30a4416686788e4f27fc393870490e31d8c3a882a0879b0f3450c470593fe22ec26c8604839b320c3828c84807700cc01d80c4839307240e68a188bf701ec2fd486f813a027c14d486d9ae6378c6c08dd3073221a63f88dc290cb01ac42c43cf879e255c505485d84f6215a42dc0e9148a03aa42cc8bd11660bda18ac31714d60c5242bc2fb14720bd2158c2b11435215639886d690a701fc18b484f8e3a14dc2c2484d875e03ca425c13f076121263be8612907727fc088823d0189209650181b1146206ca411c12710430904102468d8f3e1a3240fc08101e1205e45e88b305e510364ff84d90819073e03f80ea81db03b402880e8838f30cc61a81c7039e0a7a28dc5ab0a35127e500835b153a127a046c205011a082240ac0fb01fa286224bca0f08b2125a33fca0f102a0e0433f850e902b283c22f8447089207741d4467f875219fa1a1c3430f3622b23f0c2bb06c21e445cd476d8c4213c435742f18eda0bc23ddc06b0fc211943b6ca7305e51d86167874388be0bca396c2ab05411c7e4ee8a0486bb1c7c1ae876c8e3f28241ae8dd50cc61eec38f455786ba1d0c3b08d331a8234b439642eb8aae30845018c0d0eb60bac6148c3c8e930d743a4465786ba1c7a2c5c7430cad128e3a184a28907155c2c543558e8e0d521c4c74707110b762ab82dd090632721c8c747072118ce3a386328697155c1a548038aae0baa0b6c2dd0aae05b2173c55705cd156e2ab82dd0ab511862ab82dd08c1136e16e855709b51fee16e8557090632621c6c55705ba0e321c1c55705ba0e0a1b0c55705ba0d8215dc55705ba0aea221c55705ba110c63c45af801616ba2c0c35d0b010e961ae83a48b130d742c443a186ba0e822bfc35d0afd196e3b0865a8cb31d8432c43998e860e621cfc7431b0e0e7a3fcc7611b651fc63b08db48e130a54188402f831600bc0c847058e121c14150441394160a84342877508f50a6614c84128fd706b452c81b48fd3283420f817109651f9e641823919091f86035846505e11ef65d885b3175d12f66a484ab09791eee6f18de509ea37346e842279bb61e546ee420d80ca089c10647ad828606ca3a9c4650ea51eae68d8d071a150f4636c8aaf0dad0b0639886a705810e764ab83d11415002e2ab839d00161d6c60f400b8696002a3b0ca0d1b5a0dbc6d7455797a604d45ea435d8aae283216ec2dd0ec227fc26e835c8e87362c6c48743118e27fa3d4c54b0b491e6601a84070f2f04cc0c54487941e11dc243479592de25b41504793867e0d0450c475d8eba1b0414f428f851e0c8430c4791976203fc5d7426784ce126a3c7c04311b22802022c0450f151e364de89c708911e2e01a80308f13056c2ce46918b46065c2ce426b94120a84348876704d61f223c3c9ff0b5a13543798a970c091bce37989fe8f0b01bc29b82f88f0728042d585450b451e063e387c909ba10240c545b78a961872204c97908122822134c7c304d21f02133c2670c0d16d62db85b514351de620383f48e5f0eec39782a08123024414f474187761d02396cd3f1aa635843964773880e28223b8c3bb05421d9c3e4473f8e7e1f22371c5510dc51dbe2008a188edb3754331871f0ed3378c6f283c11b9637423a9c06b0ea51d8e64186f7190912f66a68d5d1add0b961dd855d09790b062a586d685770b0415d82e48ec30d7401c82dc8197342c68d40c79bb625bc6ee402d819600b4063475d80ce0c9417c475b9866) (q (ReplayFast.packedGroup 6 0x28a63618193026a141a513c4d51339216e42d8a00936326c450041619416254c3ba860c82530584094485b80fe094442d4a2582b2054c0ab8412939f06ec4e749cd8722374a1a3c04b068d161634c89cc8347068c2c24a13981a280c610875b1425288e68d8a16866b27a41158c8a865b35a46b5832d066a28624f5cd170b3227aa186c4bf0619288601b8192943f327c4a0439d9bb60e746ee470988ee0a6c16b8708943b30f44ca49fd85b227f203ec2d900f91a6e297869a942f34b44cc45238a82148a50ac33b0d09284e25884be942307740ef829a940f0d4c456430d98ca0c323d4c0390f811a6e34d87a8839335a46b58331066a0cb40e449fd80f60c422b0c8c30ac127ee2fb89550bda1b9c2ff496998b625a24fccd73116a237c4ea4207840e292c10449f7897e31924fac39f0946198a4f9c4bf0ab101de1e580768e5b35a46b583370e5916862a285a0913f343468d472d913e1cb24f8cd2d133235324f7c9a3000a21c24f6cd5918f610b464f894111a631dc645863d1a3e326c69883591326342c32589eb9a36155a4f4cc6512fd279e002856c93cb0d646328c9b12ff31bc43d8c7712fd278e6ae87f880ef0c6c18b828d00ed278664d835893af2e144ff8a0117361ef42ad4109821228622ebc07f0bad00ce0de80330c2d14864ff871d0a41114623684510889275632e88690e471c8c32b4561877615824e9c4d50f851e566ed87951bb927466a78d5d095635ba4e7c23f031927362fe88cc8a7313c4171412983c204a21dfc539077d13861ab84e089f713ec14d49b180fe216a4d6c9b1135a286a4c4c9891411272e33386689393216c50049c799061bb464249c1825618024d5c6a7135526d64da8a1a934f2aa44d349bd91b222b20d1c1a3076926ae2a7805c934b02b44d24331866e0a7c6b483311ad525ce0ee8972934f054c0ab899c934b02a40c5478382a205544ce45b78a5a16da2d0c15702aa146c2d08a930f05268e64182351909267650586850c1a12dc3ba898d8bee0a824b9c1270c011c0e2fb84b68ac31c0c26a8560896b17f425a4933931a0a8248ec95912ba286a408c4d10b091e3e3fe8a9310011d263c788ac8ceb209c46888ac8b071ba4373873910220a8227dc2d709f5122e2c1848a8a4314dc29089910315198e33a866286bb19d41c8835d0e9224ca452c97316e62292186c91d0cea0c324cdc67506b9155e48e86750aad195e33a86568cd3247433442dd96e625cc16e464b923a192a252c91d094905b65b9816c8ab72dcc4b9855a88c32dcc4b9846089b72dcc26d47fb96e625cc3fd438d96e625cc1c642bb96e60aea25fc973097d110e4b98b73088516be4b985ae801725cc0058c5718d910c633a8430891719d42454999923a34fa4cbc97318a926564b98c52932724746a04991918613742c2498f8266116c1cd498d8eea1a4c54987fc8a77236c2758734889b283c226846d08910efe29d83bf0835262e507844914c61102389c6e70e252626099845b072526161158c6e8f2b0e7415487949307283c1af81dd05ad25fe6468c5b0ab125ee1188a1889c7138c11445758aea0d624bcc8d91261036e06d8093053d22164428d168ceb19d45058e29138a38aa33ace29090238aa1d9cc7d0b3d08e61da8a8f076508d611c8235053d04a6094867492e7312462586ab8d5628124a3c9470d69212e461884a923f35bc48f47a590d2374a3d1c7a30f4a0a7235bc16b0d6d25be45b885e8ccb19941aa496998c621e24b2c36908b61d3a1c1cb7314022e743c8838292c710241fb4613853a1bf430947e18256048a1b0cb7306c21f8249acc6518ee24d2253c47d094d25364698d1e929711641b4849714c611223a7ca09080e1d3a350c47d059e117c1f78a8508cd01f603e83108d3f1a7c350829c92930da435a49478d5628121b0c36105761ef45ce489989a21e8445d87c6909713443e3437b94160dec14b884a8e5b0cc444c872c928b00e43e3494386b2322c64d4367859e0d9a48fc4a31b7d0d9e1e5828f062e01d414f405b85e6016c17d4359923e0d62186c91f0ba631f41868c8f0c66327c3228367094a234c3278d1f116a34c432e8d41121e195a1aac91f06a9250648f83668c53247c314493d923e0c32396c72d053d0a2e166828b04e9198e6e58a0b0722374c1ae86631b7e195c6dd84f51bc5113e227845512250ade22a82b692770b5c1f744df8f42137a49ccac71159125646c8494926f27fc46184d90b091d564ee8a0e80bf077c16c807b00bd10b6647859f0ba21d521e7c47708590e761e7839d053d0dbe1b78a0c9033349c40c8d28926b08ac64549339b7236fa303ca0b0c0e2b24307493191661e6c4564415941a105452b84ba925b2344256450b9a4e142c694492b9416108c1ec46238b8e188a2e5c5c50b9612a2490c6eb0db5247e6548245194d0b9e1738c211851247669d8d3905a116fe50485ef0ed6169e2d38ac90a0d16e62dc85bf0541246e01c824103251a462a8869087b3282c23c83d89233283c1d486d0882b0dcc20a404582d60112176c86f05d917d65048611156a17d248bca0302ca0c02489c1bf0376286202ec52d0b49014e02e889d00a6026a487cd511bc635846e98d7311be21a2485cc0d09fa30f461f875b183e12c2483c9c508ee181a47fc7310b4523e6035820491eb) (ReplayFast.packedGroup 6 0xc4d146698a8a1b820cfc19f033a03ca311c65d1a9a195c6b1886c8327064c5048369080e26222cec64f13f1158e3d383f48ac3201c31145578a961672083c107176106966378b8506c212c425f855913fe15d454382dc83272834501856103260fac2ab41938ac228345018881032628140b2893106a623645008251136206944b985628ad72364398868b05f9155e49888d914020f8e02f83cd0a1d0bf61dd869309d60ef20c9cd7b141a1064501841f082e155c33485d1181a200c173800b18de18942b08deb141613d43cd85991b96345c20e875b02ca22cc3b588810482281403589dd1262385c46c8a01173a1e4415d8c9709fa28746348c7b191e287c19483e3048228c4167845f06be111c17e846d03e60cfc1a080c103250f8e5c388a518ca29ec1f18d07152227b20c9c9130325155e2b08a0d14062204502855703b625fc2b145579102283445985611406107c3cd8a05082e282c4ee8e17181a200c1738c5b18ce31bc63d800b0ba609046f584f50b32372c68b875b02ca1dac20c8d7b14a624c46ac88d914022e743c882bb09fa2874631842d192e155c4408a030ac2283420f88b30f36281449888d9192e303440182e718b6319c6378c7b0eb62e7415d84fd143a10b46318a5311ae232c6bd84171416277470b800b0ba609046f584f50b32372c68b81650ed610644ec856b07c6341c545863313da36e435a8133131e1e644c1818b0f02255c4e287010f5115ae6378c7b085a385c3cd88b31a0e18cc64b8a7a8aaf287c5c38329114a191453d89e907c6278468388ef1a16347c2b58d1b0c962a442ab4a959ade0e622b1c1db12620d4c46c8a0104a226c402189dd0ac52a466dc8133131e1ad43cc818b12ae260c3d48945138a1c063e688fb0c1919a64d9879b141622cc3b588d10efe1c043344a8d92e2253c2f94669932620042eec5f707751586506856103b628144ee86a08ac327fc5068a030f36105c505816511661dac20c88810cd21e2c50289dd0bba213c0f884d5059e158422f8521088a111c240836f133925fe09381228a4307cc0f785208ac326cc20484070e7a1582334c79b1af6316c5028a531262277446588d713b212ac70b8d590eb630345c2836109fa2874631880305ce31a46378c7b085a002c2e989ff1bd6105c20f85991a2e325c50f83290c8a284c4bf855913c223bc68f8d310c96193c6838d0b1a36285c4cb8d611ae6237c1cf8663094627443348667151619921ebc8ef07ae192a545c7630ea217044b8856094f731bc6f5859902ca0fd453d84071a0e202c4028db910e227b2544cb8513fe282c27a8dcb0eb630341b78369134e36e464b89e111de347c2ab8d1b1a1a19941aa8a878ec615b253dc16514f60fd2441c8ef1a3d0ade01b861680f3078c03c424b84960ada2fdc2d70bf513ee28784fa8e03220c3804a838912286c4b885f895032a7c3704a7f8d1e1a3414e4a3b871228ea144c9ff148a0a2253ecbb109d22eba53dc4090f9129e620481ae887b117c167843c94eb076c48c4a3d916a28f2539c4a5132a28fa429c47d10a529be14e868f0bd2141a4cfc469133e111a512c9d113e9080634b87130d9507f610081fd03150dde537866485ff0ddc17f49a79416269c5124a71916a033c51e4a3b873228ea03ec47d00f9115e1678456875711dc4c183aa94df31bc2ac423f847e032243dc87b13c129b64ff88c309a2213a535ca83088129a615d84b094cf347c532cd311329297e22f806b0411206650b89991032199c0e68664862b2384040832706292976683862894a7234449849939416270c3bf8606866b316c6318501066925ee6b18d728c530e142cc8a1686ab316c2308665130a0d52106c175041908ee6418c85047625ea1bdc013001e0dea2d0c5a114010bb6009801505d90ca63148328927b24f419446338c5218ca218c93d0c650dde21883768c97264c32549979326354a4cac9931aa10d2e1a5899685cf0b9c4cb4941994225024c8cc3f1329120624089c5141511462288a0e902320444ff494b932227fa47fc94b141d1a863508a0e894f129c50744a18812101c25084328d3723fc500467982aa19e21b8c82f0d3504a61b881288b0b23b42c24239847227fa4b2c7a10d7922fe4b28a088c4722fc311405f813a017a145c27705151db63ce876c8d2b1a9447685fd0d29036e03880da926b24d44f44057806e03e40de803f00ad29460de83dc949f183c4ad841a949b256c15a4a4b8bfa21522dccbb1175e16e4087491d923a377242ac55110a929262a48698948f199c3348d4e8c0713e430184888ff7116c220428993fe13e43428533047109d6144827486ab1fec1aa43d79a3e34c21eac3d707aa0a7a522c7250e3212224acc9591bb9243e645857486b3193c46988b51a3e197469886571326243a16ec2dd06b1213e42789fe93f335844fc46998bfa1a6436d4a4382be0a72520c459088d28fe3278d61116a35cc51ec8df1477372c5058a091b7213d44ea47238cba1c8a51cc4bf0a0127d646f89f4946f00e40c54a2d832228b40c742eb85d62652485c90b132926666978998946717446454a3194f21e2a4fecbb1020a2eba3b2c34f13f904263b288050f8d041e5d78107021128be34586c7054128ae2cc89ec8acf018c2fd43dd9bb6377425483dd07b6159a2dcc0050b71)))) (q (q (ReplayFast.packedGroup 6 0x10426242dd86c2120c6148a1d096212fc19a8c5b08c20b744c28574955b1d1c2dc45bf8b7e28223b2c477052e1d942f54aab8e7220741844aa792ee26c249bc52d126d2086099882093d720c441689ea94a7209c5294097812e0c0254bc259152d00c604f8030954b076c6374aa1894a193a54ec013002e2a7254fca1112312a761c0893493f3011414d437993ba283c54f837314160da4504869506f21e9c4bb88b30ed627e43e487d715390de64ee8a0f153e0da450489770f3627745078a9f154222845528a0100920da4504838106fe22e44d889ff06f2017c437850f113a00c2552c8d915432a8445988ac954327745078a9f06d20dcc5058a1594121dac50a4a9f93ba283c4ef8a9f1382111c22f4a9f93be107c0b284b29277209c46a893a8bb709442ed4a9d8f4e22cc45647fb94221fea45cc8c3117116fe4d985be953717f42ef4097812e06c254cc9dd141d16fe50489770b7d08961ad85091389014e1128053053d23c646184d908650ffe50489770bce23c41ff44c98f421322047c08f040522760b8889c952f05141804233846e08cc14f46ad83ba1ab2548c75b14392a266f5857e8db31b6455886da94cf0b0c3cd880d0f9116ce2d98dda94b3133c36740658d560dd2029c06500a5292e4bb89f8944f11cc50c4a15941225dc34a89f9958a20bc16384cf099127ae0ed847d07dd27164a78951142927060ee81df0bd525664d98a6e927722cc26788ac90f3318c43c89e08fc3076c22d87e1127512163988484927711f449d495782de077409f89c086f7282c23b837a926b107c3f4889d096524364ac8dda913b05bc14d484b991625021eac55906c2284a082cbb1175e04141ea45bd83ce07e41f743d591260f54083449b8c1a2aa423d41a59102069450643e39386292a1ebc8d314cd0e6e68f81fc82a305442f6820085c709144a5426793fe13542d6860483fb35644fc41e98e521b7a0d2ca91140a280c0c981a5080e28243b5840907be20c44168827105e2b143cd87c9035220144388c6f181a200c173800b0c4a0d7c20b8a0b138a385c20f8d7b1412166427a8deb1a0e36e468b8dcb0eb607a41718c5b170e319c1b08c7b09fa323c50e863318c6325c4f641d7913a0a7a0d2ca03083e1e6c5488193104e35644168e17158a20bc6bd84171416075c50484f51b7220c46e58419140a1d6c6378c0d10060b9c0058deb034a37ac20f8a090b32356470b8d7b082e282c27a8db91b9631bc0fe83eb07c6325c54b41fd9bd6107c3cd85991ab2385c6bd84171416282427a8db91a2e372c3ad8c6f181a200c173800b08320d7c4e28d0703d2316c6338c7b0ba60b8c5c3836109fa2874631842d0c6619140fe88d9192e126c4f641fd8eb630341b084fd143a341c68b8a01173a1e444528c97126a287c4f088d3073506965c2836109fa28746348c7b0ba610b46108a13126a31944a0832903fa06942e88c9713d1069650485991a2e1d6c6068b8506c213f450e8c6f10060b9c6348c7b085a002c2e9893512820ca4322879b141613d46dc8dcb18b615640d288d9192e27844778d1f1a62192c4f58d0d093619920d2cc5b06de269c3ad8c0d170a0d8427e8a1d18de200c1738c6918f610b400585d312820ca43228b9d151206941eb41fd883e166468b875b181a2e141b084fd143a200c1738c6918f610b400585d3126a2504194864513fe37ac70b84171416282427a8db91b96296420c835f03fa271462d8d0704ce15644698575073507f64ff85210e3a14dc220894b03f9126e3b1875105f90e6e68f89f885c7303440182e7001635ec68381e918b6319c2e98c6f18f6107c3cd85991ab2105c5058a0909ea36e468b8dcb0eb610641338c8f0c66191464b8a1f11a6347c4fc89e1191631dc6318a1d18523082133c76b14161d8c3a883bb10961f1c3478a2683d328243b5841f0b32105c50584f51b72345c6e5875b18de303440182e7001610642e889b30c4a07a43cd88d9153107a65ce82bb192e13f42188a1d18d227b46328a1283af2a440c98419140a280c20b845b06d204cc1c98a0b0736255c418882d0892271454d82c708821aac5628a590ac61dac54e876b158a04cc505824104ce06440c5860d0f06126c0e080390b7a1ea43e685fd10121f3c1dd8975121a0b1c17187110e1e276c0f486dd03ae074c15a861508352a764ff84d10f8e1f0440588fb133a18340ec87cf0e1e259254dca0b11da17f424d486d93fe230c4364a9994121a5c39889db0d160bf439e867912ea1a3c27886b28ad71e6c34b856a952f341c68b875b181a200c173800b17360aec27e8a1d18d231ec2e9842d0862287c32288d31a3e27e44f0893514252a4650789dd14092a2e26a860488331064506438393fe2e1c1c14a719b7235646b0865514e11d6600d8019003a1d624ebcd310c951ef65c289ff14022e6c4eb87bd06ab19942e8835494f70d542ad85d10cc928de2a2856e94571dac4c449f99a0e16646858d310c9627aa4facd070c52203c4cb89d11ac2033c4fa49e99a2e31bc6838a2a939710244d8c76b0f811f2e3b587ca92ff1a1434e48d786d21b52465c8fb0f81088e36b82230dbd21b640882c6901f345c2cc89ca844707541114583901e160a3cbc54f10fd1c06120879684cf090447d8133146e10ca111c49b04ce088c15046e190e2) (q (ReplayFast.packedGroup 6 0x287c1948deb0266101c0b28521031e203c2778c5b037a372c63183dd13d1094e4ec81af05c606bc343840713fe2774507836913b61e6c461841b0e3226bc1dd82530a5a28ac10a86ab03b61bbc39485f706ea1b7c4ef86b10d76120450189830f820594013857104e6185a129c9ff13b6106c38c89af0776277450783690472094c12689df0d6a283c35581db13be17dc36f848106be0b3a171c40713fe2774507836905c6256c20385f7136e12dc501816513be203a171c3bb055214cc44d840d08b604cc4db86f91406059430789a9117e262406c866f005e0b8c30b460f856a25444ae839484e7070430a421593ba283c1b489df0d6906be4048807101627fc4ed89dd141e1e6c4618a090ed61a0c4ef89d9051206bc139860f0be626a420d89f509a226bc1dd85e3042a0a74163852d115a25e411c83530fa61f34274872d08f6280c20b837302ca12cc4cf8895130601743a4802b103d27d650489ff0f36230c4d849af93fe14cc2e28238835f277450782cf141223b41b789df0d061dac4ff89dd0f36230c4d781af13fd26be14e82c70d4e017445687d30f9a28245078541077617dc1af872d890211dc303460f8e321c944038a090ed62914546841a872f181c307895d072d141e4ee8a0f0a0e2824506836915c1141e4ff88c30ed610ca142c68313fe230c55c81d9151e0a72139c76b04e6141c29e89af05120a142cf45f1935225442fa459f93b629ba2c3c68313fe25c44ba88c315720fb42c381d9067a0a7434285e30be22a3c2ff89a9108a094c27688ac86ef1e6c4ef87e91a2e1664557876b141a05c46f58b8506c2120c173800b13fe230c559890b094231a454e83f50ba6282c6e5802709ea185c68387c711ca35ec4ee8a53037a201470b8d590e5a284c4278c65066a316c63e859f128218cc46986451a3e34c4325864f192e27840fe8d0b1b7227d435a81db10e20dda559caaf13fe230c5534aaf93be28340b88deb170a0d8424182e7001627fc4618a091b760da468387e91a2e166455787a7004e35ec4ee8a531c2e213c62d86b518ce076c64b85d318de10c463d864515c2102454e88eb1416372c0ec8ae3141a27fc504836911862aca571c7c711ca201443884a9191e287c1cd89e1191631dc631861895c327fc4618433156712845154aaf941a0da420386808fd3283415787e8953b283420b837307f52a3e1dd868515c12a364d485f2945709f451547ad9406105c3d64a83951e1f223a9c2410ea5289e2368a26950304bc0dc8a2c83c307840f185ea8f3b1e7435e4a5b89b21c842c7462b87760ef21a5c34b18660b9c4018c0d14b630d2164c80d0591059e50181670c550d164ff8039068929be5418a08852b133c14a47e18fc2283a3c0ca6f14110e3639f8780847b0e3411e47fb8ff6283a49ac935141905460ac815087570eac5074a57850a2aca475c721155d2126475884893572a745064485890a28024abc37d12ad092e1a0824a88af115c507473d951a282224cc73d141110fe5078499087d01e616a80788137019c04d482995021b7a022c2af0089175e41489aa812302446b443b1803a00640e340bd817a03341d841918bae2802017c397005e06422a1cd61142e1442292c5250a850ff650684b314ae0ff2570c5e30be928ee50488e91342086a2afc4810abd14466dc85108567260415945119ab2033c25e8a3a88cb28242328a0904f21442231c40b08c52b7e3bf838e867b1ee41dd87b503b102466b58337067900be017809095bb01041e24235846a04b410147878f0e0a82547ca8f0f89062612081330e0229540c441ad952e29540d643b58e3a18141da84d50a621a12034c069064b0c9417b48e391c60a6a03cc06300f12b6e4ef8a0495b31ce434b868895af378c6e9886911be2b562558d7295a705941fb4ad188120fd2567c4691342262a446c5eb09752226444888d143521263af8848950f29ec543866485bb27fc45d8786847b0b744f042318fce071a104c23d04620822566c06f00d61032016c02d07952b2e13e82f095932804437829b008603ca045ca03053e19bc0458824851f280c0b28417051e15e409d4ac780be27e215bc2b7053d23e612088f88277280c337829f027620924fcc5eb13f12aae06080c30319205637a82a0847f27fc04f80351432205411f42ed80f60bb22b3c86f079a159c14d4a3388120fe24f5c1b1028a1314321c73107a112fe5018165083e12fa2edc9ff048200dc27b4511941204cc288449f905a27ac5074317910227744c543099406107c02485da822b045440a849e821b2aac40d830880db27fc033833f021a0312028c06d00a20c5a30cc483140630846148a90885b318c63e842c859b27fc29b88b707690166038805905e90a56357829c81ef0b3414a861881370c9403a80f70135025e0258096888704d412280390c86062a16ec361090630a450e8c65088628cc16e4ac589b225dc3264ac394021a144e284eb06b52b0650681650822100c1fb439b9a2e23bc1cd48e59016239255fc7a70f8d24760e98688817324746ed40b7816e02e40c5482180c2208255eca01173a1e4426d4ab993fe230c2724ab78e521b7c559c6f1022d203e5068363082e0fea2d2cd07101d150e2a185a495630b3c416847708912abe1228133031526161e588568f3309043cc44bf837a) (ReplayFast.packedGroup 6 0x34a2136c7f704da1ffa11ac34108c5082e1908235079504ae09580171422116c10546059402236c24245e3928a1f242048672863b0b3c1e5831c893b11dc24e45dd94220dfc1af41d58dbe075436b459f94022364284424589a62a9a09bc137099e09122b7c5350add161e0218a0285cb1a2c36382e5126515d62b587310d8d15c650685eb096514ce50181b3146a06d2296ca010aa2235439885a28937126c505451f93661bac44b89670569108621080030121146644888c48a0f17cc2048ad289cb102420c83fa89971bfc1dd443d881213ba1f8c8b114350e5e37e884886ef1bfc39a403f807e03ca19ac7a704c10b8e55a87c6854f101c40742898822107450c428590160ef2016c02d05ed04be0dc812f03290a06405874a84ff22cc4d842739b72358c32a8ad5147909c66a682559ac6195445a865d15ae195a129ca171032204c693424d895635ba122c6210d5d029e5078a6b0889028605080a705e5085646184d912ee1f2a107c4dd0f8d06be2408477079e12da0c9c1a507f50526500847d00fe094428f80eb00a20a7a02ec9df13fe06bc404880713b6277402e8831105620bc0a4835f0902083c4a381930e4225f420687050d620cf41ba883d108a132c1268a4d0835064e10a89ff035e276c4ee8a0f117e064c4ae8961067a1c9438c841a832708546dd8599035e341c5c2836109060b9c00589ff11861ee44278c5b18ce174c405880500ba20c452989dd029219b44388c6f18f6323c3198c97143e234c31e8a0f06be11dc2048e171af637746e58c6f032508564ff89dd035e05241078a0f00ba20c41af84770902276c4ba88fb12120b8c25b841b0bee1c6419e420f835e341c5c2836109060b9c00589ff11861ee44278c5b18ce174c405880500ba20c452989dd029219b44388c6f18f6323c3198a0f06be11dc6e584091c2e35ec2cc8a091b72285427a890b18c631dc645894111a618f40c9c48305ce319c63d8c8f1216318c63b8c8b128237ac5018a1302ca156427785750735052602e81af13ba283c1b7836906e61ee46e58d07170a0d8424182e7001627fc461884f18b6319c2e98a15121610b431981490326285464b8599170a0d8424182e7001627fc461884f18b6319c2e9890b085a18cc3e88d170c8a28246f584f51b9636e452989dd1c2e35ec50f839b13c20cd45094193900e28244ed880b12ea0a2423d8aa90c1905265c2836109060b9c4ff88c3109e316c6338a15121610b45048deb09ea36e44ee8e1714a635ec2cc87db1a2e284c322833512820e6c64b89e080bb27fc46188071016276c4ee8a0f0f3622b44ec87d30f9a052402e836906e62824144847b1552183202ec14913fe27643cd88c3115a06bc4ed805d02921a1c3cd89ff118622b43eb8d170faa37ac5c2836109060b9c00581af0f72213c62d8c670ba6341c204880b13ba385c5078a531af6166409b819280bb085438c841b05c627fc4ed89d90f36230c45682150e32106c38687cd0fa60d4c3dc87b1100e202c52989dd141e282414489a90be201744ee8a0f054e280c1078377075611ea02eca7f0a5a017428c896f01020b3c0e9832704e2186c3c183ba842b1a1c3dc87b1100e202c3cd89ff11860cf42728605053a08544ed89dd141e1ad41f886ab072e260c1bb8a02842b28242c382850bc609544d4859e82931e6c4ff88c3115a1f5c68b87d51bd62e141b0848305ce002c0d787b9109e316c63385d31a0e102440589dd1c2e283c5298d7b0b320dbc10a81370292064a10ac9ff13b2230c3d889db048a1c6420d8215050209fc42f8533022d08566838b8506c2120c173800b13fe230c3dc884f18b6319c2e98245192e10c4390890b18c6201c4ed89d90e3202e420d870b0e1a0dbc3cd88ad0fae0d4c6f587b114a6277470b8a0f1af6321410a8c8513fe230c4278c5b18c60dbc6f58b8506c2120c1738c6714a6277470b8a0f1af623ec35a83f11b7607740ef868913d2280c0408dcb06ee1c2210aca091b7226a4347852d00ba25bc04082cf087a0c9c30d8dcb13d1064e15186bd14061864358870f0d7610b45098c9703b218cc50f8165066a12a432283fb153a27840c98dcb01620e6c50882151b7109161b7879b13fe230c45689d90f72276c4ee8a0f067a13943478a090d6a0fc4355839713060ddc50141af93be27fc52981af13ba283c1b483f104a60914296880b100a21c470b8d7b0d6a325c28388410ae2136426e84d10d1e280c6dd82728a0f27fc4ee8a0f035e0da45298c9707e2251c35a82450a660eec296880b100a21c412989d913b6385c3cd8d7b118622b41cb89830546141c34784d909ba36ec1398a02872f1f343e985f7090211dc55b8a4e848b27fc0d789dd141e0da41f889d908b6276c3cd88c3080e04cc51583971016201443889ff13ba283c20681af04a6240420383691b7628ac0998a531c2e35ec46189df0d6a325c2ee879b048a280c47a86728bbb252c1398a02872f277c4a3839713fe277450781af06d2094c52983f1081a101c515857109a2277c64b86b509ba202c40288711c2e35ec417868f1b7609cc5014397915a25bc3e987cd059e12bc2438481072e1c644d785dd156d0e5e404841b0baa17741cb457193fe230c21943f193ba283c23e89df07e109ce5c2836109060b9c4858c6918de31ec647800b0ba6))) (q (ReplayFast.packedGroup 6 0x6ba05ac6e9016905b64a3816c930f34cc4ca49859a66265a325cd330c9523be698899686cf23bc1b3498391de3482469c8d306cd25f64698d20928332344a0496f991a27824b4cc7b19210d2e1a58c6692cf0d2c634400b8696002a173c2e718cd25261738c68914b0b9c0054501914a14022acc8a50ab113f64528c6486c30d8427e448386c2120a15dc2bb09f917762ee8a0e911b223450647638ec6280a46bc8d71419183e30789fe8be3252450744638486118a11ac247046913e62f88a08826f050409b41e3941e11f40f182d909f104ee09d8a0292b713e450742338466282a095c00f02550a1e1438a5690931e7c419884892a7045c50f46398ba618e249eca1f127918e631c893c928f0aec24148dd86e222dc16387a3137916c663785d10f050cb65008b9d0f2205b20e4c3af01a107161a58c5b0016319c2e941c38392070c0e2832c80a3280403a805101d506de40287310a8a06dc36e88dd098514662d8851888c311841aa42539a2e346c68382529273106c50d8981100106b65018259028a06b2411c06b08be208a48dc20301b6215a411c1dd10451b5e2fe86d6904300540068a111041128648d84a1145916ee0e0891a83cb16ec2b641d183a2079436e493395020eba42ec3bb05c6058a190c32110b9178e39f82410bc51dbe12782570edd205e3e287c304fa205a004c41d001100be1c9802e8d5b008c356439381b20e4a276c41b09da2002495c8d51159242e1678984897b356425e470d8e1a283a126cd490cd6093247ac39b13be281246dc9ff09b20762345c6970e621a2a462c75b1405226e501891302ca2092225c45f11020dcc2254667942e26644428666912301ac046429394160a4c49548899186239242fc9770e5d18263b38609064d20e63af829c8f6328340b28a9c83d3130c0f4841a8ee736e46df89df133512b646c84ac8ec70124229413b82ca008c00f801b082e04ea34eca090bd21a72386c3730d79124e20384928e0b0d9c68388d28d5b0074146831c835f1a1434781ae8c7b0bac3908a048c7310b450f461b8e1a282a2eec83908be13e62228a8507dd124e1b48a2a841f09f41074139827201da199c135066501de23e82cf00ed10be30d8d6886fb0df435643678c7218f44428d1e843f11dc1b3405b80b62e6c15d890b0f62284a08bcc8f154a31ea02dc05b173a0aec48587b11425016e02d8b8706c2242c3d88a1280b7280c02d81651419016e24982eb0f62284c1b08b851406087c505842f09260bac3d88a131406087c5058c9713c2076c63787a7140a276c46c8361170a1cc402d86ab117624e44ef89d9059e0d7c240870518b6318c63b8c8b190a1d443388117003a0ef427584f8885f0f343b182d700b6281464b89e1117628340ed8c6f0e621aac440848d15a20fd43cd85dd080e12045048705085e25a2382c6c7141a2364345856b08322aec30687050ee5124e501805b141a059424988408ce309044d180370ce1211613b881e90831d8c3f48813002a2842409ca0d083e15c2258c3610961087e4098a6100b6281423b821f059d16a62a888db0b51054638e853713660542409c90b0f62284a05dc0bb01e5130e404880714ae130c08b4763801e005c508443b91761e6c21740b58dce157405a442f8ec61d440b14423805219f210fc42313be11220c6c481043d058e1dd80b593a61dc202dc43b085e02d440982eb0f62284c15d8b9b06c22e1c5c28a03079a1e9c01a8163117628341b483e51412016c30b876b037a23940c6483d87c61bf202dc857103e19dc555805a903f008c00e898485e728243b389530be506360f984f8817f239440584d506b5016e02d82f30cde02fc0c648198dfa1be2409ca1106fe283227ccc5b03b6318c64b8c6f18ee27844f78c8a83e707bc0f9818a876b13e41da40b5816a2e6c15d890b0f62284a338cc830fce079c33840b5816a284450182eb0f62284c1b08b8502c600d41e6881318b6076c1208c63192e31bc4f08c77141a322c1f28c8303ce062a409c2eb0f62284c1b08b8514060f3401a881307ca2832409c1f303de19ca3ebcc291439155e500855705391f4e16389308f73325c50f45f38be628223d8c1db192e27922d3c5a71411108e15d8361173a12545c3437b9416108c1bd4675916e19d23c1cc7b191d1d764fe89ee8e97345c2cc8a22890f283c16784868caf341c46986568e9322dc392c5370b1d1c662408a2e8a8735246ac8d070b32342c6988d1b132a150a288cd610a211c3e28d860e8caf36e468b85991a3e191432b43a386de05141d1860a8e1b1a1424d4225844a280224ec49d141d1c265078477087d04e609c81b90a6516de41785b68e0b12cc1fd87a7081222ec1dd87710ffe05cc3e1428589d60a12307c71d0c1d087e0a2821f10a91be645d892c8ddf10243b84217842e297a10ec7310aa20872371c7310dc51af65078479087d09d613b8274872f0a7426783968d771d9c15045f38be62a8c2fc464d8bde1932357c50f0d0f277450746579a6229ca30dc8891ad5109626c8424819b033430cc02b05350d6625283588c1f14c411c460d88320fea284ca41141d0a2650181bd15b908ce3bf89bf130e1832117c233045e08cc1168288845f0a24117829e864b11643ae406780ce0c921adcab50f8506de284835b036e0a82129ca1704a6) (q (ReplayFast.packedGroup 6 0x280412c80751392166c08082cc80130024026c2cf13ba283a004c79b141a1cc438e804d014a27744ef80bb1416325c38889d913b629544638259009602bc0da80510012037c07281cf01d628242c281e280131c740da8a0b0e22277c52a8259009600245008a0f0e3a0d4c1a8830b115a113c2228449095e20dc43a883310e60dfc50481ff0546134433e81d905be2172004c00901d628242c281e280a3341c610800b0eb62e744a38c29143a259c2e984310e3a231c0258259015e06d45c28a011bd6385c5078d7b14aa07040df81b9037a12ac6a48d5900a2047c09081250b32037c083814909b616c44fb8a1f10f6234c68584a51306291c3278d6103ea35cc0fd40519a0e3084005875b173a251c6148a1d12ce174c218871d118e012c12c80af036a28046f58a0f1af629540e081b9037a12ac0288d591b96282c70b8a0f1a0e07040de84ab1a920d441a7844f1a2e166432284a50c9e17440698e17141e12ac6a488ff094e254c32b40d38b62287c32b894d07ba034c24b4051829216c450f8051023635646a48d0711a61294327871d036a282c6f58e17009616640fa8a090cae107c3fa87ed076a06b423d83fa83c7270c37c88750dfa0b7c26881d910b903ae4e18a01141e101c46b8369095e183418788d10df203ac43a82df0d26172430740098e22277c507825908fa23fc0048a09089e078c18b86af05461be441b883303ff161414e41fb9b7228f20facd591b96282c6f58e17141e352446b83dd092e345c4a680d394ca35846b988df073e198c39184a310d212f46dd8a171a36342c02d85ef158902ee507849d14c20152028ca0f037206f4500821f1ab235ec33b81bb037e12ac6a48a2700a20c6c337828d01a602ec2488a85089e0fbc0fa82f48177385c25787b90cad02960528a0c815f02bc05d40a593be341c025825908a61e6c2cc8165078a10643f581451a2e12e42558d490eb630840058d7b03f602946ac89dd1bd6325c5078e170d7e31bc2e887310c4a2e7421889470c8a30a42528a1d0c9e259c2d88a1f0cae2534257849714ca1cb46b087cf1ae6237c1cf8663094612f450b8d1b1a1603a402d41fb82ca282420389dd141e125c1b483f508ca04cc3fd81ef004e06520dac197151503a64bb8996814b282c3bf83ed0df1013e64b830c809b2774507845f009609644ef89dd192e341c026804f0cee28340b28e17141e37ac38884ab1a921d6c610800b0e3a0bdc17d80a504fa056c26e84d9181a0bac4b385d3086203a44ef89dd0d7d03a663785b10e62287c5ce88d314d212944fb887b1a16260c523865100aa282c2c281b5141a05946f58a0b0f361f643fa8a831a2e13941b7836901d2150a0dac1fb173a280433b82f7037e1d6c0a281b483f7245c0fa81fb03fe111c1ef818a836b015470b8a0f1326118c0fa806b12b617c42288b8508e614440838a7a81d321f42824055941e11dc1b98448809f19dc0dc81bd117628340b28e17141e37ac610800b0e3a28246dd845906d21b0420384870daa12bc47f832505f21e141fd866f1416372c68b848118de2e1420681a30832224c4e3804f00aa16642ba8625181a0bac1ee80eb173a10c427e8967061635ec4f6404d93ba283c22f804b04b22834229879b0b32345c0b281b5028a0f1420c84b91a0e22ec4ee8e17192e37ac4ef84ab1a921d6c610800b0c5e282c5078a0d04b2012c1b48407095e23fc24b83f5090201cc2ba81f505f20bc4181830504f203a402686188c5f282431789dd13be1afa317cc6f0ba21cc44c98625173a356421889470c8a30a42528a1d0c9e259c2d88a1f129a150c43d89f714d230345668acb0d9d11ee1b7847a8c0f1ccc35d43a7868e0e9c317459391da2332229c16508a50fb643986068167076c35040a591760964025806f07da163c05280b30b2603ca231c48f08c508863998729135907e60fc82208d6f0a6c35b87988e93265450745cd81fe1d222e5c5cb111e173405c422b8456250a535cc5b1465299e468834294bf11c42358a188e8701ac3a149879a0e0e14314898704e11a1e1b4868694af101c540497d8b62316c216477d941a107c1fe46d98db212041af47259a1625f2346c71d0e49141614e86fd0efa1a3218cc2410266101c189c1650a09048e1898a770631003e007867d02451c3e38789fe8983236c26046919a1a0e12044c4071311021e0448087031d024e50088d50e621a42047c093011d14466a48d59070a18a44c38510949f1b740d686da949b325c50f496b9bb625ac6ee49d19ab22742525c9d7148a192a523ca65130e29164428d1a94831b7454b86d88d771ba4373879b0f62102445d810d0f861f2426a86ba9323283c0ed85f0807f280407c803e91d7101c475436186c2264461084b0946b291c6ae49a188d226842224a339472250c4b78a1584562662509c75b143927d63ad89f2839f280412881ce93cb28cc53348e9910223a4507836f08ee0d7c16749e1910223a450782cf06de23a4507847706bd274e2a7868e8e0b287c38245838b061c4a4dfc76b11661f224d7c76b1495266e43484a30ee5266663789f2932f136445d87c2922b31dc4254911922224542194995942217c224fc82d141e116c24f42bb857626446108a68927b27dc46246398b5e18e20d7c8a51292174c2d8893c827304e4501414d829a) (ReplayFast.packedGroup 6 0x17d45cd89a1128e325c614843103c507be0b18977181a0bac40189490b6207ba027c9a70c361c4c15087ed0ef61a244fd81c11a2e165c2a58c3317360a744a38a9b181a0bac5348949009d08861ad8c6f0ba2041c610800b0c4a1e6c45d89bd14161a5c278883d1ab213ac109868b1bd6048400489dd1c2e35ec2558d49090228bc4ce82f30fea25dc60682eb100625242d88d070c66195c64b8a1e820f0d6c50586970012084c0838deb11da0dbc167871d13ba04843ad8c6f0ba22e744a388a50c4a28340b28e171af612ac6a48d0708be110464b837503ba077c218815f102620646108d591852078e32b8a1d143e252408b410784261e6c45d80bf03c6002450582cf06b6277410981210eb631bc2e88b9d128e22943128a011b72283470b88bb1af612ac6a4835f06fe0e04110835b13ba0484505875b18de17445ce8947114a189470b8d7b095635243fa8c211bd630a450e89490b62041c4e18d591a0e07ba083c8bb0f361f64505835b0e3a002434b82130d8e041c1a383570c5a0a0c0ab81d5051e17f40b383748507282c3428771096e25dc2fe816706e9088611089c31ab237ac6838c97086230846148a1d129216c450f86570fda126c56381ce84431a5c50589a70e261a243ad894709ea385c2e88dcb0e3a1b1c4ce828f0a621bfc0e98deb18423034175867f047229a44a48c97008a07ce4fb81af13d107be31987b90cad078e109879b117602fc50681ef07020dfc1ad8a0b0d2e002424086c70e3a27741098121173a251c5008e17117635ec2558d491bd607cc004835b0426282c38e869713ba04842408deb0eb62e744a38e170f3622ec4ed8d7b095635243f787f5184222b461489d9143a25242d88c9706ea06bc50f815f0cae356437f88370442078a0f9c9a7133a0a3c38985310dfe0bac3448d591292074c64b85b1047206bc50f8ac70cad07be109879b117602fc1ad8a0b0d2e002424086c7059e27741098121173a251c50681651c2e22ec6bd84ab1a9207bc4d38223133a0a3c0a286ff05d625cc22f8d591292110464b85b10f72077c0d78deb1026195a0f7c4810d8e1e6c45d87d909ca0a0c3b880b5020e1d7c0ea8689079e150414e412186b61a5c506816513ba0b3c5058369024212bc20384810c1a13bc2ba412183de00241ad8697141a05943cd88bb059e282c38e8369080e18344ee8497095e120436381210f3622ec05f412183e623ec48289010242055c3b8421386b61a5c506816513ba0b3c5058a0903de0da4257848105f615d4203860c83e7282c34b86c70e3a269c147899d0e2614c434481f303a613742c741ef86b631bc2e88b9d128e229431280090d2e28340b2879b13b635ec2cc82cf095635246e58a0b0e3a28246dd836903de1d6c203860d13ba385c24b84af090237ac46b8d171a0e325c1ba843113b2057c1098645184220642528c291ab2193c50e88b51292045c3dc811b14ca35846b988df10d21c8c6ed8ddd121a248c492895d09da1b9436f41ef941a28241ad8009059e277425784810d2e05945058a0906d2101c30682cf092e1b1c3cd88bb08ca04cc45f81ef13121fec2a6827d01762394013828f0ce50d6e4ef82cf13ba1afa1a8c3eb0acd0c3607f8ac8829328241508a2f029219e2182ca0904360bcc38c89a085f70da436a428f8e260a84344853103a6296a146c6671a990a0e3f184e5150509c66148a12844326044938685105202fc4608738842b270c36341ff82ae1c3a0fdc04b028a1faa0f1ca0b1386078c28241f58832107c40041e38bfa12da0e7c9d913b622ec1da41b585a223fa0d6c75b13ed048638981208317113c489846f0889034e3ec87f501a5052624089a080131a5c0044125850626d2090c5530541047e50b89848237341c4a641079176056c1ad889881e728243b5895881d711a410d40d39a52034a056cd0b015903964fb8a3881a7345c51140b988ee0d9422440ad9306291a054c8c30d1902964fe84da80a33524138404d8fea1fb424d40098f361cc40268c210eb62e744a38c29143a259c5008a0d13ba385c5078c971bd6277c00488b70a6e096438e804b014a0d4c45380511af602b4052800913ba277c45b87d5015102b65048db911c228c44338853035e16c450f85990fe61f5468b82150c8a303453489f710f602b45058dcb09ea0e6a056c477051d02a65068407141e0da40b28a2b026617c42f18520814b277450789d913b6277c00488b704b2012c05289dd141e277c506816511ae101c1b483fb0832203c6e58a0b0eb6002445b80750152283c5068165017622dc29b871d0546134408481011366244410040a9916e22b441786751af628344ee8c21173a251c6148a1d12ce325c6f5871113b2276c4ef807500160d1c3e984ff0716174439485851b76034c0728c0d14d227dc07585610171029650480a5115a26cc4ee8a0f0e2227644ef85370e3a0b1c2f486cb0c0e041a052ca090ed626cc5008a0d02ca22dc29b871d09a229b453c80a5153a03cc50580ad015216fc0c581350d960efc3e341078b0a282a080c407141e0da43a480b1131103ae2e98d070862385c4f488fe81cb055c29b871d09b2296c2f284270b8e088410040d38bfa283c1b486930aaa1b9c4c886d8817728341b48778815f0b4445640a5916e1c742e6884e80eb065c0b9868c80a3))))) (q (q (q (ReplayFast.packedGroup 6 0x345c0698b8713fe120c1968a13129216c43dc805b110622942e9832906ce16644eb8d591af60d5c6bd8d1701a62e745c389ff09060cb450989490b621ee402d8883114a174c19483670b32275c3cd8d590eb630342e88c6f14021e446f588b30152277470b81671a0e342c68d8a17130a358432a80cf11be0e7c610866305f60d421abcd49095629943278d611ae6237c1cf8d171bd6341c6858d1b142e277416d4351894616944e841678ed626cc5068165153a06241a284070bd2169a054c76b11661e6c506816514162a740c4816701510d364e884a2869328340b28deb153a1694203824d1b72266a1a2c76b141a059454e818902ce1f243ea87d2860b09641ba42db9c2e12f4251839105b6198a17dc55b192e199216dc4870ee50a4e4a481170f7108ce3ca8227037a07bc0e94213894a02b432888b50c4507f610e837683a71ba433441a191be385c4ea419b852619f204ec52f0d9501862878381013a01842fd41739c2e1c8a069ca0d01a5052620f81650ed622cc0a440d381a611f44ee845681a7034c0cd81a102e622cc3b5879b0f8d066e10980d30336074c68b8a0b13ba385c2cc8b870906229463785d10c4a13d46e582cf092e36e42df8c0d06c225242d881f3070606b45268c97065221ec32288831af637ac0fe41f38d061a2c27883710d0a0a74347869c83a7282c3b588b30f361f743f687f50fe627741678931105e1f1c0ad87d3077217f448384568337294c0694149834205cc0a487be83170e041bf82fa82932afc4b140d381a627740594077894e115420f82cf02ca131425f81b900ee0d241a6818a81a7034c0a489dd13fe13ac50082cf06ae0dfc1c083508293034c10989dd059e106434b8a0b13fe125c0cd836f06fe0e041f589a70ace2804345873105b62ad40a4419b88be111a0cbc71b12ee1932069c5990ba231bc6bd8d490426282c27a8dcb170e120c4ff875b03e6065c0cd84e709d62ec41008c2114022e741968abd143a27dc64b8949076621ec0d78a4d06ce1294119879b0d2e35ec50584f51b962e1c4ff804b11a227743bf89c31c2e034c1b7836906fe0e046dc8347181a1a540e986fd054a153c45689f913b2276c52788b10dd624e2069cdeb02ca1d6c6378d49141613d46e583fb1a0e101c68580ad1b72260c028898701a629ec4c98c0d02fe07ba119c2ed04660da41bf83811b7227e468b8d071bd627b44ee8e16846727741ab41f38eb617446bd8213141613d46e58b87090627fc1198c0d12ee37ac0f98a0b12ee059402589dd13860b94342830506de0da4179898d096d07ce16789dd1c2e0c1424b836f06fe0e046dc82db14020cb417689f9143a308464b8949157a07ca119c23313ba385a119c34506d236e41c0837f06de08cc1678d59170e120c1b089490b621d6c45285d118de18946bd8213141613d46e589ff06ca12ac5c3848306c225242d888a50ba231bc31286971a92282c345873105b6308455a84b11bd605244fb89a718ee1fd442583290cad0d965008b9d0f220bb44fc8a4d09fa325c1948deb13d10d5e22f8446868f37ac3ad8c6f1a9229ec6868983130d0d164ee845f088d08ce0b282131416012c3bf89c305ca1a141a2836f06d2267425b82330fb2260454b85f705420bcc1978975110e21ac56c434593ba117c2234305859e117c22042fb85da27e2172c6970a921ba452041218dfa048216dc68b0d2e1cc4182428f904e24aa109ca0d059e11dc22542018e2a1ca4372861483a72a6c282418988122a720b3c15b1166272a0afc5b50b4502a637a87c1068e13841a240758012283423b8373059e12341af404f859e002423b8a0d06e612341af400993be00244ee8a0e8013282c17d80a90d1613c402788c300ea23740af879b05f602a4278804f11ba230c54982db14161a2c0048697141a059403a85370e3a0da411084070c1a1a4c17281590bc2157c100415f94121a1414140a985f61a5c02788c300ea14dc50580090e3a02a450489b30d06057c0ab86e904021a242f4854114860dd20afc04f015228244d98a0b0b7e1a5c461807500121c741ba815f074e084a054c00905f61a5c506804f118601d4505816702aa055c08386e9051e1a240e98407015213740c44167809e002417d8697141a0594110836913ba385c5298d7b0ba231bc5ce8947114a18946f588c300ea372c505871d09521d6c203860d02ce002434b879b009e1c741ba815f0c3e18dc3e987d5132d059e60682bb1292341c2d88633192e0dd40af8c21068e29a41ab89f70c5a27a40b38dbb11da08440a8841286b7117c22342fb85f6277450742fb941a27740594283941223b434e422191ae2a62109ca09042623b40b342139412057c1a3868506ae17d431685e902cd013e027848d141d07be02581450361078e70b8050820f1a5c08341218a4e0a72083c6e9123a183a027c9df0f3622ec1ad86971416002450681650426041c2788a9309d6013c1b7868f0a961a242ae87130eea07d41fd84090169013e0838c2100160d6c3cd88bb137a282c34b84f1107a35646f5868b09d604846dc821309ea00244ee8e171af617442cc84ab1a92372c1108d07009e341c63785d11842002c3128deb14161a2c70b82cf0956352400487f50eb607bc3fa8d0718de1744610800b0c4a13ac505868b0d0a1a5c23f85ed0b2e) (q (ReplayFast.packedGroup 6 0xef420489710ffa0d4c27486c90c1a03bc1c080cc820f150c23b837306bd021e059887a80ef01dc4ee8a0e80ef021c504807713fe1a54440804f01d727fc20688bb026e14ac41c8a58810f2774506836b06d20b3c44084970fd2284203bc077091a283a03bc9dd0f361a5c5c28483184230a454889490eb6303425889f7076622942e98c97143e0ca468388d31bd628340b2841f13fe1c7411081390442282470b8c21192e28340b289ff059e01dc16e86a91102073c07586bf043d01de5008049044228340b2841f192e22044ed89d90e22021c10c8076810f2e745008e17170a120c6108c29152225243ad8c0d096227dc1d988a50ba6287c1948d0711a627fc45d8deb141a059420f8c6f10f6342c4c18a4b010e27f40de8a7b104a059c6bd8a71027e0982043cb85090630846148a9112921d6c60684b113ee0ecc45285d3143e0ca468388d310f6342c4c18a4b020e28041a78b9d141236e46f58a0d02ca107c4ff871d1af60794155813b0372048c41285371296021c204816282730dd444089db13b20964398828914022e74024834f035604e443d8d7b1a16260c52581e4843f27fc5048697170a120c6148a9112921d6c60684b113ee0ecc45285d3143e0ca468388d31bd621ec6858983149635ec0428a471a921a0c53685b705060a72075c18901d504fe09f876483cb31bc6dc8a091c2e2e144ff821f010a048c0b3815114f6224c0f24221941a059444088d683ff05540ff40cf9ab2033c0a48d608437356432784aa829323bc5228984824712ac6ac8d4910060aec0d789490b62287c68388d3094a193c45a8dcb141631bc70b8a6913ee21ec68580ad1ac235cc46f886905b61c8c52e8ddb1bba243453d895d14f9045e5d885cf175d039e561861081c7345c44180a881a71cc42ab4093970e0d8425889f710f627fc6378a01173a1e44049855b04a5028e64286f71905028617880a101461b0a054c59914c9025e03389dd141d024e6838d0a80cf034c0ed8066810b36e46ac84ab147d019e0548731141a034c355804b02ca045c20f821b1416019c2a889c30d12190c4f586ed028a0c04042809301c6039c4ff809b108210dc356866e810b034c10d8a0b0d5602a40338a0d02ca045c20f89c30e6228bc04189c11419020e259896307e60dbc1794067815213ac0a480a90436282c3458a0d022e059439880d313fe282c34282cf141a107c355804b0fca1fd43ee87ed09e2126c1b7868f0fd212cc21e82a50a960ab415e82b905361a2423f80730e261dc404b83010c1222f418d812308e610ac071825b00ce020c042825c829302a410d8a0b141a045c0b28221029207ca10dca0d02ca034c08b89c1097503ae47482cf08ee28341b9821b090e03ac224421b91ae28ea0e9c3710d060a720b9c9f7192e21ea08bcb87090602a46108c29152613c427588a518de1744312873101a61aac3ad8a1d12920a4c08b832905f60d4405484eb141a1cc406986ab06e61ec4204840702e61a2c474821b05e628bc167855e82e7034c35580a90e6228340b284eb082e08cc5c38483184230a43ad8a1d0ba20a4c68b811b05f635242cc8a651292045c4528c6f0c4a0ca431d84a50f62101c6dc8d070f3637ac6e68173068a016c6858d1b142e078a0b9cdcd170e120c0548c2118521d6c50e8a0d01a617441498d1702ca046c17d8d490b3229944a48117114a31bc31283290c7612943d884071b72105c6f58d59095635843278d73071212ac6b98db909d61cc43558d7b11be21a4196817f03de074c11389dd02e50cb62558d730b32341c68b805b1a16346c50b832c86a3282c4ee89db0d161e6c1ab8551107a270c10a853b0d1228bc39d89d913020d421abcd491c2e28346f58d5909560d5c2038d7b0cad0d5e6ac8d4909560b3c70b8a0b141a05946f586ab069235ec32b4351910e1ce21a4c369095e18342408574868b13ac39886ab0e3605fc0f781d310520dd4373863510bd078e6bd89dd03c50cb625e83991af6277416d42fb81522a4c27884eb141a05941b882fb015228344ee88b306e61e6c5498477015e0d7a17dca0b13ba1a2c341868f053a1a540a682fb116607cc0578369080e0e1c0c942fb8fbe1f8c30d40a981a6076c06989ff015228340b28a01008a06b6506884106fe28420b3cd0714ba0e144c240a9970e27fc241832d142602a417d8c21157a06b44ee81671a92345c06989490b621ee4683894d0b32299445285d30652234c4eb879b11a21aac02583491a16346c50b8d4d1af6385c6f5834504e50d2664b887a868b0b3c50681651416270c3bf8369080e12bc1fd860d061e0c2c0fa8993139217dc12c84ca85f72774506837308ee0b3c1af416794a602a66ac80a91a2e2e1c24189ff065a284c4a485b1114a174c3dc83291bd635ec2cc864502ce352425584a50c9e341c4a68a651ac235cc46f839f192e308455e81ad10f6342c68d8a1713ba0b6a0b3c79b11661dac17d876b141a059454e8373068a11dc39f840707fe1f540b3893085f7282c34a873f135e1f54498416790620d7a054cd1701a62e745c389ff09060cb450989490b621ee402d88830b3202a46a48a65114a174c194836713ae1d6c60685d118de28043c88deb1af6277470b8c2105f6343468d8a171a9a358c56a865511be0e7c1a486630946169412640a994a6) (ReplayFast.packedGroup 6 0x26e5c38abc80ef187c3e94061957a27d2027ca0f009e2834059404f941e2204505809b1412013c030869512ee01dc398868b0d2e1c6c1ba89d9026e18c431a89db13f61e6c46c83bb10be1f143e185150ebe22c44e285570b220acc56c409b9416220403b8a0d02ca02aa03bc881141a05943ad85d118de341c70b8a0f00ee325c6ac8a01173a251c4528625086202746a484ab059e02bc507809d059e01dc22c8321141a0da44408509080e12ac6a48599192e341c2e88c6f173a251c4528625086228043c881650eb635646108c29143a0a4c46984a50c9e37ac46b80bb1a2e046c5328d611ae635ec46f839f05b61d2c685817309b62e1c120813303d6026c3378195006a030450880b10e8502be6108c29143a37ac4a485b1143e35ec32b8045035a02ba04eca0d02ca018450585bf080e220450783690ac62804459807713b6276405d83fb013a09040998101117e022401a8029005603640ca812f033a213204ec6970e3617bc4bb89b30d2a1a0c37a8245137e0a742c1809c816f342c3a5408193be2a72030ca0f00c22834440837308ee0b3c1af407d8f5e1ed42f9403f9402094401f4061941e283405980610b32345c64b8d07181a200c4528c6f0ba21894218864501021cc434b8a0b0d16283c05b8a091102013c16784f51b72372c46c879b13b60ef4405880507761a1451785ed0902276435985f505d626846f58d7b00f901865068a0f01660182042c40b049501864408061192e02dc6a48d071bd635ec6068803114a1744637862508621d6c70b8085141a325c03b80b700c235244408d071bd635ec06682ea810b2e6c15d89490b62287c46984a5010a02b443d89f714d23082066cc0d100622942e88c6f0c4a10c450782cf1c2e25242d88a1f11a6129404280ad00b602be0c586d080fb30344018e17141e016c14988f4809f013c04b4061910202dc504876b1366282c0408a0d02ca283c03b88b300c201f446c879b13b203344ec89db116601f43cd808111b202bc05b8a0914161a0c507806108fa22043b589b3141a059403b835f06de0f9433c80a1077a0eec40383bf0a6a03ac15180350d3e0bbc27c86cb0e2a29ba066c0f306de19e406680a1077a201c07582a3079a1f4c32d869c81e722cc3cd88d9015e283c23e835e81d7283c506837f00ee143c33e87310b3e0bb2066c0cd08320bf203eca0f00c211f44598881016e28245058a0d02ca107c03e87a70f3e1e844b180f30a5e20bc19582cf062901f6506841f141e018423e88b3110202dc504876b13660204505816500ee276c4ec80eb06de1cf40838a0d11020184507847d01d60e042f582bd057201f2083c963019a141c4d885a70dd215144a881350b6a15bc2ea85bb040103ae20f8a0f07fa078421f4061910202dc504876b136602045058a0d02ca283c345873106e2048c0408371110202dc504876b1366282c5068165083e01843d3879f0f42258c3c04061941a107c04083710e621a5c505868b1166220405b8a090ed626cc0b28a0f00ee033415789db13b203ac277836f0702143c33c82d7057a23641dd82b90f8e0184027809680c31b141888437020e0dbc504869d00c22b0a083c7d302ba138c083412391b21e6c4ed89d901d6048c306836f0cf20eec1de804f012d048e4ed879b11b21cc434b8a090ed626cc2b582810cf207cc359410786ea110c4bf40eb8d2e22cc504876b136610244e589bf09321bd413582a10d1e207440d815d06ea1c5450d89b70a3d0336504876b1366258c0418499102902de50681650102282c44080ab941e0b3c47f83690d2e101c36a83488143013c04b403f859e28040b2840714ae11641908933159209e44858759037a00fc05580a0810f283c16784ae810335ec5ce8c97019a02046f58c211416282427a8db91a2e303440188a5057625242e98d07086216643228dcb0eb6385c5078a0d14d227dc1d98a1f11ea021a040c0cd110228340b28a0f06d2101c6f583fb184222045068165080e345c64b8c0d100622945ce82bb1292174c68384310b3219146bd807714021e443ad8e171ab229a44fb83b3143e25344eb8081026628b405b89a5033d02065c3823d01d6342c10d8a5d010103ae53d899118dd033603b8a01141a011420f888102ca283c02f850f0ae207741ad4081819e1694512407793ba01dc50689df1416283c1b98477059e0d7a03bc07713ba283a03bcc9700ee308404080cd141227fc440804f0d2a03aa066cb85090630a454889ff1102013c066869501d503365c28483129222044ee8a0d059e23fc2d88a1f035e121c6e584ab1c2e27644ed8d1713fe35646dd8d7b081a14dc2988d491bd627fc39385990b9619146838358810301dc68b8b85090630846148a9112921d6c60684b113ee0ecc45285d3192e287c19485990c8a28340b289ff13ba22044ed89d91bd6020444089dd059e12ac68b8b85090630a454889490eb6303425889f7076622942e98a1f065216643228a0d02ca356447f887b0236275c32782cf13ba220420384971bd6166468b8d071a16346c50b80cf1af6237c1cf852105b5020650481cf010e0b3c25585991a2e3564683894d13ae193c70b8d17141a041c34b89ff14121e6c45d80bf009e1c741668a6d0a6e0544341828303a60a7443682a50656148c3c5808107760a843b8889704ca))) (q (ReplayFast.packedGroup 6 0x283c50681651416098415683730fd2011a007c9dd141e282c1be804f14a635244ee8a0f141a05944ef8a0b000e303440182eb129216c403386050142325c50f809d1842002c2e98d070c66166468b8645094a01d404b8697054e36e43d8840b0806098420b83731bd6385c3ad8d7b001e093c06386e5040220a407f8145042220940de817702f6014440c82a3075501466e68a0b019203744378093017a01b4028400f809e294c6a489dd141e28340b289df1416001c606880305d625242d880670c0a325c50f809d1a0e345c4a68c210016174c31985990c8a129409d80750d2e31bc1538db906e61e6c0c48261082e37ac4ed875b13b215e4048800f0dca20a40a2891700520eaa063c04f14a635244ee8a0f141a05944ef8a0b000e303440182eb129216c40338605192e287c04e8d071a2e2534610800b0ba618cc2cc8645094a04ec34b807518de0a9c6dc879b0312105c6f589db0eb62764063804f11a2283c505879b02ca06243ad89d90dd21b9c1f484210006003a063c829028a20940de8091001d01b652f806d0739003e6838a0f14160dcc6068e17001e342c02d8708801f294c6e68d7b0e96003c02885a90b6625ac19c879480cf277450789df00cd02860278a0d141605946bd875b1842276c4ef89dd1c2e37ac0038c0d05d6373450787b108160a9c6dc807514a6028400588031292174c68385b10c66166468b86451a92129434b89d904ae093c64b8375143e1c5438e809d170e12c44fb887b1a161d2c063805081432834505813b00ea1a5c0b289df054e36e44ee8417000e0bac6f589db184215e404880a10e2a0dd2050cc0d141e385c05040c78b6625ac15883c68143002c40189490ba6341c2d886330b32345c322804f14a63524252869718de282c3cd8165031237343ad89d91af6325c1ba8a1f0e3a25345c384b113ee21ec685874b001e084c2d485b312d60cec3ca40978d2e283420b8165009e0704050804f11a228344ef89dd141e1e6c0b2818913b6276437486bb0dca1bac373810d012e0fa43a681a704de0fc43e140a1905205140f788250c0901d6610800b000e303440182eb1292174c4ee8a0f141a05944ef8a0b1a0e16c43198c6f054e36e41b9879b0312098420b8deb1c2e276c3ad89d9009e096439887290af6325c5008b9d143e15e453488d3012227dc43d8d0b1306292c007858d0fd20ab4023ca9f141d003e6e68d7b1a2e1d2c5298d1b130a352402886511a9a031c2d9896b0f2a22d46b18ad51436053c46f88b102c60d745c384a3020e16941264007941a05944ee8a0f13be013c38d81291092028409b869f00ea001c03a804f02522124506816513ba283c4ef80a1026e1a7c2f7871b04b21c44007841f06f2021402381c1037e06ec0bf817902fa2b141fd83f7070217ac03182d508ce11bc23a842912261e4c17b80f50189011e506841f03660f140a2813d008e164c14a82a50a1e15c2007c711009e212450689dd141e277c05081370d3e25dc2f7871b13b62764468879b0efe0ef41c7826d02422b140cb87b7115a20dc37e868f0246164a003c3750d620a94003841f024a0e0428785eb008e0fdc0bf84c4800f013c4248a0d13ba283c4ef80a1026e1a7c38d83750d620a9430f86fd0c6225dc2f789db13b223443cd877f077a0e3c3fb826d1016201c45687af001e0dbc1bf838106d201f432c82250d0a001c128853f0619003e2f78a0d02ca0ff41fd840702fe060c2d383c9159e00a4169800f07510496506841f02ca1df41fd8813055a060c0074121900e1dfc12c8a0d02ca283c0e0824903660f142448125027a0e8c1fe802914e901d60278129109228340b289dd141e277c05081370d3e01d44e1869502420a74152854f05be04fc022841f0092143c1fd817f027104fe468879b0c5504a6506816513ba283c4ef8a0b06e6105c3d8826102fe1a5c09486350c42187c388813f028611e426281510d7904fe4ef89dd141e1ec40bf8185030e28343cd8165082e25dc4ed89d9009e01d4412814510521aec08687c50f861d7c45e829d09ee01bc2ca412993be27745078a0b0f6205fc506871b02ca04a418287ac825328340b289df14160a9c6dc89dd141e1ec40bf8d07082e37342f7871b0eb6013c03a813b027e1c6c1ba8977141a277c4ee8a0f0f36059431f84170f6205fc03a8825028a06140c389db13b2013c12c82490972012c09b88d102ba177c0b988a30f8610cc2ae841b11ee23f44dc812910c20ad20b9c3430df22b3427b415d91a21bf440c8343159a13da09fcac5032e2e1c26b83750ba230840058c6f0c4a120c6148a1d129216c43198deb141a277470b89df1af6096439887630af2325c55e8d1701221e5450f89f70b32294c322887b1a9204fa0a8c0bd084504fe685874b042504e60d883c5028a09641e8412993722482091c04f0efe27743cd88d1012e1ffc3fb87b70f66249c45681b50be5046e5078a0d14160dcc38687e90335041e5008791173a325c53d40f3940223542424075809e280446a84851102019e03a806681d7270c34b87310aa21a2c10e854715b103360278a0b00122b7a060c4eb0b5a16a2057cc6f0ba22452055c40108220fea03cc775100a0cba027c9dd009d00fe500812900f200fa04ecd071a2e16641eb404f941e0b3c4408a0d141e013c1b9847706bd) (q (ReplayFast.packedGroup 6 0x2e140a0894312de00144d189fd0ab1050615d8c63170a27fc63b894312de028c0a0416391ae0594506415f85ce03d2037c27d00de214417a40fb926e27fa052cc5b170a12c44f980fb13fd00f65058dcb0079018e1638522801f36ec32788b51a0e282468b89431a16019c68d80630286003c05283dc82bb212c50a894082ab130c36f4117822e1d7207dca8702a603ea0a8c76b12ee23c20a7c11b0cc213d46e6414d887625dc60641418ada156209dc903119504e61e088ae821b28cc4a184db020f27f44d140fb98b619943ae846080eb233c28c400f9b76050c39b83dd11be0ec42cc800f13e6285c03a40ef92a2253c561854502bd03366dc8756815303740a8403d8f4a13d401e40919106342c10d8d1b116a285c32e80cf027501d63328a350ff1018e2cc88ee807f16644eb403d8cba0502007cdbb0219001e0038a53009d001e0038a09001e02bc506400f801e001c5048a0d02ca277c36a400f93ba283c0078007141211641678316801f018c027800f13b6001c504879b141a101c0b288d10d2e1cc42a889c30dba27644ef860d0785003e4ee803d000e28245068a0f007e283c6bd8063009e00f46068803173a0aec4a485b118de001c50480f514021e445068165080e37ac3bf88d10eb635244ec89db13be02043cd83fb019a07d45c38091149a053c194812301c6308425281071a1a29746a689df0d2e31bc6dd805110121ca464b842f001e19444bd866b116a04e2031ca0b000e282403183631419018e5058a0d082e05940038a09080e176201ec9dd141a00f45078007059e018a01ec03d141e001c5048a0d06d2116403a82cf062d01d65078a0908b20b3c5078881009e154439886970f361db446a8a0906d21e3403a80a9050a1dfc4ed883d145e26044ec887f110e2b6201eca0f059e00f4506800700c7283c5048369083e277c24b89c107f900f65068097141e0b3c4ef803c808f1d6c3eb403d800e28245078a0d095e013c22c803d04f20c1c42b403d800e283c5068a0906d219ec5068a0f000e28241b480470156013c24b84af140221bc0a68063007a0c1c185846d08e60be407780fb0f250536500886f000e283c506814d1412011c257829b0086001c50483690f361a5c02788d10efe2804185846d061e2724077825901fa01443b7860d1001011e5078007141228341b4816f02e2055400a80468273237c09c4155941e001c5048a0d095e1164027889d04f20c1c42b415181920bfa0a6ca0f029a0b3a0a7cc9710f505360038a09141e11644ef80a880e71d6c03940a9941202a4505410d9b7e04320a1c64f0e6e22d40d0414181d6378c0a082fe827703ac46f813b05fd05062bf80c882771cac0644139923e04366dd8a09021a1da42bf80c905fe0e94094c66102360f046e541259b7e0432091cd170b321912090c3910cbd046e434865e821b21a46ea41019ac2194a07fc5af0c4903d645285d28017002c2e940f38b5e174a075ce170b01037670b85888193385c24540c793ba283a05ec155036e280205cc101141102de0a0814c81672a7c507408981122822057c3690ea902a605c8a0e814320d42ee4085891e021204bc0b3141d024e280809186c213f203dc731018101d614081fc80e705b450e406d894a1942033cd07016d01464e18215099500a60258484801f2e1c53d85a4800f27745078007141a02ca003c067009e03cc4ee8a0f141a05944ef8c2113b6385c00382eb00ce003c02888d71b72107c02789c30d2e13d402482e500da372c03a8381087a325c0498c210016001c606880305d625242e985b113ba283c4ed89df1c2e019c00780511a0e18cc5068075192e287c469838102ca26ac0368dcb009e107c4e1804905ca235c6dc84f51bd61d6c12c87310af2245c3b181ab173a024403981c114d227ec4fb850b0052342c4c189d700f5024e10a800b181a200c4a485d30b62341c3198a1f11a628341c0879b0f221a5c0b2875b1af6013c5298d49094a01f45c384b113ee00a41a38b9d10aa05144b9407d9176058a03dce171af6294c15e843f1a92272405482e10b3901d661089db13be27745078e17000e0bac033800f00a201d4506804502ca06b40c54075941a30844ed89df13ba283c70b800705d6019c0078051008a1df41568a9e80db2774507837d13be27745078a0d02ca062461089db1c2e001c1758067001e014446b89e1009e0bcc09d841f138601241728697111a0a9403a8a0d13be2774507879b02ca235c0c489e105e6013c12c87110ec616140e0850513f601b203ac2150542000c1a78477052e01ec18e406d84520a82028c04f181a200c4a485b10016174c50681651bd61d6c4ec8d7b1a2e16644688a530f361dfc1de87f704da35241c780eb173a29a44fb80af06521914252805113b20efc02789c30d2e28340b289e1054e24a449f807d0db607a449688610c4d0146683809d0052342c3a58d4d04e61a1c20383fa8053325c43d400f80ce30840058007181a200c17589490ba628340b28deb13ba283c4ef8a0b1b9a0dcc20b82a704c21e6c6838db9001e050c23c83d9192e02f414c84310236341c606880305d6385c5078d7b009e345c2cc88d114a6191421f87ff1a92016c33e880b100a12946858029039a1d2c26282931a9a06f404e879504a9003e4ee8a0f001e0dec4ee89df001e) (ReplayFast.packedGroup 6 0x22ec20f89c10efa258c03d836f0a1e012406082a300fa20642a485fd1482182c37884c303ee180a01ec09d01da00f43cd80df141601bc0078a050eaa076c4e18c9718de316c5018b85090630840238c6300b602ac0a0403d80ce353407d88df073e00f46dc80af080e0fec30681f51326130c2fb85fd0e6a20642a484d101221a2206fca0d13fe281445d806f0f3627744688a0f13be298445682d100a901ee50589c300de1aac4ff8a0101be181403d821d05421fd40b0836f0ef902ae4bb89ff0e42136403786ab0e6201ec055821d0e5d01be0378a0513ba283a0a0c00f13fe31dc0a0814d128501be4408a0500de277450683690d6904fe34b86e70bee1b8a037ca0500de04fa08bca030012282c34b86c7022e1c444b2413f91022774167845f088101be0378a09141a04fc2f6836f06e6282c4aa85f5059e117424080c082c7280c34b89c313f61b1c10e81c104b21d8c500413f940a04fc50689dd110217c20a4c84913fe22ec38e853110221a7c37e8525072d04fe0378881140a05c40b9810d141a2774350410d9416270c4ff88bb1412276c4ec81631406002409f89ff14121c745068a0302ca282c43e88bb021a0dbc347879b087a13440a4410d9416270c5018a0d02ca107c0bb810d140627fc5048a0b10fa270c50688bb05421d9c0b388c90eee1e9c2fe861309a2217209fc13f0f3623443bf860f03e21ba42e385c50c4e24e20a4c269029105de34b81ff0dd215245008049148104364ff887d0d2e22ec50489db13b2058c38e810d0346133c2f485850bfa17d438886b9105105ce4408a0513ba28341b9870882e32814037804f140505b60ff878682cf059420f808282c70ed44ff414983b21334150411793860b7c4e980c0821b27fc26a84cd0d9a0b8a037c88100dd041e09c8db8820b21c440d85c082070eb441240fb895625ea076c4ab0ca1034e0698a0080eb01d421d40e18dee1bea060ca0b12aa1c0a048c70b03b101be502806f141a2774167849c8103011c610406f80de040c3508a0c80df325c5c2848318b60b9c5028a0d1bd6040c0488a031842011c2168a1f18de318c63b875b141627fc007808113fe2814505809101da117c6378c5b141a37ac0818a03170a120c610804718c631dc3ad8c970be2115c1678db9060e01bc62d8b850906011c63189ff001e28cc4a184b1181a25dc21d406f970a120c62d815f1a0e10c41738047085a287c4698d49094a1cc40078a0b09ea372c4ff88bb1a1602b40f18629095a03043cd886300f221c433289f300de12c2040cd590be212ac6dc81051a92020451984b101f63032040c9ff001e316c5c28483008e318c63b82e7085a287c0828d4913b2057c683843111a6282c27a8dcb1af6342c4c18a4b028605240b3806706f2303425889f30cca02044ed879b01c201d207dc72101f501d64b88074820b2e142418c5b02be341c21888d3001e282c27a8dcb1af627fc2528143015a28cc4a184b1181a25dc21d40ed91760a3c2eb893b09be0f8a048ca0d020603b42f88db91ab22e745008c6f170a120c62d815f1a0e325c2188deb001e282c27a8dcb1af628142558a030eb6041c50f88d31842011c6318c770122342c4c18a4b028602b40a481671a92019c0528379181902465ce8a0118b62e144ff810d146602444a140ed88be28140818c9714061d6c6108a53059e115c18384ab18de316c5c28483008e318c63b815f1a0e10c40838a1f11a62e745008a0b13fe22ec6bd800f1a92129437c879b10c602fc03c88711286342c05680ed1a9a18a4052806f981a103403786ce815727fc2d580aa8207277450240fb93fe22e43d088bb09b21fc43b5897704ce03ec3428a590d1e179c29e40ed9bd62834328897b11be0e7c01e85f11b7102060b3843b0cc9003e506800f1412281450180ed141e101c0b2808081db277450240e193fe230c44488510de5037e39885a08157074411c4075990a170443884c300e9024e13c8a10812305c426d402786d624d2007ca0d13fe22ec3cd800f092a283c4408a0908b626f416888d91af6372c50585991a0e280c6dd8b850906316c0af82e706d219ec4c5844106be1aac0ef8481140a325c2188deb004e281439886ab141627fc26c816d0e42236c0e5826700ca1474358825f04c6131c27285f70445009e606805b0266058c0b28407011202ec1b08d0b1a2e0a14058842d0f72260c322829b13ae0a8c013883d031e2944048400f970a120c62d815f1a0e325c21889ff140a276c0b98a0f173a280445d879b1af6372c50585991406282444089d9141a37ac1b4813302ca058c05d8407117e022405583fb1a2e09f405880d9083a191447280df00ba19d439f838d041e3564606818f048626440e18117037a0414637894d13de3084049800e81bf107420381650266283c1b489ff08b628041678497095e1fec0818043004e00ac47580df13fe22ec3cd873f0ad20cf426186470c8217dc0bb40df8ce6063c12181ed033a19bc48980ed01c2037c17b417792c217fa007c9d7001d05ce4ee8a04820f2e745008b850906316c17389ff085a1e0c083807302e3028c4f3416d884a27fa083c48318b60b9c2168783020e01ca0b1c88102c5045e62d8b9d0576318c6378c77170a120c173842d140227fc4258941022e15620a0cc5b173a0aec6318c771402)))) (q (q (ReplayFast.packedGroup 6 0x1ac459846d08e6120400b82d704820ff420c80010d022b043cd84091396046437a89bf020e018c154866f101a0594232876b00d622cc00b8011002a0a643e687cf11c6045405e82e900ae057c14f8569025a1282031c72d0bfa018c2648a7902b6069405e82e909ed041e26184810d0a0a842fb872d03d21f344d482b5107e22b207fcd4908ca03fc0ac815302ae280c56d83fd08321df4340879b08121dc4450869281ff005c50781490022005428783ab1416119427a89190d560a2c255823505ae0d7c240866d18de372c6ac8d0718b60ff420c86e101fe10c4501877d0d022b043cd8d170812101c2cc86451b722a8408385f718420d2c3c18a1f013a1cdc0a18d5d13e2032c02d89430e0e02940238b9d170e1cc446c82fd0a3622ec0e88a5a820f12ac2cc8d07141e052462d8c6f01fe10c468b86451542119427a845f08e6120400b801105ae0054396829911c609f4083806b0482130c08841078dbe3084398834b173a1e0c0528a1f0e0e02744a187370196041a088ca830f92205c45e88650072031415f8111041505c64ee8a04823b27bc43c40d38d2a034a08cc03904fd025604a8119023a2862045c59914c9001e00380088037008c00f801b048204b40b28203011505b66ed8ddd118a25b43eb86e110f1059e173842d0f0608c43eb40fd8a720a72076c037006a0f2c07640d181fa0cfc06841639736280462d80dd1286136c0518aac82c3028c3a88740820725dc4058102806700cc02b415f84821c5c062414f880e1c020a6c45b1041036645f80d90111001e0038a0481071e94041406794ca27c4033410793e2053205acdb91412345c071873711be032c4f88d5d0ff204940a7807b020e04e2048c07d016a02420a4ca05000e280a033c06701f605220a1c389028501be3d5806e827f1cdc46f87a500fa032409c80810cba22d43d58066810702043ab8083027d048605680cb0e6e27c446f8d5d0ff204820a6c3891aba050e32e8a950285050603e87a511be009a090c39f139a04840a04149916a237c32e81438f4a050603d807d027f032409ccadb05fd045e0a88b86821b22cc2564107819201f404884f51b9a1d5a081c4d70f95040653480dc805f28242038133005e1d3a07bcd590956278a077c69100b903b607b829a81d701f404880df0ead018e44a8063053903a646f80e58f4a01f206fc1071b75002e1a5800a81bb0394115899912dd033e24089bb08ad02ae39b80fb0b8602aa057cd17113e02ba066c691051902d61e08dcb0ead02be2cc811e80a3166402840ab9a9227c2033c4ab00cd02a63ab80908107377c0414055859e0152023c483008e280a052ca03128e09c2048cde51511020e6f283a08103378c06e407d9bc62a2203dcdeb01d501d6252810080e7275c327406f8c96193a033c64b0ca10176333898480a3285c6a7404f81de280201fc091001e24f201ec6390245003e0398a028013002403781db140a27745074009941a28144ef803d001e280c037803f140a1aac4ff80671386013c004879b11a21be41de855d00a21c443ce881910ea1a62027c05d090e00fc03389c3009e282401f8a05001e27fc08b810c809f013c50189ff001e28145048165066a062420b8373007e019c4e1805d059e01d450189c3027e27ec22f8a010382040c2244075917601f405a8a490291019e0278a0b06e60174167847706bd01764ee8a04809f28144ee8a0e807f003c502804f140500f65068881007a00fc4e0806e807f280c02e8049001e059420f803d082a282c041806f12c6281446b8a0913fe22ec01f89c3043205dc0b182a10f36133202ec03d1406059446b8a09082a282c007841f010601bc4ff8a05117600fc500816d03b6058a01fc00f140a013c501403d8e3e283a013cd5909561cda007ca0d14061e6c007802700de02bc5078a050102282c02e89bf081227fc6f58dcb1af600f45c2848318b60b9c0a88c0d06c210b43dc805b1a0e057c64b843111a6342c4c1803f04361d6c0b280a500ce033c46f839f00f60d342d28075184102964e0841f07ee10e41fc4081910201bc0578a0f14c20154167407593fe009c0078151181a1e6c45d80bf00de02bc5078a0513b2325c0ed8c6f18b62e1425887bd13e602943328b9d13b601d2013c027141901ee4e6866100f602a2013ca03007a02bc50784ab1a922e142418c5b02be341c0378c97086228140ed8c6f1ab20b9c2cc80271a2e1914252864f13be37ac0558b8509060202055cc63085a1ee463b809d0e6e35ec46f839f05b6019c02d8943014602aa013c00f0f3627fc45d80bf007a12ac6a48b850906316c0af8d0700de02bc5078c97086228140ed8c6f03be356417389c1083e03345058dcb09ea277c6f580271b7235ec0b2877d12c60dbc21d8783143e234c2528143015a016c39080e911b61f443ed861a804f0da401340cd941e0b3c530888100a902be4ee8a04815727fc3cd88bb001e13643908977098102a62bf89df015102463ad8a6a80f7378c6f28139019900f606f8a0b00de003c3558a050eaa076c6838b850906316c0af82e714063084023842d0c661ee44698deb141a27fc45d879b13ba234405f877f13be05946bd8a5313b627646a484a5007a28144ff89d913b62834501800f01be282c03786ab0eaa076c4e1816511a2277c3bf879b03be) (q (ReplayFast.packedGroup 6 0x35645c38483022a316c17380f5086228341b48d4904761e0c50f88d3154200b44a187071406003c3408b9b047e02e2016cd7b095635640568027015100ae68b8a030fd20db2012ca09141a0da40be815f08e6023c004806b024a116c3dd8063064a00b413c831f142205ac012802b1076239a047ca09141a0da4004811500d6049422d8131011e080c1ca822d080a10040894091822a28243a9800880ff01fc5048009022a1d4a03fcadb141228341b48a0300fe07740ef87e906d901fe68b8599032e063c50181db18de325c5068d49001201ac504845b1b7635ec68384310c8a0b3c190807f0eda1cc40328adb13b2276c30f8189010e282c6e5812902da287c04e814b116a197403d807d0f4a237c01386fd060e299c17c407f9412002408a845b059e0c842cc8d17192e065c68384310c8a308450181db18de28346a48dbb18b635ec5ce8947014a059c3838a1f013a052c45a807f059e1e6c506800900d6282422d88d10122188430f86fd110222b4043830710b1024650082cf0d562834504845b00120dd456d8259010e0c2c183830f1392215c2c3809280ff009c46f809101ee27c4065894300fe268a0b6c78300fe268a094c8d90f360a1424081db0d56376c6ee890d111e25740ea8545124e24bc344878f050e13b203bc8d90eda01dc03241138f26044a092c24100110486506837914a6035a089c2bf00c502a646f85990151040646f809081ff30840528c0d140630843ad81008017308407f40079b72345c0cb8d07086216643228aa1116a2824501800718b6063c6108c6f181a0bac401897d143e027405a873702da237c08d87a518de045462d8167143e345c2cc800b1a0e10c43228aa11b7222d405a807b02da01f2048cdbb14120494094809100f5042e22f88908033076c00c40f99ab20cc439b406d815a01b2072c29d112a1b5a071c45f11f1035607c81130a5901fe0048319141101462d2805101ed010e0ed88d914020944085804300be01fc28780d4810336e4092807d0101037e46f8389019102860ed80a1042d03266e58a0b141236e427a80e480eb3564071802700ea0322054c0cb13e235743fc858b139a048433080df015201ea055c11f015502be68b80af113e02aa0a5cd49095601b20a3c783008e10ec5c3413d904605343a240e1840e081419980e0825b22f445d819c82170d4c46c885a81e7325c4a140658e62019206ac47d02e605a416b816f027a07e4300405993861e5a00dc009010a001c120806b02ca117c3a18857067e006c0d2840300121d0c19f845f10ae02140d0829b0346143c6a48165025a03cc0f3818300b205dc04a83e107ce238c06a829f0af103ce0ba8007025a100c004806b18b6303440182e701e6117c64b8d070862320c10381db00b631bc3c18a1f11a6341c05680090b3236e46bd83cb003a015c0d5880d001202143cd850f02ca1dfc46881f515b615c40b882c902160b2c412819f0296051a0d5cd59004e12ac27d8aa1071202d200dc203034e06ac011822f003506ae0b280090796069e12081bd14410696004845f10ae09040b280330a260f2a0d1c165000e117c203813304f21594004806b048200cc48d41a180be002206dc0db131d067e20b83ad028711c444d412b8256050a0a0c0d7004e032645a80c881cb1974072412b94021cc409540c98cba0322072c0e500f503a640182e7085a287c6838d17129a00f45cd860514d2035c06e88b50196197408f814100f5022e08f808b019635241bc8d16819303a403d40818102032203dc07b019103b6076800881fb1e8c07e414586d205143f0419d8a0627fa0cdc8ed096900fe01f8a0282b32ac40ac40ab8156009a09cc42d0c721c12064c0c90271065e6108a03000e07120c7cc211406001c62d834a819305140644083828a020a05ac145016904fe0a2813e824305140904067828a019a03dc14500f502060a2808080ab051402a4087828a021a059c145016502e60a280b8812f051404b418b828a256a0c4c145090d029e0a280a6830f051424e4185828a17c20c1c1450b7905fe0a2845682fb0514226417b828a262a0bcc145123105de0a288f282e705142234171828a19fa0b4c1450cd9058e0a2835e82bf0514257415b828a11220acc82d141d055e0a28440811b02340eb414990de07220a2c9dd1409050e5008731053a155c16084eb131904ae50085450d461b7205ec0bd05ed045e4bb8116805f282422d8369025605a4017411789ae10ca017c009048200ba08ac1490011014e13b829a803f09040b28517056d006600c801f0042014a088ca09080e04cc1c9874e820f14cc3b1814510ee280207fc047022e0baa06bc5991a2e341c6ac894d00e612aa05ec0d70e85018e22f82cf05ed005e0038c5b17360294383875b02c50056004806315b6004400a8171141e143c00b867f123211943558a63017a1df450140bd95b6004400a8171141e143c50283fd0832276c4ec88d10f36280c20b8a0b13261dfc2fb8801081e130c1dd82a90a921a2412c81fb051619ba031c171141e2b6c00880150a1e28144ed89d9192e005c1d58a0b01fe05c45078011002a143c56d801705ae0d7c33683ab141628144ed89d912321aac03184651166004400a8a0f0a1e05640a9815714061a043cd86ee80c7280c232876b00220054287828b046a) (ReplayFast.packedGroup 6 0x282c04b84ab0166038c2cc8c6f06de04d4039873113e622d406488df01561a4433288d912f2276c3a889d9108e039a012c26112c600560078a0b09ea372c0048d59141a00bc6dc8d7b012e12ac00a813f004e221446f80730049005668380ef022a316c6108a6918de27cc007866501461d1c2dc835508762e1a009c1150012208a006c009141a280c08a802b1045002e0078a05001a004c50584f51b96325c0048a0d031e280c08a8c5b001622cc3cd8139020610b40b08245143e00544a186950e0e1f4c0218c6e802b345c683894d0b322814506802f1b72280c6bd808b0281004e506837308ee058c167400d941a00341b9847702c60b3a006cc970026003c5058683192e045462d818f05d610b450f803d141a280c0b280090482003468b802f1b7235ec46c802d007e341c06b879b0b3204341678285129a22d441780c911be005402482a3013e00d43e9805107ca00cc2898617139e03e40df811f019601ac04280d100b6289c0bf4051940a003c0b48163090202dc398854501c901266bd802f1b72063c08a8c5b192e0bac01e842d143e002400680d7116a032446f8d171a0e25343cd8a0b11b20a141678599007e3564506800f0a1e058c24080c109e61cdc08f80cb1046016c0bc4015801e00243b58a0d1406059412083cd002a143c508829b15a212cc4cf8973023206645144013973a341c009403f9a2e325c08a8c5b031e0bac2168a1f1416341c4a68a0506de1e6c4ed89d9001e23b446c84f51b9600f40178db91af6166416787d3050a05a42788c6f077a1c1c40481051286032c08f8140805b325c5cd8d070027045462d818f05d610b450f8d1701fe220c6108c0d14d200f4501875b1ab200bc6dc8d7b095601bc45a80c9005a237a006c03f0012017c0ef8a05141a0b640c382a5002600344ec89db001e282c3418a050d62280446c802f02fe05e4240836f0e62013c34a84b7053a03f43c486490da60dd201fca050012017c5008731140a0454004805f1402276c4ec8599001e280c3ad8c971736316c6068c21014a077c50682d9030e282c34184f511b2372c152802f1b7235ec027803f09e203a201fca0d030e282c14e85fd009100be01f8035059e00ba01ac035001100be0178a0d080e0454099836908b6280c004806b04820c4c09e885701b6080a01fc02f141a101c0998a0302ca116c0048241062604bc0ca803f001204540178a0d140605940998407048206540df806b08b6080c04c836900e208dc1678adb05ee0fec20e8792807f19bc13d890a805f00246108087173a00fc6068a69022a316c501875b141a05943cc814518de27cc52b82410eb20cc400788b3029e00e43b5818f014a10b464b8a1f0c7203fc1b38d070e4a05345008d7b0b321e6c5298433128a04ec0848d591212202c43880730cca1a4402e873711be0e7c028802f0fa21f6c24d4051940635ec02880771b96255c23b80ec807f28341b480871402280c3cd88b3007e127c0a28a07013e064201fca03031e045462d8c971842021c5ce80a5140a28341bc803d085a287c0908d7b001e054403e8a010f222e1c01f8d171a0e294c2cc894d0116009c46f839f01961e6c459810302c2116c63780610cca014403f8adb00a9021e506845b001e0da446c8a0501121aac0ed81df03ba22044bc882b105e056450580870eda1ac40cd87d2810f0da450186b702ca101c04380ba811322040c240878162064a03fcdcb00ed01f604d89fe80f7003c34a839680ef273433080eb00f5018e15680148093282c22f80cf02e60dbc25b402f86fa00aa00fc66f003d00b662d80dd01961664055402b82ca107c004805f00920d3c02285eb13f213ec287829104fa2792012c58b0191003e506811514120024007814d06d2049401786b7011202c400a400f9412021c610802b0d5628140078a0900fa2e7401280a500fd00960128d171a0e16640078a0514a635ec6dd8c97032e10c43228a0908b628341b4809718de018c50f894d1406022c047802d1842280c5068115001e002404b8c6f0f3622cc64b81251412316c6ed8ddd07b6257c370866500c22e1c249840702660c4c47283dc805b003c50280251b7635ec68b8599192e341c0cb84310c8a294c504845b141a0da404b8c6f00c6287c06b88b5129a3084015807700fe00b2047c1411b962b6c0c4408794162b6c0c4407d941a025c44089db010e2764240807c80ff283408a800f012e31bc62d87070f3622cc64b8a0906d2250c0b0815301b21b82016cd590b32345c68380cb015e00b203ec79b11661cc4086876d058e210c2fe81550e7d01de02380a5170e2e7431e807680c7063c501811102d900b60288100805704540048753141100965028a0d001e0de4501400f940a003c04882cf00fe1c8456d8a090012116c19081dd03b61aac506836902be06240be802508e60c3c1858307141622f4047885704f228440158a010b0e0ebc43780f080570a8c41e892c801f045404881db18de07740ef8a0908b628341b482cf192e01fc3908b870906316c17380f50012341c2188d49024a36ec6bd8d5909560c8456d815f031205f42398dcb011e043c0128341067e003c50484071419003e015800f11160f4c3228aa1116a197403d807d0f4a237c0138a65129a287c3c18a031906268c0f38312801f28240c48dcb0956))) (q (q (ReplayFast.packedGroup 6 0x325c4b74007800e002400088bd141a280c08a88230055001e005800f000e25dc506811508be2b6c02a81971a0e325c218809718de12ac6ac8d49005e36e40c78c2118b635ec68b85990021001e0028a0d0016045422f8adb00aa372c0048a03192e000445e8097095635646a4802f1af6208c01580068023191455088b50192237c013809d143e051c216400180162834002800100220024035876104fa117c16780691406005400e800f12ee002400a800b00020044035876104fa10cc01c824109ed007600f8241081213dc3cd87a8802b00bc6dc8d7b001612ac6ac8d49022a316c0c78c2100022e1c0238c970c72283404b8c6f000a120c0b38a1f1a0e234c55088b50012117c5018017015a009c46f80c90027220402a40018022002c08a800900d6117c16782f7063e0c9c191876104fa01a40028a05141a00bc501800f0026282c00a86ab0d4a1a9c26f818b14b211cc00f882314f2090407184090a1a2254347810b026a06040d487c1041200042fc85770afa05243428a3714010056008800b022a0024035876104fa117c16782f700d200145068a03001e005400e879b0d9e007c1208409011a1f244068056803b002c004806b0026282c008876104fa006c0cb8d071842002c5068115012e31bc62d80051736251c0b38633014a1c1c22f82cf002a062c2398481001e004c50584f51b96002403582f7063e0c8c03481c71a9200bc6dc8a031af6303400f81650cde02141038a69080614340ae89f30476025410488d3121e041c03a4015801e004c50584f51b96341c008800b022a0024035876104fa001422f82cf00d2071c506809718de12ac6ac8d49005e36e40cb8c211406316c6bd8c9708620054008800b001201ac3b0827d001e00743cd86ce803b325c0ee80131b96004400584ab141a025c6ac80051a9200bc5018d7b0056001a00acb9b128e059c50f88d3154222d432e801b181a016c0b28a69015a19c44f980270cca237c066801480372804502800f0d9e1a5426788ab1152152c30e85730d35004e506845f15b60152008c8bb005e36e46bd800b095635646a48c97141a045404b8c6f031e00443a38783143e065c1948c5b18422e1c023870712860d9c55088b508be341c44080ad00aa009c0094011800a002c22f82cf00d2002414f8037000a002c22f82cf00d20a7c004806b0022341c45d85db192e30840058a0d022a025c6378c5b000a2e1c2418167143e00bc6dc8d7b095635646a48d170b32065c2188645154222d40048a03002e02d200ac0f70105004600d800b001201ac22f82cf05ee0c7c5068a03083e01044e0801500220a4445d883b110205c418182c3058a00ec1238a26802b283400d89c1140601040ef8009142222741518031002a28344e081df140610d421b8934802b220450088d9140a1cc4506801b1382280c20f8c97000a002c22f82cf00d2071c004806b0ec2003c02a816314160dbc4ed8963002a2764451804f0a52013406940159842283408a809718de316c0028b9b128e059c50f818f014a18e45008c0d01fe341c1b387250029006e0078a0d022a002c22f82cf031611dc505800900d60bdc193809718de12ac0028d49005e36e40cb818f1842316c6bd8c971a0e22ec03c8431170e1b8402387830e0e287c4a188d3015a01b401388b50027237c0644005992e002c5068115012e31bc62d800505d61c1c00482cf08be01ac05e88bd003a003c3cd8013128625bc4f783d5017e2e1a009cd7b003a004c011800b1a920b3c08a8d0718b6063c00282eb085a287c05680f911be00bc6dc84ab1ab2065c21888d3154222d42cc80c9016a2b6c00d4005832e002c0098009059e045422f881f1a0e10c403580bd117a09f4506809718de12ac6ac800f004200741ce8599000a008c6a4802f1b72063c6108c5b1af625dc08b856910e22e1c3c18047143e1c1c4698943154202b445a80f911be046c04080f713e2032c68b8adb0192006e506837308be280c3f480a71422270413a40138012004c08a82410016208c0358551140a1cc422f8a0d1406003c00d8a0500162834042806b08be280c1b98417059e02f4012833f00962b6c30280a702c61aac0c6846b028500965028a0d1406105c1b9800b010a0594035845f017a0cfc56d80a702c61aac0c6846b08e2244c0d8401b9416270c42482cf017a299c41b80a101ca0a8c278876d0c0a017c029801a8027002408a8c5b031e30845ce80a5085a287c31c8a01003a003c010839d0b32002c22f8d49005e36e46bd801318de1c1c01288d10066345c09188231a0e1e6c4a6802d013e04b445682d1103e09f403380cb128603fc1db89ee805b00b45004033940204545068045104600b600583a908be017c422829a804b372c506845f15b60152009c0971419002e529800a801b04541208a0303b61314106866e80172b6c0048a05141a280c007811518b6325c005837902ca0bac459800d01fe2e6c022805f0056143c1848127087a1e6c63781a70dea0472006c11518b6063c64b8a0514062834005837905d618e42168a1f1a0e234c459875b181a059420f8725001a28045cd8025002630845028a03141a002c1bc8c0d192e045462d818f05d610b450f88b30c72341c469800d173629a45008725001e1dac004875b1ab200bc6dc8d7b13820abc15682d7030e) (ReplayFast.packedGroup 5 0x446e5401380262814002800d00022344193877f00b20c1c506807b11020a8c0b84013859e0014000845f140a2b3442c892c8023117c5068adb00a900365058a0d08be004a003ca0d08be2b6c02a400580022344002845f140a2834501800f00121e6c008866f003e00544e188490efe005c00680090022005400b8dcb001e13d40058115032e316c0c782eb085a000c42583291a0e234c2cc8d49141a00bc6dc8d7b0342325c4a180ad0e4a052c03388b50196032468b88df008a143c003400d9402121416784f1112a003420c83e107be07d44c9817b100a17f4095400d809628145068a0302ca000400281ef001a215200bc005140619bc00088d1141a059422f8373082e0b3c00b83ad15b6056a00bc001140a06c44128028802b282c22f8a05141a277c02a4007801228340028a030022007c005811510461664683800318b6063c175842d109635244a180ad01f627c40658d17000e2b6c3be4011822a065c62d818f05d610b4001884b0652341c4698c0d001635240178db91af60cdc008806d116a005c5cd802f1b7235ec0058d491a0e065c08a8c5b031e0bac216832911a61c9400488230b32283400780151416372c27a81a100ce032c68b806313f1005e64b8d7b0016352468380ad022a117c0048241003231bc62d8a030eb6308453489f30cca033407d88df005e032422f8a0d15b6015200ac45f141a2b6c02a4011800603ca003ca0d13820abc1f38178800700144d180070012090401b8a05000a268c000800901aa01ac00187510146003c21d879b018a22f43b840078012283420480050fce280c0078977003d00060028115141a308462d809718de001c5cd894702ce000464b8a1e80030004506800b022a117c56d8055032e341c610809718de316c00280071736251c0b38633095635646a4802f1b7235ec46980ad1542009c06f4001992e045422f8adb059e00540ab836f00120004007801112ee283402a8a0b012e31bc62d8c21000e2e6c052870700d600140178a03002e250c5c38c851346030c00180e0802b0044506800b022a117c56d80551416065c00480011a0e308404b8c6f18b600140038b9b128e059c31980a50e0e22f42558d591a9200bc6dc8a03001e35ec35587b9192e234c55088b50192237c01380ad002e250c5c386e10ece006a008ca0d0016045422f8adb00aa065c6838c21012e31bc62d8005000e2e6c4a381670c66029438384ab1ab235240178db9140635ec606875b14d205744698aa1116a004401388df01910046610800b141a045404b8c6f18b600140038b9b128e059c052870714061d6c6068a6902ba27cc6838d49015a)) (q (ReplayFast.packedGroup 2 0x1c1c1758047014a2e1c5ce8b9b0e42001c56d805f14161a5440c845f140a2834151862100ca05da001c02f1b7235ec5028003031e002c506809718de25a442581970652341c4698005192e250c3928001001e003434a80130dfa04dc2698977159a20dc16784f508be35243d18599102e1f7468b80cb00ce) (ReplayFast.packedGroup 0 0xa05018e0b3c0048003000228145068c21001e045462d809718de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004000800a00000804000040000000000000004a010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004000800a00000804000040000000000000004a010000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004000800a00000804000040000000000000004a010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 85, 87, 90, 154, 174, 183, 205, 207, 219, 234, 251] 0x80004000800a00000804000040000000000000004a010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
