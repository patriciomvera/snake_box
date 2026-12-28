import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be33c4784f)) (.fork (leaf 0x1da1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c48821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e639c728e3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x72064)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xc05792f0)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc31853) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16a2744a815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1da3ac728e3)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x18628c41803) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xcf597242)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 4 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c48851)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16625c49883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1f22e45a839) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23646b859)) (.fork (leaf 0x1021f43a86d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1ba2844e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc758730c)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1762b4558a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11b806)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15a2444688b) (leaf 0x132834))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc53837) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c4748d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x102169) (leaf 0xd65a5348)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 10 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227448821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x16224446889) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc3d802fe)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc31833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22a453889) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1de39c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb355f2bc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x13623445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xd2d9e33a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x16a2744a893) (leaf 0x114e22442))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1de39c678c7)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x2022043f87d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x420740c815)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ba2744681d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xcb58f240)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be3646b8d3)) (.fork (leaf 0xf21dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x87)) (.fork (leaf 0x1d62ec5582b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023846f8a1)) (.fork (leaf 0x10f18d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1822844f89d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12581a)) (leaf 0x1be33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3582f) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e899) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14224447889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e42c839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x610a212422843084)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17627c4d88b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x11e88c)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc29833) (leaf 0x129822))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1131a7) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xb155b2b4)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd159b244)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c437851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d2394718a5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459833) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x107163) (leaf 0x120890)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10c147) (leaf 0x2023fc7c881)) (.fork (leaf 0x1762b45582b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b22644a889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb956b236)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x17e2dc53897) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141852))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xd85a9248)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 11 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c234467891)) (.fork (leaf 0xde19c2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d639c71863)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1da394568a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23646b859)) (.fork (leaf 0x1f61ec3585b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1101b1) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11f88e)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ba3646a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1722c454889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb5563234)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19623c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2e45b897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd4da2246)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61d439863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16a2744c895) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1f63ac6d8cb)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c6585b)) (.fork (leaf 0x14622c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e62ec59893) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xcd593242)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1cc33837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd214424809) (leaf 0x5702e)) (.fork (leaf 0x1da2b44682d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239454869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643484))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11d80a)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2023846c8d1)) (.fork (leaf 0x19e2444788b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023c440871)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f899) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f821) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ce394718a3)) (.fork (leaf 0x11018f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021e43a859) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x79072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x17627c4d893) (leaf 0x128649276))) (.fork (.fork (leaf 0x10815f) (leaf 0xc157b2f4)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e635c69853)) (.fork (leaf 0xf61cc31833) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x10d1a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1de3ac738e3)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1161ed)) (.fork (leaf 0x17e2844f897) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x122894)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(prev h 4 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1101d1)) (.fork (leaf 0x10716f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x104139) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1a626c49883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2ec5a8b3)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43a83d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc8589310)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb8569236)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2e45b837) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x124898)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x16228448889) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822e45a899) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12620c09803)) (.fork (leaf 0x3603c0600b115c2b054030) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc4d82302)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1722a452889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb4561234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x13623c45883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x114a27)) (.fork (leaf 0x13e25c4781f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x123896)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 120, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f636c6985b)) (.fork (leaf 0x2022043e841) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x121812)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1dc39867) (leaf 0x12c828))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4f01e)) (.fork (leaf 0x1da2c45688d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x13e2744d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbd5732e4)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023846e8d1)) (.fork (leaf 0x11718d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e638c69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xdb5af24a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1ac3382f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d6394718a3)) (.fork (leaf 0x1a224447889) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x640a813024043084)) (.fork (leaf 0x1622b454831) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc357f23c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61ec39833) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1d239c63867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb255d2b8)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1922a444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xde19c17827)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4d897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd1d9c336)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae35469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x16a2644a893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ea3946a8c5)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13a2544681d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xca58d240)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x103175) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa212423809) (leaf 0x85)) (.fork (leaf 0x1d62ec558a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xba56d236)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xba16c2a853)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4e899) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xd95ab248)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 57 0 1 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234467891)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c629c51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e639c718a3)) (.fork (leaf 0x13625449883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c64859)) (.fork (leaf 0x104a07) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc6d8623e)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b23544a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x10ea1b)) (.fork (leaf 0x1d22e454889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13225c4a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6565234)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xba15426845)) (.fork (leaf 0x17e2e45b837) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xd5da4246)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b635c69893)) (.fork (leaf 0xf61dc39833) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14624c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2d459895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xce595242)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5b036)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1b62744d893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xbf57723a)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x202384688a1)) (.fork (leaf 0x19e27c4788b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xdc5b1360)) (leaf 0x1de37c6788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b42682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ce394718c3)) (.fork (leaf 0x10d18f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1021e43a869) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1762744d81b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xc0d7a2f2)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61dc39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x14227c4d88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x122814)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x10116f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x102139) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e63ac71863)) (.fork (leaf 0x16626c49883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021f43a85d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1422744a81d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc7d8830e)) (leaf 0x1181c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d439855) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb7d68236)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba16c2684b)) (.fork (leaf 0x1722dc4b837) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x124818)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1a224446889) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11620c05803)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x10d19b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc4581300)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ea35469895)) (.fork (leaf 0x1e61cc29833) (leaf 0xeadce252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63cc758db)) (.fork (leaf 0x1622a452889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11a804)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1141dd)) (.fork (leaf 0x19623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x140850))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x123816)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1b635469893)) (.fork (leaf 0xf61d439833) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394628a5)) (.fork (leaf 0x1aa2744a893) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee39c6b8c7)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043e871) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xcbd9031e)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4e01c)) (.fork (leaf 0x1622b45288d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbcd722e2)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023846e8d9)) (.fork (leaf 0x11318d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20238440861)) (.fork (leaf 0x16e29c4b837) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12589a)) (leaf 0x1be33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744c821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d6394718c3)) (.fork (leaf 0x16224447889) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc2d7e23c)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1e61ec39853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3a473867)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c23746a89d)) (.fork (leaf 0x19226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd1d9c244)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c434851) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13a2644a893) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3d83f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xc9d8c240)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x102175) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5)) (.fork (leaf 0x1d62b45588b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c72869)) (.fork (leaf 0x1722844c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2dc53837) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xd8daa248)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c234467851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16629c51883) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e639c718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722d454839) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102a03) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12222408809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xc658523e)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b235462855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109145) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1d22c454889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xb5d64234)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6789f)) (.fork (leaf 0x19626c45883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x20230440841)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4781f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd55a3246)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa2744c895) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x18622c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x4207c0e81b)) (.fork (leaf 0x1722d4598a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xcdd94242)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ee1dc39867) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5a034)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1762744d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11d88a)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846c8a1)) (.fork (leaf 0x19e27c4888f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e440879)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x142854))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xdc5b124a)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e899) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce39471863)) (.fork (leaf 0x12223c46889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43a839) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11e80c)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1101a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de3a473867)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x14227c1081f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e2844f88f) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd0d9a244)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x120810)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ea1d439855) (leaf 0x12b826))) (.fork (.fork (leaf 0x107147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1722644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb8d6a236)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c6789f)) (.fork (leaf 0x15a2744680d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2cc53837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xd7da8248)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14e29451883) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d639c718a3)) (.fork (leaf 0x1a228448889) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14620c11803)) (.fork (leaf 0x10e1b1) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2744d895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x11f80e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12a824))) (.fork (.fork (leaf 0x102145) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd45a1246)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e635469893)) (.fork (leaf 0xea1cc31833) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a25449815) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1de3ac678cb)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x121892)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb214424809) (leaf 0x5602c)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4e89b) (leaf 0x125643274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbdd742e6)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023846e8a1)) (.fork (leaf 0x13e2444788b) (leaf 0x133836))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf61cc35863)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f899) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdbdb024a)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc35867) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e6394718c3)) (.fork (leaf 0x14224446889) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x14227c4e89b)) (.fork (leaf 0x1722dc54839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622b448831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xc357f2fc)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1aa34c62895)) (.fork (leaf 0xe618c29833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1d239c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb2d5e2ba)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x11e23445883) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13e26c4781f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xd259d338)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 5 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 9 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae35469853)) (.fork (leaf 0xee1d439863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2644a893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1be35c678c7)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xcad8e240)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x108175) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xbbd702de)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x116a2b)) (.fork (leaf 0x10e18d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x107151) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2dc4b837) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4e891) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xd9dac248)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e234467851)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x12789e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13625c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722d44c839) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43d875) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x15222414809)) (.fork (leaf 0x16e2d459893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744a88d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xc758723e)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x110a1f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb6d66234)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13a2444688b) (leaf 0x10760740c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xde19c27847)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xd5da4346)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61ec3b873) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1d239c728e3)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18624c41803) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xced96242)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3b47586b)) (.fork (leaf 0x1762744d88b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbfd782ee)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1d639c728e3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f891) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xdcdb224a)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x37213ac36506ce16ec53942738fa61f64080405380a629e2138c3a3074203fa137ca7f10d22cb4435426d83be0a9a135c86514fd09a649b8a8084cf18343078a9084cb25a44b2896312ce041430386091521098e74d896b1d39097e45488ad0209087e686821f1a1d097630986151521096e451889d0209073656581cc84b3245c48a810084af14ec53f4255997e3352126c86d14fd092e53c81d1159a072a096cecb025a3b32123c8e10421091655b810c848737dc706412b9cc204ac731423d9dda08f2120c39308a908fe577845c847708ec77b423d9dea08ee778812f1de508e65788352846f1d0c59542358cce26b20e8c1d114f108963d88804842b343410a8d0e81e703cc53f40938126156c53e421b88b22a1210bc28504fe03fa042c0850a8629fa109ca7902ca10340ae41f7852207da108c8851666220a0e5c1cb14f1081e2dc8a72840711e422a420188fa28dc53e41fb911a07ea0ffc365069a07f617e82ff01fd03ce079886903f7224408241f98b7a29ca0fbc28901fd07d653e847903e7024410241f1822e046408141ef8f2e259c49c41ed905220b408041e594fa083c567820a81e729fc43280f310d1078e17a82f101fd05a6145816883bf0b5416d8102838f3c4c791416782ce35ba0e2c1671ad9070e0b38d6a8383059c6b441bf82ce359a09ac135190106f609a8c7e837704d463e41b9826a31ea0dbc13518f104f609e8c72836b04f463841a9827a31ba0d3c13d18d9069609e8c6a8283050462a41a38282314a0cdc14118a106660a08c4e832f05046264195801631120c9c15117d906460a88bea831f05445f4417d82a22f9a0bdc13f179505160a28bba82f305145dc414b82962eb20a9c14b175504ee5ce815302762e3a0bbc153171505d6536879a82e729c4280417194da13b20b7ca6d09d505b63cc8a8082d71ee44aa416986be0d3202ec05d01fd059e6b180011ac905760e38a78829b2f0c5e281438a8229ea0a0cc49024a312a09ecc6718d204e653c816714fa18fa09bcc571592316209acc75025231da099cc351866301c5628c08812f03a460f400b801630bc60f80fb0016053c0a88c2f012e2f745f68bff0016054409f8c2f012e30c460a8c17180e30245fd8beb02ba2f6a07dcbf115862fca04bcc1f17a62ae45ea400b82d2025c0a88bef029e2f840a68bd1028a2f0407d8135026e04e409e813300163c8478f8b508017002c5af413382662db209ec14116ed04e609e8b84826f04e45ca4135826a2e9207dc1431765025e0a8814f027e05140a58c03180a2fc45f98bed17ba2f7c5e98bcd17762eb407d813b026e2e345c78b8916fa025c5bd40fb973a2e5c07d416982a2053c09f8c191836301c604815b17fe2fb45ef815d97962f0c55a8bc482b730246038bf1157e2fca0a9c15316f2041c5bd4153826e2df20a8cbe3024e2f920a7c13f029a2f3a09fc14f02a204fc09d8137173e2e845cc8b8d171e2e245be809516f505460a58bae829f05145de414d829a052c0a18bb0829b05145df414b974e000c5d44145976a04545db4143826a04fc5d14135827204d45c94139827a04e45c1413d828204f45ba41418282050c78f8f1d169d050e0058b5c828304cc5b5413f826a04ec5c84135827204d45c04139827a04e45b9413d827a04fc78e8f1b169904fe0058b5a827b04cc5b4413b826a04dc5bf4135827204d45b84139827204ec78d8f19169504ee0058b58827304cc5b34137826a2dbc09b81391e2e3c545a3413980162d5209bc13316c504d609a81371e323c5c5a4413780162d5a09acb65026729bc5b0400b94d62d4a004c00915fe002a098c00915fa002a097c00915f6002a096c00915f2002a095c00915e6002a003c00915b6002a002c0051542001a094c005153e001a093c005153a001a001c0051536001a000c0011532000a092c001152e000a08ac001152a000a083c0011526000a082ca7114da2a32081ca6f14d62a2a080ca6d14e22a2207fca6b14de2a1a07cc9df001503de47a800a81eb1f1c00340f38f8a001a078c7c3000d03be3c4800281db197400340eb8cb6001a072c657000d038e328800681b7193c00340d98c96001a06ac61b0005034e2b7800681a315ac00340cf8ac6001a066c561000d032e2af80068193149c00140c58a46000a061c5210005030628b8006817f145400340a98a22001a053c50f000d029628680068147142c00340a18a12001a04fc507000d027626b800281371354001409989a6000a04bc4d10005025626780028117001c26680048113001c2658004810f001c26480048103001c263800480fb001c262800480f7001c261800480ef000c25f800080eb000c25d800080e7000c25c800080e3000c25b800080df12b4004406d890e0022034c4290011019e13b800480cb09cc0024063848e0002030c2410001017e0a2800080bb050c000405b827e000202cc13b0001015e09c800080ab029c002404981420012023c09f0009010e04c80048073025c002402f80da0002015c069000900a60338004804f0184002402580560002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x38d21d5cdf71c1d0e966e78de4873f37446f243999ba2379a1cbc1b91b75059e6998166872b34d40b343919a16347a1c7cd0b1a410e3666f8cf48017002c666438b8016332a1c4cc23034904ee1c4813b17f10e265fa8c0e83273bec0c941bd9df2064a0dacefb1dfd068e77c8efe816302c465a4153816232ca005c0b1001632da0a2c153193502c61c481a3037a06d4058814518c50e260a98c9e870f054c64e41939dfa064a11dceef047509ee76e827a86173b64185412d9d6a04b21c2ceb30259070e75881c285c73abc0e141c19ca607020ddce51037504ae727812b05c6396a095c12b1ccd0bbe6e082ed859a36b20dccd7f037106a66be81a8834f35ec0d342e79aee0662166c1bf05ce0bb46ba82cd1b090bb61768d9285cf0b9c6d041679a8a059a0becd4302f905e66a08178839f34f40bb41bf870606fc1778d3b039e352a177c2ef1ab10e0e69283819a220df667d837999ca0bc666982df997a0b3e65481b7832e32520d2cc390299065e16882cf036e069462d8c37032d0b3e1678c8685a330840e3cbf51815024e5c48092838b2e1c0494193838a064c1688f088327064c78841c5838e07141688f06838b064c787412d825a3b2416f8ebe825b04b476941c383863b1c16f8ebc838704b476841c183820b8c72f41c1825639aa0ddc1bb05c639720ddc12b1cd106e60dc81bb059a36320ddc2ed1b3506e61738da8835306a40dc82cd1b1506e61768d9883530b9c6d341a7834e06a41668d8883530bb46cb41a785ce36920ccc199034e0b346c341a785da36520ccc2e71b45059e0b38199039e354a0ccc2ef1ac105f60e2817d039e35420bec2ef1abd05e60e18179039e353a0bcc2ef1ab905de0e08177039e35320bbc2ef1ab5054e0a981bb0162317c0d44153859e322a0a6c14d0372069c0cc8c5c829b0b3c644409382fa024c0a6817902a605dc17843758c6a29ea1b6c4e7007e29ca13bce4b06ce39220a3c1250316057c0a3425780021f443d9878e81570d9412b4079822a02ac048807884cf09dc542426592c62594133826486d7237447480af06a5091653985b7160e07e2088c24502210d7622a8a8486b7117c5424313862629fa1acc0010f1d0d2649c8a80825f04bc51f4347800a1f3a098c131094d037e06f8a72868716d453943418b6e29ca19fc86b14fd0cee4338a7e849300041244339824a051a18bc31714fd0c6e18d8a7e86330c6453f40e181c229ca19bc107005907260e48a78835f06bc53b406b800601aa0d5c1ab14ed06c60d88a76836706cc53b4209841229f2105c20b14f908361068a7c866b24ec5404333927a2a02195c68314ed0c8e33e8a76860f24fc54040098012299a0cdc9351501063e5018a848297115c54240fb801212ba058c19b016230f461a8c3301f602c461e8133186630d461f85f5183e308c606814b17e2160c5f940fb94e6047a058c307031e307c07d8323060e02c40a58c0f17ea05f4049814d02f2054c1788177170e2a9c5c44323860e29cc6048c0d0162052a07dcc07181a03ec0a540b197e202c45f9425b9c4a096c71341ad835a29da190c0bb017203fa18eca730ea614fc103431594f2062c0af815c861f29e40ac81d503a10bc61788b9a831f063c613427b84f63b9a185c27b1dc90c1e0c78c28829b05345e3409381262f5a181c03b00560a9a17ccec1139e3b0a17acdd305ba3752162cd0d0e1a343a119ce251126389a032c2a500ca0a9a101c0050205073e6a481371a8d065668d8d1d1a1a343c6808ad919f106461a58abd06a905ee1568aa50551056e4dc82c482a3073c53c414f86a22b8c1a54141905620bc09fc203150904f620a818307ed04de1198a78826b0c9c4498a7e817b19b43378100812f041c26e400b826e0bd409a813d028a31940a0819102f6002c09f814f02a231146198c4717e2056c04b8bf317e230d46198bc3178a02f42ca8a72812f2f2c5ef809717e230cc5e980e6812f2fb45ed8beb1802305404b8c2a82f705ec5fd8195026630420c8c1950266064460a8c2d0016311a17ac2cf191d04de6518ca105ea324409b8c9285eb051463081b5037a068e1678c8c828b068c17a818f185a05140c88c1685eb310c0c78c27183e310461a8ac71865063e0a28c131822056c0a5c13b17ed051609d817b17f904ee0c782f505f205140a582f102750be60a68bc885eb024c5ec42f1972e014c5cc42ef9aaa001c6ab42ed9b1e00146c842e79b3a0a3c6cf42e39caa0e0472b42df85be2a0475b89c11d710b7e53b8eb7080e3ae213dca811dc609ec77042d19e0604c478241939e160024786419182f630040c98093029e2f720bdc19105a205340bd42d181262f6a0a6cbc314f62f140a6808514e50b3e641867119090b366c087bb1b0508161028a7c81272f4c0498bd4859730cc61a86110c160412164cdcd1bc2378c6e98dd51b8e2bac6df42c7820a049c08142c5935a2cdc4d3425794e60d9c1af8257040d0b0640c8104857326e44d542b78272024c3798204856b1f543ed834c85672a0449d8b2d12790ac64318a7e855f1b2453d429f85d60b84081429980760bac15342939a1a343c3908a7a841f083c53e428984f62a02142c45b150909fe485890d020109f633f8a7684f7287453d42798bde041213bca0b1202280a06ec7530ea21d5c5398a77007a) (ReplayFast.packedGroup 6 0x62c22542579206095a148c291079907be0f78a8088d30a242344031809600c217cc817053e208417c4449889229e2118c83104610b7e16782de821f023c08744b18fbe1f74080418f9452063a257ce4103750d261a48a80849306b412444ad86da0a921a4c3d90c620d22255ca7709c60ff224cc07510521ed424c43b594f60ed2242c485150112a626f809686af0dec1ab40b7816e160c539427784ee0ef2018c0ad030200c2253c49309362a3a252c04d032e095413e8ca4865b0cb41198a7e8947231453f44a1821e2ab4089449f91fe27341c444599c5a04ae22c8e3d02550f9e1f38a7c81d703ac082432d9c4a0cb4713443f986a30cc090442d950239e473f8e95078a0e1411d842d047a0c2c21f82e2893b1d0c594449b9ba60ba46ea449984fe1e4c1ac44939baa0b946e9448f9ba62bac6ea448b8fba02f2244c66d122e2692243c8c51179047e08f860b14e505ae4e6816a81bf037c53944858c6626e413443b596460aba033c0670205087e5398c090769085610f8215151d120e41c883d0201065668e819519ee3402240c4e3012d11fe686844d1a1d11f61548add054d0c0e0328303020511ee7188ea31c823a4c0dd847588ae3a0a238c53b0209050e3a9853f06850216042814284db0a0c136446d8f6a0d62104ca7d041a2adc104446b86de0fc2233c22f02b9117e12780fe8073043401c810886eb0dd4540445d9b7e377c6d5838084f317b413c411d84a20ab208dc11b023a2a3a1feca770c6626e419143b5834a10a217cc1290209093653f824d0675071654082f91d2a0f1421f83fc828b07146538a7914ee324c13e8145195e330a1c3c2f907f909de13b83b4825709dc09542cf838a0e1a0e7c40b039d069e20581a68127071404982cf1a5906a620581a8872f102c1cb4153838a054a22dc1c5028900b604981c5005902c60e280b082ef0714205809302ed0bc60e2809305e1085e0e28093042d066604981c5081606646f742cd812607141664431812607141678d26832f07140498196809b0714049804c834b071404981a4826707140498132836f071404981b71a050e36005838c870b0be41c2412d85f204b20e1c2f903850b8e17c82e2877f10c41df43bd88620ef20ddc2770375070613b8e47038111662188e7288af10c473a44558af615fc080416382c60ce2229c165041911460ca8ce119d5113e4d989b71521113638f871b0209038608283d90f5a256a06fc0e11546037a225c40d02c20572224c1c915a60742223cdd3058e3752042c08514f51116143828d01fd110e61a85f5186510fe7518262887b29dc271875d064510ee04981c5194e065a21cc2d705b22a3a21bc8dd117910d611d830b047a10b2215c49714aa2a121c5c79304d1002e0e2838b086a3294219842b001510d60a9800a886709f464844319cda246473741c598ae2a041ba8c58812710c4049836d038910c653b81c50082024a217c1e714e510b67808192885705140584429986a047c619403180620cda0b6ca7f02da14fc135424d960e093220dc40d07ed0dc653c8165101a203c029841b02b90926130824883cf0dc44678a7e829b32e40f38cba8277329c0df4133827604cc0a6442781060f42212cdb31b8d09f665c81dd197502fe05f827c883f39fc748441799c633aa12fce2504be389a209c809165e202a067c887019e21f2208cd0d0e36343a207ce1d1c61102e6b882531ae5013e02783d688130d841a640a9864602a419544059d263a8a200c7b9139a203a09ac13502050ff61c282e304760c2c0d1823d03790fee1a88ae706990cfe53f810503f614f419f40b594e617b429c8206816702cc05a80fe84a705b41298a7e85830b0438d871f07f50b0638b871f0e421c6c1608a9087f7207408243f993a6105440243f5939226cc4d742578f2a095a1f8c3ff007a0a921f3c2091596082a1f0c6650cc204021efc17f06710f76318810481eb0ccc07a826887b7240c48281008463240c11843d992ce25a40824143828629ca0e6ca79039a072a1c4c667137226c2118c79304ad08b61168231151d05d653f8253138605d41c489c487af00c405a8181066d016602c805706b90f560f581e901fd0f4e0af8338835b0e741cd80fe835706ac56881ac87a307540ec8102879f29dc01d81d90361056e333815a879b00cc0c6833687971ec41ac43c9918e231453983ff007a0a9a1e3ce011c350ea67008e14870737646f743819b5e370a173cdaf1b91073e0e782e686fb344c69343799a2634b2178c1b719f90bbe6738cfc85db339c6814197832e3352016c02d19610b7e64b8cb0859b00b465541bf992e32aa0ccc17705de376a0bbc17705da37120bbc2cd02ee06640df8d78859b0b346d8417785be05dc1c18d3e85bf0b3c1c08d28859f085c1be8d14842f06dc1bc8cfe836f06dc1788ce8836f065c16f8cd6832f01341678cc0809b00b40db8cac805b06940cb8c98801b003c0068107009a085c01642c785d6205c41082e1058d0e2647787a085a32754279427b94be1412111c4270751071e24d8222827704ec1c4414d8276308c0a682d11875069609d81a5038e3092096c12d04f50e161c2827a878b3a6475443c39d323a9a1e0ce971d4d0efe73b8e88877b39dc74343b59c8a07021d9ce231c6d0ec67108e36875f388c71a43ad9c42))) (q (q (ReplayFast.packedGroup 6 0x9cc1ac845480472a1401183ed150229ec17983010a4610541f183e907de0fac20d87b91436115c29f88ff0982273434d86a30d4a1d4c2948a7d01b2030415780e506ea051c0fe402395020f8c1f483ed07de0fac20d84c1150a008c4e6835d0192030a060c0c101a20412061c4c1029610dc061830906990326064830107c60fa41f683ef07d6106c47f89cd086e1ee4284820106960d344aa853b11d2035425e827303da032c1fc809504e9030e3dc843709822a141a5834d02960d7447481e70512080425480c30979146e28c81028a1b23ac0044437904e10da1dfcea31d220efc21a44ef95021e5c28643598f261ecc1ac433788ae11c2011c0230d4e29ea011c0231502286c53d402387d60fb41f48a8500460c0427784c106ba052c5408a7b0a7e209c19b83090a59142647f80c9105208043dc816b12be03541ec81ed04e60cc219bc8ff01920c0405b83e307da0fac4e6882710522cec10087b902d602f44af80d504e602bc29681e7056224b44d88a4f148e1ca4132833689df103453c40db8962238445e4023804614fc53d40c184e6030405080db0f66202a254c8ff09de08040b580d504e601dc080833189f2036e05e84a90201008e53c8a7b0d3629f41f683e30a4602dc29486a30d4a1d4c2608a8107d20fbc1f589cd0836105447f82730662079c46282a5004614240a3837502920abc0f780d10f7201dc06c80db0886041427c84128a130fb41f58a8503fa14b2198c753150a130405b853506860104152833106be13bc1ae44f5946605aa277c7b90402131c4af4337848a010419b820681b7142415780db058d12964058b03101d0c2e40b8104847b0c2c11e43c58a360f1217bc4ef09ea12920b3c2f70a36059a216c51b0859071628d81c4887713bc27a843a870f146c1c3438385ee0e0a049c4f509de024a1d5c2f70755090e17b8242805b13d401642f189ea13bc178421789ea13bc10b419989ea0bdc2778198859b13d4166443189ea13bc218419789ea13bc0cb404d89ea0132099c4f5026509562778254836f13bc27a81b6801713bc0058cdd19e908ee28d823a847b146c11e454785ee37ca2a2c4ef19b5150e2778cd88a830bdc6fa453780a60442295c52b0559142615681e70a46142415444378faa10da29ac53f0ea614a405383428a531d4c18e8529048914ce47384fd10090d6e542835b15ae052a298ca35097914be1bd834a8a5b0d3456083548a57079c284410b811e042a294c041066f079c15240bb806a02ec00640e5806a0cda06cc0db055e039406c84e68a4f0dd4157452586420d2a21bc8c514b2160421b40db81b603b44ad452386ca0fc20bbc4ef05ee13d40bb83830a3a066221ac51b025a10d2290c9b90cce269a28fc4ef09ea0b3412a8433032d0de61bc817886732b84151415782ae052419c451d891e36fa28dcee9146a3baa17bcde905ee37a44178dea85ef29fc17b8dea871b13bc66d838c832b341c0ca45198e1a087453e4517830a29e2277cccf0981114653e8cf91a0a11420c8ca7f03220d54539836709dd14561b285008a2700ec16d847c8a2311d4749450f8fa21f5c080450d9502259c183450b86fa073a020c36d008229da284c0410685141e68682191a1d1416539808306de037a281c37b015e0d3a280c37b015e0d4a27fc4f5183e10a402644eb8b0213aa27bc10109060d62209c2730825087e180834a834b13d40d2821e89eb2fc405b8bf2865733b4680832a89e70f346e544ef8a7e0ac2276c361015e0d42221c6a30d4a04020d2c1a50266110c60f44eb8eb21d0a274c539055d139e4ad8b3312b906260c4818703f913866e9829f1ba90b266f082c91ba637542658db3102e11fc26ec1791a2e34aa26dcdd305f2375202dc05b040912d616182bd055108ae173839082fb014c15f880480930c4c024831a82f308ac0bc416784560e3c68381671a360e5c69783a502fa090c1e683ad1b9609dc6f083c11bea12d41c341cf8456073a26cc22b02f90e56115839489af08ac0b34177845605da0ccc22b033113564e689ae878b3a2c0dc8e93038a0f1473f83871cf6098c75142b585e60d7c15a43378176012c19b44d3840205aa213c31b062e094421344d188c6119425f413188ca04c220bcd1b032a0b1420b44cf921a056a266c44d14f5132e6e988211ba90cae68c8ce105dd03ae05480eb065511c653f847101e5115e53f888d08ad128604784a0899327341f189ac880f101c54089b914ed08ae69c822b1a6d02c60588ca7195d066e0cd8b3f04d1131e4b48a7f07b214ec07942418d361a9c3548a7d150a11e417984950481131653b875107f9130e53c818302b913063548a7a897f076c0eb8a8e897b21f459d887e897723a446e8354897322e4147834c896f26bc58f89a4896b38247518e1d1d2638c4257847488170a0420544b3846638b224cc041012d115e3cb824c88170d7c1aa43bf9d3e070a1c8cddd05ea1172097ca11025d0e3e1c8838f1a1a343c6828cf915b233da11bc2370e86125c54243bd943629ea0e0c1c1077d069e0e083bc82f305e40d3415382a6331a058c0b119910efe22b83be8373115c74241a98352102c0dc8dbc889706a46dc43cd835236da0ddce43037508ae1e68a7b0ec608ac53943cd94ee1d7c53d434980fa0d22124c015049101de03b84988317) (ReplayFast.packedGroup 6 0x13620bcccc50a85032e05b80ca823324641d340c190520302056c087069100460088248801b02b4006406b831629e201bc03702320764022806a828b15e40e740e585e613b203bc07711fe2a0203bc077150a28a452a8267150101de03b873b14ee039401e807706ca106c39c40e580ee1cec53980770af62734072807714e629ec2bf87d3088503962c68a80814f0a3407240779926116c058838d0a8a05142a18cf1071e329c53b8a7904fa36ac11989cd1d56029c01e830b1b7e0d9453d8ce10d4e33ac0ca8395072e1a943518b250d3609cc67c85371a02101c69182a31a5e13641e68dcb05920e642a083ab05ee296424b8e3902f21a9435182730f7214cc2218077150105e660f84290266384424783ad06560bbc69581791b6606646048a8104e601dc0808a7b143638e43538ed70f7208cc755853f066203640d9808908fe0df40e7822b0a8e382c70e8e31095e070414842f794ee029c53d803d139a1a942a48a80833333846d58431039e08ac1c085470706066215bc1e903d61112135c8e90801029e0538a808333382c703826a814f029c53d41439c6212bc20240e18b0e04aa055c4e712be28d415b40a7814e36fc6d58c9308b602c41c68545028a150c678838f180e06942478ced032a0e541cb8a73086e38e43dc8ca714ee29e413e8233139a3aac353853f0ea6286c34d8a7d19f20cac6808d3109b20f346e58399098e14dc03b84070286338406c82ef09821a943518443015616340628331092e348c60f81fb1a560b2411781790a8236cc1d58dc705ee151c70583af04d6381c0cc80890f2e259c2b280e1068e06cc51a82a3056e12643f4888483330b2c23f819884d73b5c1e24143943629cc29f836706be050c137826b125a257c43a8443012a2012263c7d90fa6110a25ac18102fe03fa161c431039d082e105820f0272134a053ca7714f629cc16182bd055a0d7c1b381430a7e1d4c18e84b5014e101c5408a1b066e131c2b1450385020d9428a8af10a0516364d282a980ee02f2072c18101c904861548a7282170484085452b94b21f544d2430b85860af41b282ac84730814021820c81930d9c11c80c883670c2c0d942a98a560aa225aca73057a14ac25a458985e615aa2b7c56f06550f1670f8e31095e07041e2812b0b0f38b42c2ce111c3106ce0fd83d9036604122c1ca1b08ad024e04981788287050c53944c987b2257a1c8c8dd080103163dc80c485ef301c53982f70a0e0e4220dc9cd134a132414782a4852734346878293083515f625782919d162a0473c82630521095612a82ec848f021c123457999c210c2202ce8b04c60f0473c840488170bcc20540db918a15e406d44c9880e13242bac8ff150106ce3d78797068d06c60d98aa3036115ce0a285428ae3377c2a344118fb21f4c22143919bba0e4422381cf08220df21c1cce114f60e0c0bb8dd31baa132c40b847e8adf156c68b456d94f2329c13e81768ad70d7c1a9406980d20a8a2b4cc35024630ca2b3c1d900d5156e1628cf88a37156c0e742199a1a343c10c851a8acb259c3d6895e8a9323fc055854887bb0f741594109845e0422070c08b0102022407045638c620aca10ecd0d1a1e11fc10e8219040515866868d0f043a08640ef4549935a15242a9455f94b21f542a9422783ae089a0b9c05302e5157613985528ab714bc1be42f7992629dc115855b039e021c044837d05960bdc177455b992629dc1158ddd039e374c6ea837d05f20bbc21f82f68ab3374c6ea84cb061508ae6d5822a87970f2c1a1453b94f2329c13e8216891f324c53b8a79194e09f429d445d8a8e123c22e45579a5e1362033c03d095100ae01580668aab330c2a1455393522d044d2411d85aa04722a8c277095e38b423a812b0859152e6ee85468a930a3c20384a88a7706fc12a43a780c60e9a29bc9ab164226ba23dcde1075a150413b8e090782387423d453584aa33b2055c66d015602f2297c25505dd14a66da8dc68a3337742a38e048a130f644ad447b88f60e1a278ce1908b113966958178880b11d47498ea305c610d2156c2ad15520aaa148c3c108ea10141c34227844e06ba025c04b015a0a421f1c03103f909ee13d84f086db0fb40118a730a4629dc33383e309520db453d84c5150100ce511895e801b00cc00644bd82021a92256c3810705091e03d81fb0a9a091a254c36505490fe64748536818b09cc2994023804615fc53d80c51052110a062c023018a2a021accd0d0a32343a062ca7b018903463ea89b0815709cc1ac4023804629dc05586b714aa1ae4139849f150102ae0118a770eb202ac26040bf8f5a205c40340ab94f6008c53b83e307da02ac0f384ad017e008c3338a76817f0ff454040ab95020fe43dc8a7b0a7e2a140118a7707d20f8c1f683eb139a26e43198a1b11fe0abc06c80ab06020bcc0798667017d02ae47f8a770c6626e43dc8a8506ba08044af89670cce0ff407584ad01a202aa20dc71715210fe62068a78817f29dc27280bf0b7d0fbe1f78a7a871323fc1c443ef943618cc1da43cb814e081a011c0230d4e29ea1a5c57f08aa07b4060427583ce23141a640d584e6030a011c02314f1032e2c0852e818b03142bf86a304fe110c13980c08193079c462834e81871e4c48583ca81831e4c1e5402380462a0453d86a30afe07b406288ff0d46)) (q (ReplayFast.packedGroup 6 0xcae73c8e1f07660d6c19543879c0a387c1d982770782150c1c3453d939a26921ddc3bb02b9063e0c78b26868f152c1a388171ba513667028544891f04ac1d4c3a91c5d01be3e9806e82372a1408d8284858729cc0f8853d0205034e06983d882a7054c65c80b108b6324c6488ad5197505c653f835f11a105be020816e807f29cc01f817084170b0c53d41e585021362091c5f50245024e0cb8092836f079410540db904e036a0cbc197036d031603880c485ef01d417b4421950a0bcc24a835c80bb0174539441380e215721cbc283091d0dce1ff841286630dcc1cb408981120cc21abc9cd08410bee1ce81e902c508fe542823f06b90a5e17d8546809f0a5c0274135826a38920c7c18f150906ae24a828b076d018e010801d029901762f88356804b018c012805c829706ac53b405f89820a244f6814a80b7017c02d4201898208044f8835c8abf04a412d43bf950239e41df41359c4e0cb409a43bf9cfe3a2c13183be8abb2734062447d87fe11f22adc743164914ce29989a889a7134c0e4cad1039114061b085008a9326e401e8a7680570124015831a8a8f01fc03c45459c3e0ecc13b83c1070a064c11e82e30a873a8c7498475095e0d6e2c28e3286830a24506835a848b09140fc8341010a07841894225846637f20bdc8dd044904860bd81208a83014c402453d8106037a164ca79082a01441644533968a269a263c2cf14f2329c65784c6882f33ac2288d07082d14c6539853f118a081a21ac8dd0faa1ee440241b7834a0b3c657855519da06dc2b78a7a844f089c53b43d39d460da617183688587085c1e9410999f20b0a048c091021106c60d88a76885f0dfc1bb84be859b307c21482cc86d304b421a823d084e068a0f0c369085d053665c8cbb14f205340f045258f7214c2291c7b911ce2012075c29501d5145609c895a89ff079c29644d3826e134a075ca7b01d62a1435340eb8cce2a0407589b907460e8457b8919150229ec50d863304d21e4c2218107087a0c34540443d83fa10c2075c0eb150223fa075ca8113722a0453d8a1b0c6609a43c980510ea2105424a848f01d629f41178443020e10f4539831509b10ace54089b911fe0aca276c243075913661b281fd03d50fbe059834c85672a04317896905650b26117831481eb240c16440eb950229ec1f78633143614f415980f501d5135e21e8100871309cc1c441238216048a0f0c1e1020507ce11781f289a704e40ae449994fa08bc24c44c7827610cc2aa430d94b20c32250ca1b02d907fe52c84b11179018624a8061074607fa186c7d5093d0c1618683050295126653e847902ca0812229ca7d08f2114a247c3ff027904ee16f813b02f111c608b84a088630dec29241ff816607fa184cce119d60c2453d4427892e2954542410f822e043a188c31114f5106e68b818a8827101c2ba853684f7257c58e895a82e709ec0b941238246040a202c0bd0abd100e5398c0909fd0fae6f081ce86db142c1628a7a80ef0db403b43b5804607bc53943ab86ca14b20f1c1e3075506d604283b4832706d40c943e389821a9c1ae43d386f2156c04943578e9e081a0f5c0af06ad04be511812e80f307ac03c4397845204c21c6c32106ad097661a825d18650cae13b857c80d30db403443118a7e1d4c1da430985da15ba164c79308d907be1458522837b38640d38e2d03dd068e0d181bc83df06ec148411b95ea052a070c28106ad030e53d86a280df242c060406989820c241888a59072e0d9470885031b7e29dc01e80691c7229546d5823300ee3aac649845b0162002c0618c09034a0b7c1c68a7d19f211e40378dfb14f209f456680a70aaa07d453d8ce11a4633c422881ad143633ac2ab838f047604fc68083cd03fa372c0bf8e7907320b240b1824303320dd41d68e1d04ee38c4257847501c2381424782ef065613946d98dc711fe07bc1a3406f815e0bcc276828500de046a1c6ca7b0d35046e232811a80d3100c03440c3872e0c4452c8503148e295452789cd00ee0c2453b8a7b14361d4c29f869b14fa11e453c8acd014e07d4104838d035a04fc17981fd0b06030a1e2c133037d0ef66f08198872f0e5c26043a99c220ea21dbc2f307570d7c29643a783fa04fa1cbc07714ee0e5c1cd83b7073a0e9c53d869a874f0df453c4397872e29cc18889cd00ee0c2453b83a714f61a6a1d3ca7d08f20ef45278a55148e04fc17982fd08ae29ec29f8753071a29e4566820906fa030e0bf83d306ea0abc35282c1099a09cc20980c309f2110a1cbc077083229e21cac0af07c60d32188c31114f61a9a1c6ca7b0d450d1e2a5857109960e0423f850a862329ec03b8311073a0edc1cd8a7714f21a6c1be4311939a01dc1848a7714f60c4453e8a79014e130409f81fd024a1a9406a855c862329ec34d430987d60d1a08dca7306120c44231811b01bd0e0e70f8e3086fb29f405380ff069307ac0fa434794f60d1c54086a501ab19b406a80bc868f29ec4e68347150107d653e822f03e90d1e24b85530fb21f4c2214331810e01ec238430b83fa053a070ced7038a038473f42f78afe01c4198426794fe0dbc21340c9918a03220d4c3950351092626b81a884770e541cb422b89ae0e5a0dac23b0369068e11d81a2839f15041d541b38a82382a0ccc5411c11054e0a98544816302c42a2418b9a62) (ReplayFast.packedGroup 6 0x9f42b985350afa01e20f9c1f314f90d3e4e68434857336cc21d4009939628bc0044197837e14bc2858dbf095a047c0bb400f801e0f540a340639b5633e453b8c9304fa05140318197045336d417340df81be017a027c0eb009e29da111c28b075506961ff83f682970fac0a581ce8333017c0954179877a06640a5c51d1b8d04660cc84d8822b09cc25b40b3834a05e465381be810b23a41b58af1069d01fe1e98a7880f3338453d84dd08260b1467c852e80db0d745408919057100be53c828b139a0a3c540802f085623fc4d28445022a02f40378a7f052d00be146844503fa01e414782b70516111414681fd1502273427a8a7709ee29ec1b988ff0a6e00f4042807f005e29fc50d806d14f62a04222807f14fe00bc1b2828f056e0a041458287051a07f405989cd09ee23fc29b89b71366045428f87b900de02f4202855306a2293c474880f0a560f9c066852480db2c941578375125e052c11487b914f61a9c27883e307ce0a14036846908de088c08c84988abf0a24506828481a728d427880d310fd033606684f08a57113438b872110262a4228fc9cd0a561ecc118851f02c114ae202835111d21ee40b0451f91d20d4227bca7b0d3513d6333832489e328d423c895e846b109c24a823488ef11cc23b843889cb15542198132867729fc50d833a8967381425944db877e1142269c1bf0a5d12ce73c83c71c6612cc26944d58a9611d470284f10389134e257847502560712263c28f06ca1f542964133826605e465383c487170bb41df838f08a20e2a0cccde3033106ce6f181b2839f378c0e7444b9bc206ca1ccc44b073111762258dcc879b0f341cc443b879a37320c5cd190315104e68c84e482a7054c67743f982a633c2005c153001502c60588cee877f02c467842ed8162002a16fc43b05d90b3e21d8cec834b069416f420b834a0b3a099c13305bd065e0cb820a827f04fc54243a98a1e13da0f5c28103d50bde41c859080e701cc17b407580ea2a12184ca4f06110c4e039841281eb20a407a408b80fa022a182c8e1090622f2124cd23034a0b3c05884c7060a09242ab83a906250c466d58310876b0f440e643a9994e29e460f84290a3d0db665381530ae60c1469182490aae0db434d438b8aae09221b6ccf108a10c461888ca702a50ce609982ce862733c467681948623348c115800b071e33846774305801633c41c7402d983e10a40164027804e040a10bc17f02be0742031c54b0702111c03181448213085c084424d9b7e371c088420394f204dc09c84d283930a042c4410986da04220dac0510121066e53d86a6830f10fc2b482030595037e1e384b2819b03341ec40dd94f210640b28313045e01440e440c584a607ba04bca8114360e2a02fcdfd078e0ea202bc28b14f6286c1ba818707fe0fdc0cd8125030e0dd453d8a1b07fe0fdc0a480570f7212544c486a713020ed4037898b060a094c056805f092a02dc53d8ac1015e29cc21b8443012e07ec0c883010499017e02f89cd097a031420a8a7880bf037453d8495067229cc22a853f00bd037653e831114e6086c1b281f101ba06d406f419b8336094c1da405f8886017c04b83be867327341ff821b007a0d940f882a7057a0b1c40583f9101d058619c8804822311742a54029827205840af84f514f9009e01380290221128e3ea883f05e6128c45e43818a9615c428e838083d70d940f5431394f2014420c8312864b23fc15c41c59cf239fc216842703890c7e192831f097d0fde145849507ed025e26f809688f70a5c138423f946a28a411f411f986a30cc21f811f09b5022e04584cc87a707240ae43bf83f6093218cc47507a509d674583c1077d01563ea84d4808f01540238318843700f41ff83650516019203ac28515ee086a038c07500e214aa09fc3d5027d017e53f83011676017c13a82b082b3056453c439f8abe04d21ccc399073e14746e541bf834a06fa233c48d09222a3a185c0a706150c4e53c816508cd06be1e683a51b96090c23d40d794ee012418983d101ae06ba243c827090d16566578554860f0c1c540459385760a9a0cdc19b15010e2e5408903071503464e680d08b2323743d8887c81db2a0431880ed0e321c4c22783328b1f09c41cb43f1849e0fc20aac15503a10eee1dc83ba84f70f6413d4549939a1f5429b4235937208d20acc15903aa054219ac549080e0cd20c7c18f15090ce6052880e866b0ce419a458d950a11e411f43a7874e2a1220ec477083a03ea1f2c3e5054914ae05e82ee85570b541554335880e15241524307860e2c6c19a420d8c661a1a105cce10415010e102820d00860f42286c1d500550de612882ac861328bc3b689cb0a190bbe4e6852a8277014408540938876338417781a502760c2453d837901260d6423f80050299161e28788dd1009160e6e383478a960d1c6ea457d94f6340467c869a8af70d642bd43d39d260f0c1e942ab84a20aaa1dfce93077d15ee162847f14fa000c28381028af32a0447f84848a9f153c448888882a329e40a88aaf03a114ce29987dd0fbe110a299c66714b214ca27bc1010f6213da2bac4c10d4e04fa282ca73022e14122b2c9cd0ac915be12d80030269158e1b082c280630a6c018455d874607f22a3c3ff007a0192091cc35024630ca2a2c2f3092a0d0204bc4f9012d150e075839714ed)))) (q (q (q (ReplayFast.packedGroup 6 0x37f46038d0104860bc421a4059939a1a8c1398a8111fe348c29b89b91926116c53b827d080e39e475586a71dae130453e80091b7e1ee41798cf9000e38e46d58053076e08bc1438059000e0edc1438a7d045e27343518273150223fc29b89b914ee39e435384c10f720bcc029837706fe016c4e687b904e60024474880f045e23fc29b89b71dae36fc0038e39001e1d4c02983d912d2259c29c825b08fe019c5278265076e26e453b89b7080e014c01a81f9040e02540b780f708d20b44469817080cf25a469189cd11fe14dc4dc8c9308b60bb453b82631d5638446d58e8b0ab602f40c2857300de0c3c1df8dfd088e059c6708cea80b713c42738285027213440f984b503a101660a780e50642301c0af817f01660efc228838b0aae0f34279805914fa057c4dc80071c721d4c1ec896912ce049c29c825b08fe324c22d8c0701660efc53b817f05da09f447f82631c2236ac7458053194e055403f81d1037e111c1e8853502ce09446fe8077018211bc42683e3068501664af84f1047e016c02c823919c203f407383cf194e055460f8c33043a024c0a2841309c215b46d9824d07d6381c19540499c3a050a01ac37f06ee0a1c11782f3052e00bc19884b502be0744015c4d1097e11cc1424009800e0a041db40078d3600d408b86a7150a003c351809d14fa1d4c029802b15021a94221849511fe15244db82310f661f5452c83f5092212341a2835f0cce29dc0c289cd06e616041e988dd090600241ac88bd04ae257c46082ad00ce0a9451180411522001c02482bd08720734231850c8093100417282e908ce118c02482450c0e0be2015c02b0d4900d621b8a7e805710dc08b809d0d4604043d9800104b20d7c653800b0cce324c22d8573077e0e3c6d58451047629dc0c287d5139a0dcc3538a8514b216041e98cf914fa3b5c0298dfd00560a2c140828d1d5615246df8e1111ba120c1d4840102c222f412980f101f2232409a847f02ea34041ac841b09e20f341218d2309ba36cc25e8dc71c3a0ecc01a82eb05c20b941748046806b39e46e982a30a9600ec702808c80570d7c3ea89cd06e629f40298a81006a27343ea837304b20d7c542802b04a60ea2015c2ad054a0af415d82d705b207340ea81d7034200ac098846309a211dc07d408d873e0d6c0de403582021ecc00082590faa273446e84830802058412b8299055a0a9417082e505d200d40238a350121011e53e8a8507aa0a142318465045a0c3c0218103011a011c0db40fb845a03ea09acce119d5045e52c800f0b02156a068c04b08f5024624183db019d01ae00b82c50835005e29a818a801f014c09b84c10d361a9c53e8295001e01ac109818d150a0e4c24a83a6801f005c14a86a7150a1a6c53e87310e661a9435184950516024408b8a8101a2110c066810705fa07f42ae800e822f1a8c352873314ee0e2454040d180de2a02066c53f0ea6110c04a84b681232374287848680eb375427084470fd608e44b48514802f29fc14a86a7150a1a6c53e872f0e66130424c81370ea6014c09e849515020a2c179835f097609d40c188ff061e045c08384f9076e2a144e687b900a6034400b8183150a0bcc24a813700a628d411f807507420e8c13883e908c6119404881ca802f005c4af8545084224bc1ec80cd09d1045e3538a85092a0ffc14589cd150223fc13e8a7f06be0bcc25d869b1c223b5c35286a30982329c19c8caf09ca110c08b8e3904e604d213aca810e6629dc24f86a50d4609ca08bc7b90a1e120c0b0880f04ae033c1568a35047e0a7c0938116826b39e41318dbf0672348c1c584db0aae36ac1e68dfd0486329c24f840119260a641e28135075a09dc1ae8db302f2371c70e84f71c6209d209eca7f052a1a9c542869b14fa04dc029841505060c5424a82f306be10bc1ff813d07420e32217ca810fea1ccc24f8a76852b1a94399872f0d4609cc4e685531501078e057808e808729f407f84b502be010c0e8409180a6176c2178321012104f614a813c802b29f40b2837d014e005200bc91907d2080c0b54015802e005422281e289ff152c0d941c986f6072227bccf91b560d1c670852e896f0eac25b40cb819612da209cdab04fa324c1e28339195e139429a8d0100f236cc264851d1b8e06cc2c18ce10a5d0a467458ed71b5636cc7088dfd02f238741d98e7904ee0e1c148854b095e13841968e30831733e468084130315136612882a289af0d7c140838c89930ef42258dfb0a960edc6e382811b7d12f66d98178896f13fc1a14115939a0452237c4fd097909d62578e0508ea386422c8274801f015c00743198a6a0c6208bc11704710f8653b83e109ad034e680846e819f033c26440cd819a034a1f3c3d909e1028605083e6894702b40fd4499983e176a237c52f086911a603784bc81ab07b406a443b82ca106403f44359bfa01e46d981790b060e1a1c4c9cd07110f8e04a83e282f311740bc415583aa0552209cce10a5d0e1e6fe838687ef273424443e3813e0f8a1f3c09f03f10f8e0b9816e86b323fc24580bd135e24b4236411782720d62089ced70335023e047811702250f4e46e84a286b30e4c2848a8081c30bcc1af80e0807312b4283835909c1009e01c80268633340403c41bb9c3a0ebc7188277095e0c6206fc3c701be38cc0dd81a706310d766918a7914ee) (ReplayFast.packedGroup 6 0x94c1278061006a08fc1a0814700b20dd40a48269058e262420040818fea102c140807f86e6164a03ac2f306de01d42ba404794fa1a6a003cdfd14e60c446d580471a463024105827d005a15541df8a7f19c2105c2ab83cd048633ac040822f0852307c03f8e8b11fe098c02986a71dae273418687d519260dcc20182df00f236cc25e80071d560bbc0c28ca7061e042405782e70702141470284e11c3e0ecc03b8dbf095a39e406f4007852e08bc47f803d06de014c0c1804b04e208fc2b2805902d6041409c8007024e130c18783ed06050236025858e808f162c040807f14b223fc539803d04fa29fc1b78dfd062236ac604820b00a6348c6538caf0aaa0efc0468eab0126324c0df8535032a273427e87d50a920bbc1fa855709120dcc1828185079a120c1988227048637f4691820b04fa329c6578555077e06fc29a81950aae36ac47f830911c227344db869b002e12f46d98cf914fe1f5417983730f721a9c76b8e8b04c638440678e1d146a39e41d9828519c2118c29780951b7e10042c180f71c0a0a4c06f850b088612b400082571ba6124c24d80a705d60b84023409585020a9c16c82d7057610e4116841c812726e4299408d94b2162c539808100fe23fc53f836f00a6023418989cd0f72024c1ec81270a9a024411f82f70885024e273895f047e0fcc1f4846b0406094c2ad898b060d02460c183f307d2151c1da408d87fe060c47f803d06de105414181cd08d607541818253024e0f64183897f1316139c101855a810329f434d407f94fe014c040807f0d4d020653e869a80ff08bc0b2858d077201fa03bc2f303d500fe04a8173007d01d61cd839d006901b6206839300b5019e3a886670419016e0c181a480930a6c1eb404194b2036a01ac02f07dd0026002869b14fa059423c86a50d46130400486a70a7e1d4c5408035143601bc221810709f208240f981ad0b1a05041d3845702fe133429382fa802b0eec12584d108c100260048a7d0d35002653f8041000a11e43538a7f05e613042ba839d0d361a94351835f002a2a0408d8289123229dc4dc85790c660ccc1f0894701de0022020c2f3000a2a042ba839d0736246412086a50d461a6c0b28a590962148453b837c804b095403c400780a604e42244005800a1a9c54240058d4a1d4c00780070d46001453f802508aa01bc5404025846e02f40378a80802f33e418c40078d36001453f8007150201bc0618454800f003c3518d23008236fc0028a7f0d4e3b5c1198a7d1bf6001c71c8dab1d16014c1178a811cf200d4131806f014e02f423781010ab6329c60f8095149e291c19c8caf09ca00940f18e1100920bfc17e81fd096a057c0aa81d109c20f4400b821b1d55012653e822f1c723a2c1d58223005e3aac0bf801702aa1382012c00514fe1a8c037846f183e329c19c8caf09ca029c50d88ff04c629f411787b9139a1a9c76b82330ea6130429f8dfb000e38e46d58e8b00a607e41a1826503ce257c4ad84f1027207cc03f8e11004a0bf40fe8043004201d400b8eab07d2015a012ca7d045e1ee476b8e391d1614b4100828b088a0094755815501b2012202cc7b9139a257c071816a80af015c0a34049888e005a020c7b9139a1d4c0078a7d0982001453f853f000e014c3fa880105022a0447f8a1b018202f4281822f0142156c3518443019a293c5238035020e025417f82fd060207f40fc84b502be0b24132815d064a02ac03b821104a6128a01aca77137218cc04b83e0802f136c1c58557035d0016352869b006a00142bf8259000e06ac00b84270d4604541398577000e02dc0e48dbf1b56005c6918c93183e109c0d58ca7078a29dc13e8cf9026614d468080791b66371c1b68339077e11442ab83cd09e6052c3518eab022638e47458a811cf2098c1a584f71bfa046201aca850d4d005e0038577035602dc0e489cd056a348c1af82f3069a066c0a78a8109ea098c73c8537080e36fc60f811300a6005c351834a802f0ce41768c9302660efc1c78dab08a208ec2ab83cd1bfa090c2798a7704fa29f415b81ab1d5633e471c8e8b194e00d41e28413180e14d41c38d0100f210d46d982f11b8e047c2a54005800a2a1435340099502157c3a98a770cce12141fe806d04a6010414583e4800b29f40038e391b563a2c007875300a638440048495046e3aac691809d0cce19b405e86a704b2329c1b68a77192615cc1398ed7030a116c1df84510aae0f34002807d09f6307c11783c5061e15bc1ae8db308ba052c1d68a8104c601bc6fe84bd1c3a38c425781c107820da47518e931cf211d2002c753001e08dc333842706da36ac6918c9308b615cc1df84510aae0f3453b8185139a0dcc24a86a71dae0004248848d098238440038053150239e40378dfd048637f475587b905e629f41af8e391b5608bc053830f000a029c53e822f06be0a04289811d0392040c05c812707ce010a002cdbf09e600144b4825b088e0eb41de82770091001627884e7027207cc10481d100fe08e402181d703b60d5c0028251063e108c226831b038e118c1104009800e06ac35182730d4e3b5c0048dbf0f72273467c80071c7236ac7458eab150239e413188ff0a6e26e453b8c9304fa116c691805900fa020427d84f9099605841658ca70ae6307c22188e9078a0efc228838b00de039429a8017074a)) (q (ReplayFast.packedGroup 6 0x23fc52c801d066a094c4e684890aa619bc241846d0885007600488ff001a296402a400d801200a40038281007e00f40158a7f05e60d8403089cd00ee00641b98355003a0a9c24882bf057a0b5c00681cc8053001c140803f007a00ac53f836100320242013c555194e32ba00cc9cd00fd00360148a7e800f00fc0308a7f000e00243dc89cd094a0dcc29180530056000c24b8077007a0d84057822f00320c3c14f8037001a0a8a003ca7f001200ac01f80610032001c030822f015e29fc1b08009007e00ac01889cd092e0dcc2a9803d030a00b471c834f067a0d140298065054e0c3c013402d801200ac53f8031092e27343538ed711fe08d46498403007e0d746fe827d1812082c0168555077e10a460f82cf032a338412a806b1b5636cc0bc845d04920f346918ca702120b9c0e78dbf0a76160c7028e1f076639e41ad81a71d5612bc34d847519f210b404e8198800f021452c822f015e01441bd810d06c200f414082ab000e07c40c28158810b0bcc140850080c329f434d405791fe26cc4e3853680631ee44e6802b000600c4402404f84860eba014c01509a200a2025c34719c214ba01fca770012199c26289cd064a02643e98442806323a446e80e48013002424a802a801300ac054804b018a00c450d80af001207bc1b2828b007a0ffc055804f054e00fc3dc808b11fe27340428807017e2014410805700c202b441388b1067d015e02b87d5005d021646e8084809700ac025828b06ca02a453b80eb015e000c3dc80b703fa273409286a50b0e02141398804816f29dc1868222815329fc054803f016e02bc070834f035502de54286a6815302a4055c06d005502a60158a7f14ee06ac186404f809e150c1d181e4801329f434d40038012000a052ca7d02ca0d22051c1d1139a1502003c03d06de0aac47f800700a208bc1e8821701460cd44e689ac81470a5c22f408b80960344045805783d2015a022c04503a10286140856a813f0d7c1bc409d994e15b40a28d0d1a1e0164256871f0ab1026e0cf84d8812f1a9403780bd08861f642a94033986a09741328032812b059414382b706fa05fc1ce816281270a841694091884e2964205408f8cca120201fc005007d0236005838f19c2054a045c29706de07dc1f880fe81072a0450d84ef07b20f72040c7970561007e08f8144803b0d8c24683548033007c00e801914e602bc2b1407d82fe055203dc8ff02b501e61cc8047048606ea03bc9cd030a154c3e987d9088501d61ce815680cf29fc53b803d06de035a031cdb51b8e044202ccd0f01163432010c021003e1382024c07b00fa156200dc01900361382023cdab097900fe001802b950a1a9a014c31f04cd000e00184c0802b29fc25f84d107a2020c1948316801b0944161400783020032001c007000601bc27e8442800729cc0238e39000e0c446d58c090416014c60f802d0852140c2728dbf1c2208cc015827d1a4623fc3538ed70d3629f467c84db045e155c0f183cd09e600bc092817f005239e401f807d0006028c04f84cb09f200541f58ca7061e05740f68c93075a018c0818069028a09dc225821b04a212b470e8eab1bf612ca01fc8ff14e6011c1b2850300561a6c53e802f005205fc0928dab1b7e348c604820b005a307c27284db0aae13cc18883cd00a608bc0f180070d4e273401e827d046638443528ca7007e0b3400b8db302960eb4139830f03a20dcc27081dd060600541458eab009100be1b2802f0729012653985031b7e371c67c8d2304fa08cc70884291c7213242a58e1d1c6212bc0e08ca7192630240a28ed7095a381c70c8e2d025606e40e2402b94ee1d4431989b90cce02a40154047808e13ec02380a3013e012400a8a76809329cc023800700b2012453e822f014a014c3ea8391015e02342a181b508e20cbc0484059808e001c52c84f90faa08c41fb81010d49012634e84f904621a7c080404780b2001c539804700ce0124003406794fa08bc52c80530faa27341188373015e023c352840503060c3c033809b0885019e46e88270faa00f41b288bd051609b41e4829f0721016653b830c809323fc4e68231104e1a7c51987b911ba10142a7806d04f5011e00386a5006a29642c5855b0ece174c18488ff11c2209c352858b14360844123888b111e07ec1ec844f0c621a8c4a0885703fd00d624582a8805700fc191400794fe00ac1798007013e028c0528a7306de005453b803d139a020407284c704d500ae00380a514fe29cc3ea8077072100564dc8066800f29fc00a82f3000e29dc539802b14fe00541798a73015e05a2015c8ff137202bc204828f139a14da00ac007061a29da003ca73000e011c6918e3904fa098c6fe8a7f062236ac604820b002a1a9c0298a7314fe001c023807516060dbc01e89cd010200d46df827d1812082c6538caf0aaa3a2c6918e391b561a6c67c84db0aae00ac6fe8311079a090c76b8eab04fa30241058caf0aaa273469188ff04c60a3c29b89b91cf2324c0df8048805729fc1db4015983e00b421481ab0a0608bc14b83b701ca15546708eab1b7e1114147837706fe0efc20b8ceb139a05fc1b9855709ea0f34649824308060b7c03c8db31b8e00ac179805308f20052015c6a714fe0cc40bf82f300560a440a481b08093338429a80d2806b0bcc47f803d06de07bc145804908fa) (ReplayFast.packedGroup 6 0x23fc1848a730a7e1d4c18e83cb016a017404082790be6020c1ec80ed025e113a051ca8111fe0c245398a7f0a7e1d4c18e83cb016a017413785f30106223c227402799c2009a046c0c3011a2a040378a7e811b0404352407599f229dc649827d028900e673c804f00e900c64e680a30cde1f6401884270aa62a02018c0a30626307c53f8dab0fb219bc653808d180e082c02584db1a46155c01b8a79139a36fc67c8a7d0d4e08cc6fd8e3914e62a0473c826300fe0c9413e8c93037e005c0238425009e007c13b8383095e00d401281a3003a338402f803108b20f1c0cb85070071028e53f8a8100de110a040ca7f1436020203eca7d00fa0012044ca7f14e62a040588a1b011102566df80951b561092049cdbf0a52024a03ac277014500e667c8a7d180e00e4539402d89fe00b405482771bfa0f0411980aa808700bc257802d1c3209dc03a804281632a0447f80828137009422c81930062026a051c40f095e00f200fcc0700c6007c28c40639b7e018a021c0350062010a01eca811cf2098c01e40a189e6109427f802d014209dc6fe83c10466028a050c519012e00bc05040939b56024a054c4ff0a32025c01780a8815f199c27540999d3e026204bce11012d028613b80a0807b0f0401e40a187820282054c277095e02a204ec40f013902ae2078025013b12bc04e81928153144401a80438042017c02140a3881e028601284af03460276288809b80be0072025c20b009629e204ccea503850086751802080bf3a8c02f40259d560092016c3eb0059025e0e7802c812b073c1d64093870206ca048c0cb14e501de03b8a84806f06a401b405986f6102a01cc039032e01640c3407d814a01da029c4950cce125c267815b1216115435284430ab609cc007800880331f5453c88dd014a029c0d68a7d01ba059411784c10d4a110c13f80010f6205ec29b837d0032014c203816300fa0674181408f904e087a033ca7f14e62314413858107960cda008c41900a200441308092808b011453c40399b7e051401c806681170a04045407f94ee1d7403f408b8ac2027c10c408589be07e203fc66b095501e653c8ca704fa134a03ac459044a01d203bc1ad0b1901d61e3848e805f1614017404583b20112039c281014e10f2035c7590cce1272013c0b1004d018e0318e0480cf36ac0bb40619c4a389c1968327113a05340304065950a20ec5298913031d01862bd851a807b1444755803c8097012c059405f9d560b8a02ac7d50a79000e0018a80809710cc2ca4043803a064a01fce190092146201ec0251d46068c171801c806339fc01840379b560f3201ac475078500c623a8e94805f387c719402d9c3a0ec2014ce1d1c65009e176838e8017002c1c740259dae0e12010ced70259007676b823c80330544051400d887629e2004c57f011d001e3ec80728007002447f800d0006296435186a5006a12c44e689a4800700ac2818009001a273404b8003001a01bc3ec844280070024015842b0006293c52387b9139a00fc18883650032348c71c800d0d4e3b5c003853f0466286c3a9826304fa3aac02b85231016201460f88e911ae02bc018822f005e0ce400a829306a237ec708817f03d20efc4178e7919c2115c20b8ceb0aae1a6c67c8d0109ba01e474582fb08a60dd416082ae803329f434d400d803200343ee87df0885003600c828f005629fc179800d0a010066057801900121a8c006802114fe0d8447f805500e20cd4241801c80330034140803f007a00ac53f82f306c20064050402180421f4c3ec84428043003401f8007005629fc52c842b05e60d841fd80c70502006404840158672009a006c00d004200540574021807e002401e89cd11fe00ac1a787d500e2000c1b983f709060d14254801d84ae110a00ac0150fa61f6422140158012003401f87b9139a00ac53f80070aa6061433780150a46239c029800509821a6c2218001003a239c3dc8a7f14fa0adc1468287051e0d7c23c8165045e07d404a8239061e07441b88043053e067404d401d86be29f423c8165045e029c0fa8239061e0dc4021829f06f1005601f8009139a00342a9818506e600f43dc802b14fe0bcc1b08007006212342488021045e00540108dfd00120c446d5802b007e348c47f800d02b6324c22d8573077e09f46538c1f078a14d40ca8557079a090c53f80310922123473c89cd0aa61a9c76b818506e638e46df80071d560d740238db31b8e1a6c67c804b003a384470280590a0e38741ad8e190ade0ecc2a8401586d60d4c03282a7100a05f41bb801504960012010ca7d0d35007673c803d044e29fc1798dfd04fa012c7028e1f06b60ecc0d384af08ea10b4670812b0a5e017c28584ad1ba60084253829d08c6019a006ca7f015e00ac21582f306c212e40184007800e1f4c3ec8442800f00240068a59000e03d44e685530cde110a006c00d0056140a006c00701ea00244e6800d080a1a92006c009139a001c07a802b001a125c2a9866f0885003671c8c090416002447f89cd0a6e26e464980b3077e00fc1888dab0f7236fc00386a71dae08cc01580611a46098c13e8eab0006201429188e9080602bc1178031061614d40878dfb02fe07a470881951cf233842ab8025079a011c6d9807904860ebc70e8dc71d1609dc7188075095e138426a4007800e29fc1b08009001a))) (q (q (ReplayFast.packedGroup 5 0x14407480251a46301c10586670ae6136c2ab8011084e0db453c827d194e324c0df801707320bd454086a704c639e467c8a7d000e38e400d8dab011637f415c80a90452142c6708078804f307c1bd805114fa08bc14082f51c72301c5398dab05723844016822900ea10fc0138122805f01ec53b402783be027a012c2db0076159a00ac011084e2a0447f8014803719bc33686a501a900564e68014802738440088427150223fc4e680150a2e19bc6d58c0700f6324c0598d2314f209f40038ca7037e005c10584db0aae009c01b86a704c639e4246849119f229f40098dfd00de110a009cdbf09e6011c009401588222692009ce391b7e109404b8277002a38e46df8425012e09dc65381bf045e0594670804500f2004c28c802f1c32010c25784ad006a018404d40159d1602a41e0801b009200941cf809c8027124c24d8049042a0e7c285840f00c612bc70c8035013500460038059150229f400383b7056e0a3414787b9139a36fc53c8c070416009c6918e3914e6098c47f80570a6e36ac4dc89b714ee324c13e80b309b6155c01b84f30d4e01f4402852311d2239460f800d00ee39e474580331c22013400b80a1003601241cf809504ee00f4257840f0126329c03a4007800e1a6a006c01301720c2a003c03114f201445398753011a19bc2bf8007046e04dc53e8427180e082c0138d2314fe36ac11586a7046637ec71c8a811cf2098c03f827d194e00340258e8b09b6155c1e680111a46301c105804b09b6155c53984bd002e06fc0298c928023013c13b83c1004a064c00e805f0a2212bc708840e800f017460f803106f629fc0468dab14e615fc083828114fa1a9c29f8d231c721d4c5408a1b00fe29e4117805104fa001c4178b3b011e024429681910172137c27181e104a61e5c00a8c93063a042c0088a8111fe29cc29f808702520204041401180723a2c00881ad027d00e6603820b004e08ac26d8557079a307c53f86a7046637ec53982cb009a005c25e8038800f00c453c805114fa08bc0468a73150201fc53f8a1b11fe01741bd857f020e0a040428367019214b405c82fd03fa12d40af8069000e29ca034c089015a0acc129806902b9022653e815f14e629fc5408a1b08ae14fc0fd81050676049c12982ad05aa0f4415e81d28073384401c408594fe2a0450d8a730a7e1d4c18e83cb01e605b40858089025202060ef840702410176184803106f629cc046857f020e0a0453e8a7f0a7e1d4c54088ff143601fc53c822f00ba0d9c46580c90a5a03f418082fd03fa115c1ea815f040a083c22083df06ea0abc07684cd04f2021202eca7f01462cec53f8a811436) (ReplayFast.packedGroup 4 0x1d4c2c0800914fe14c441388c50a7e001c00083ff0506286c2508a7900ce048409486a30d36077c53e801b0d4a010200dc22f06f604ea004c019000e1254000800714f200641cb83a10746006a000c019000e125453b8007000229fc0758a78800329dc5398581003a009453c8a7314ee007400c8007015e1a8c352800f0962002422180010592006a012c06b14f9007653c8019003a29640038427072e0e841d180728043001c1418431087a062405d401d800e29dc00e8007003229640d5401d94fe03ac53c401b85e6135a00cca850d4d0056010841f01320052001c00314f1005600e81a3084e064a009cdfb097a10946fd8a7f081e00a401f825e802329ec539807f00de110a005c00b00960fe2003ca7b15021a6c53e801314f2004447f800714b229cc4e687d511ba1ee4186807107ee0d7c53b848305020374002881105ba0ab412b844280271a6c003806514e623fc0388a5914f20d3c002830d14ee029c02a851700220d7c4e686a714fa029411784c102ca11e403b8239068a0062008c00714e610dc53f400780561a6c0088427150200bc008842715021a9c1318e7914f229f40038d23180e082c13e8013045e00543338517194e0374649836d0ae6056474581bf09b6005c2ab8399004e005453c8a7d0026037474580070392)) (q (ReplayFast.packedGroup 3 0x1a9c000806f11fe27346538a1b14e60014745800f092a1ee46918015183e029c00e880511d20034138805b0046094c0568e790af23844649869b180e06fc025800b1b56098c53f82331bf6003c71c80011b7e082c67c84db0aae00dc2768277002e0f042128013003e002200ec7d90885005600089cd002a148a00dc01914fe01bc539807f08850066003800f0355005600083130fa6110a007c065001e29e4000800714e60d3c0368004801f29dc53c800114e60d3c52c800f015d000600380190002125453c8015000e006400081aa802b29fc075854314ee0e841d180208013386425784590a220052000ca8114e6) (ReplayFast.packedGroup 1 0x14f6000c0008a850d4d000653c801914fe001c000806d00222a02000ca81000e006c13e801914fe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000809000080840000000000000000010084020000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000809000080840000000000000000010084020000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000809000080840000000000000000010084020000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 77, 86, 91, 100, 174, 179, 187, 204, 207, 215, 231, 235] 0x88000809000080840000000000000000010084020000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
